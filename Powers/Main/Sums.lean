import Powers.Main.Basic

/-!
# Part Main: the sum of the targets, the crude bound, and the decomposition of `S_p`
-/

namespace Powers

open Finset

set_option linter.unusedSectionVars false

variable {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- `Σ^+`: the excess of the sets with an even number of vertices outside `A`, at least two. -/
noncomputable def excess (G : KGraph k V) (A : Finset V) (p : ℝ) : ℝ :=
  ∑ T ∈ ((univ : Finset V).powersetCard (k - 1)).filter (fun T => 2 ≤ typ A T ∧ Even (typ A T)),
    max 0 (((G.nbhd T).card : ℝ) ^ p - (target k A T : ℝ) ^ p)

theorem excess_nonneg (G : KGraph k V) (A : Finset V) (p : ℝ) : 0 ≤ excess G A p :=
  sum_nonneg fun _ _ => le_max_left _ _

theorem deficit_nonneg (G : KGraph k V) (A : Finset V) (p : ℝ) : 0 ≤ deficit G A p :=
  sum_nonneg fun _ _ => le_max_left _ _

theorem mem_sets (hk : 1 ≤ k) {T : Finset V} : T ∈ (univ : Finset V).powersetCard (k - 1) ↔ T.card + 1 = k := by
  rw [mem_powersetCard]
  constructor
  · rintro ⟨_, h⟩; omega
  · intro h; exact ⟨subset_univ _, by omega⟩

/-- The decomposition of `S_p`. -/
theorem decomp (G : KGraph k V) (A : Finset V) (p : ℝ) :
    G.S p + loss G A p + deficit G A p = ∑ T ∈ (univ : Finset V).powersetCard (k - 1), (target k A T : ℝ) ^ p + excess G A p := by
  unfold KGraph.S loss deficit excess
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun T _ => ?_
  by_cases h : typ A T = 0 ∨ Odd (typ A T)
  · have h' : ¬ (2 ≤ typ A T ∧ Even (typ A T)) := by
      rintro ⟨h1, h2⟩
      rcases h with h | h
      · omega
      · exact (Nat.not_odd_iff_even.2 h2) h
    rw [ite_eq_left h, ite_eq_right h', ite_eq_right h']
    ring
  · have h' : 2 ≤ typ A T ∧ Even (typ A T) := by
      rw [not_or, Nat.not_odd_iff_even] at h
      refine ⟨?_, h.2⟩
      obtain ⟨m, hm⟩ := h.2
      omega
    rw [ite_eq_right h, ite_eq_left h', ite_eq_left h']
    rcases le_total (((G.nbhd T).card : ℝ) ^ p) ((target k A T : ℝ) ^ p) with h1 | h1
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      ring

/-! ## Targets -/

variable {G : KGraph k V} {A : Finset V}

theorem target_zero (hk : 2 ≤ k) {T : Finset V} (h : typ A T = 0) : target k A T = (univ \ A).card := by
  unfold target
  rw [h, ite_eq_right (by decide), ite_eq_left (by omega)]

theorem target_odd {T : Finset V} (h : Odd (typ A T)) : target k A T = A.card := by
  unfold target
  rw [ite_eq_left h]

theorem target_le {T : Finset V} (h : (univ \ A).card ≤ A.card) : target k A T ≤ A.card := by
  unfold target
  split_ifs
  · exact le_rfl
  · exact h
  · exact Nat.zero_le _

/-- The loss of a set of type `0` or of odd type is nonnegative. -/
theorem Setup.loss_term_nonneg (h : Setup G A) (hk : 2 ≤ k) {p : ℝ} (hp : 0 ≤ p) {T : Finset V} (hT : T.card + 1 = k)
    (hty : typ A T = 0 ∨ Odd (typ A T)) : 0 ≤ (target k A T : ℝ) ^ p - ((G.nbhd T).card : ℝ) ^ p := by
  rw [sub_nonneg]
  refine Real.rpow_le_rpow (by positivity) ?_ hp
  rcases hty with h0 | h0
  · rw [target_zero hk h0]
    exact h.codeg_le_compl hT (typ_eq_zero.1 h0)
  · rw [target_odd h0]
    exact h.codeg_le hT

theorem Setup.loss_nonneg (h : Setup G A) (hk : 2 ≤ k) {p : ℝ} (hp : 0 ≤ p) : 0 ≤ loss G A p := by
  refine sum_nonneg fun T hT => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hT
  exact h.loss_term_nonneg hk hp ((mem_sets (by omega)).1 h1) h2

/-- `n^{k-1} · n^p` -/
theorem pow_mul_rpow (hV : 0 < Fintype.card V) (hk : 1 ≤ k) (p : ℝ) :
    (Fintype.card V : ℝ) ^ (k - 1) * (Fintype.card V : ℝ) ^ p = (Fintype.card V : ℝ) ^ ((k : ℝ) - 1 + p) := by
  have h : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  rw [Real.rpow_add h, ← Real.rpow_natCast, Nat.cast_sub hk, Nat.cast_one]

theorem pow_mul_rpow' (hV : 0 < Fintype.card V) (hk : 2 ≤ k) (p : ℝ) :
    (Fintype.card V : ℝ) ^ (k - 2) * (Fintype.card V : ℝ) ^ p = (Fintype.card V : ℝ) ^ ((k : ℝ) - 2 + p) := by
  have h : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  rw [Real.rpow_add h, ← Real.rpow_natCast, Nat.cast_sub hk, Nat.cast_ofNat]

/-- A sum over all `(k - 1)`-sets of `p`-th powers that depend only on the type. -/
theorem sum_typ_rpow_le (A : Finset V) (hV : 0 < Fintype.card V) (hk : 1 ≤ k) {p : ℝ} (u : ℕ → ℝ) (hu : ∀ j, 0 ≤ u j) :
    ∑ T ∈ (univ : Finset V).powersetCard (k - 1), (u (typ A T) * Fintype.card V) ^ p ≤
      (∑ j ∈ range k, ratio A ^ (k - 1 - j) * (1 - ratio A) ^ j / ((k - 1 - j).factorial * j.factorial) * u j ^ p) *
        (Fintype.card V : ℝ) ^ ((k : ℝ) - 1 + p) := by
  have h := sum_typ_le A hV (k - 1) (fun j => (u j * Fintype.card V) ^ p) (fun j => by have := hu j; positivity)
  refine h.trans (le_of_eq ?_)
  rw [← pow_mul_rpow hV hk p, Nat.sub_add_cancel hk, sum_mul, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [Real.mul_rpow (hu j) (by positivity)]
  ring

/-- The sum of the `p`-th powers of the targets. -/
theorem sum_target_le (A : Finset V) (hV : 0 < Fintype.card V) (hk : 1 ≤ k) (p : ℝ) :
    ∑ T ∈ (univ : Finset V).powersetCard (k - 1), (target k A T : ℝ) ^ p ≤
      F k p (ratio A) * (Fintype.card V : ℝ) ^ ((k : ℝ) - 1 + p) := by
  have h := sum_typ_rpow_le (p := p) A hV hk (fun j => g k j (ratio A)) (fun j => by
    have h1 := ratio_nonneg A
    have h2 := ratio_le_one A
    show 0 ≤ g k j (ratio A)
    unfold g
    split_ifs <;> linarith)
  refine (le_of_eq (sum_congr rfl fun T _ => ?_)).trans h
  congr 1
  unfold target g
  split_ifs
  · exact card_eq_ratio A hV
  · exact card_compl_eq_ratio A hV
  · simp

/-- `U_{k,p}(a)` as a sum over the types. -/
theorem U_eq (hk : 1 ≤ k) (p a : ℝ) :
    ∑ j ∈ range k, a ^ (k - 1 - j) * (1 - a) ^ j / ((k - 1 - j).factorial * j.factorial) * (if j = 0 then min a (1 - a) else a) ^ p =
      U k p a := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  have h1 := sum_all_eq r a
  have h2 : ∀ j ∈ range (r + 1),
      a ^ (r - j) * (1 - a) ^ j / ((r - j).factorial * j.factorial) * (if j = 0 then min a (1 - a) else a) ^ p =
        a ^ (r - j) * (1 - a) ^ j / ((r - j).factorial * j.factorial) * a ^ p +
          if j = 0 then a ^ r / r.factorial * (min a (1 - a) ^ p - a ^ p) else 0 := by
    intro j _
    split_ifs with h
    · subst h
      simp
      ring
    · ring
  rw [Nat.add_sub_cancel, sum_congr rfl h2, sum_add_distrib, ← sum_mul, h1, sum_ite_eq' (range (r + 1)) 0,
    ite_eq_left (mem_range.2 (Nat.succ_pos r))]
  unfold U
  rw [Nat.add_sub_cancel]
  ring

/-- The crude bound; there is no error term. -/
theorem Setup.crude (h : Setup G A) (hk : 2 ≤ k) {p : ℝ} (hp : 0 ≤ p) :
    G.S p ≤ U k p (ratio A) * (Fintype.card V : ℝ) ^ ((k : ℝ) - 1 + p) := by
  have hV := h.card_V
  have h1 := sum_typ_rpow_le (p := p) A hV (by omega : 1 ≤ k) (fun j => if j = 0 then min (ratio A) (1 - ratio A) else ratio A)
    (fun j => by
      have h1 := ratio_nonneg A
      have h2 := ratio_le_one A
      show 0 ≤ if j = 0 then min (ratio A) (1 - ratio A) else ratio A
      split_ifs
      · exact le_min h1 (by linarith)
      · exact h1)
  rw [U_eq (by omega)] at h1
  refine le_trans (sum_le_sum fun T hT => ?_) h1
  have hT' : T.card + 1 = k := (mem_sets (by omega)).1 hT
  refine Real.rpow_le_rpow (by positivity) ?_ hp
  split_ifs with h0
  · rw [min_mul_of_nonneg _ _ (by positivity), ← card_eq_ratio A hV, ← card_compl_eq_ratio A hV]
    exact le_min (h.codeg_le hT') (h.codeg_le_compl hT' (typ_eq_zero.1 h0))
  · rw [← card_eq_ratio A hV]
    exact h.codeg_le hT'

/-- The sum of the targets and the largest possible excess. -/
theorem sum_target_add_le (A : Finset V) (hV : 0 < Fintype.card V) (hk : 2 ≤ k) (ha : 1 / 2 ≤ ratio A) (p : ℝ) :
    ∑ T ∈ (univ : Finset V).powersetCard (k - 1), (target k A T : ℝ) ^ p +
      ∑ T ∈ ((univ : Finset V).powersetCard (k - 1)).filter (fun T => 2 ≤ typ A T ∧ Even (typ A T)),
        ((A.card : ℝ) ^ p - (target k A T : ℝ) ^ p) ≤
      U k p (ratio A) * (Fintype.card V : ℝ) ^ ((k : ℝ) - 1 + p) := by
  have h1 := sum_typ_rpow_le (p := p) A hV (by omega : 1 ≤ k) (fun j => if j = 0 then min (ratio A) (1 - ratio A) else ratio A)
    (fun j => by
      have h1 := ratio_nonneg A
      have h2 := ratio_le_one A
      show 0 ≤ if j = 0 then min (ratio A) (1 - ratio A) else ratio A
      split_ifs
      · exact le_min h1 (by linarith)
      · exact h1)
  rw [U_eq (by omega)] at h1
  refine le_trans (le_of_eq ?_) h1
  rw [sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun T _ => ?_
  by_cases h0 : typ A T = 0
  · rw [ite_eq_right (by omega), ite_eq_left h0, add_zero, min_eq_right (by linarith), ← card_compl_eq_ratio A hV, target_zero hk h0]
  · rw [ite_eq_right h0, ← card_eq_ratio A hV]
    by_cases h2 : Odd (typ A T)
    · rw [ite_eq_right (fun h => (Nat.not_odd_iff_even.2 h.2) h2), target_odd h2, add_zero]
    · have h3 : Even (typ A T) := Nat.not_odd_iff_even.1 h2
      rw [ite_eq_left ⟨by obtain ⟨m, hm⟩ := h3; omega, h3⟩]
      ring

theorem Setup.excess_le (h : Setup G A) (hk : 1 ≤ k) (hBA : (univ \ A).card ≤ A.card) {p : ℝ} (hp : 0 ≤ p) :
    excess G A p ≤ ∑ T ∈ ((univ : Finset V).powersetCard (k - 1)).filter (fun T => 2 ≤ typ A T ∧ Even (typ A T)),
        ((A.card : ℝ) ^ p - (target k A T : ℝ) ^ p) := by
  refine sum_le_sum fun T hT => ?_
  have hT' : T.card + 1 = k := (mem_sets hk).1 (mem_filter.1 hT).1
  refine max_le ?_ (sub_le_sub_right (Real.rpow_le_rpow (by positivity) (h.codeg_le hT') hp) _)
  rw [sub_nonneg]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast target_le hBA) hp

end Powers
