import Powers.Steps

/-!
# Part Main: the partition given by a largest neighbourhood, and counting sets by their type
-/

namespace Powers

open Finset

set_option linter.unusedSectionVars false

variable {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-! ## The type of a set -/

theorem typ_le (A T : Finset V) : typ A T ≤ T.card := card_le_card sdiff_subset

theorem typ_eq_zero {A T : Finset V} : typ A T = 0 ↔ T ⊆ A := by
  rw [typ, card_eq_zero, sdiff_eq_empty_iff_subset]

theorem typ_eq_card {A T : Finset V} : typ A T = T.card ↔ T ⊆ univ \ A := by
  constructor
  · intro h
    have h1 : T \ A = T := eq_of_subset_of_card_le sdiff_subset h.ge
    intro v hv
    rw [← h1] at hv
    simp [(mem_sdiff.1 hv).2]
  · intro h
    have h1 : T \ A = T := by
      ext v
      constructor
      · exact fun hv => (mem_sdiff.1 hv).1
      · exact fun hv => mem_sdiff.2 ⟨hv, (mem_sdiff.1 (h hv)).2⟩
    rw [typ, h1]

theorem typ_erase_mem {A T : Finset V} {v : V} (hv : v ∈ A) : typ A (T.erase v) = typ A T := by
  unfold typ
  congr 1
  ext w
  simp only [mem_sdiff, mem_erase]
  constructor
  · rintro ⟨⟨_, h⟩, h'⟩
    exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩
    exact ⟨⟨fun hw => h' (hw ▸ hv), h⟩, h'⟩

theorem typ_erase_notMem {A T : Finset V} {v : V} (hv : v ∉ A) (hT : v ∈ T) : typ A (T.erase v) + 1 = typ A T := by
  unfold typ
  have h : T.erase v \ A = (T \ A).erase v := by
    ext w
    simp only [mem_sdiff, mem_erase]
    tauto
  rw [h, card_erase_add_one (mem_sdiff.2 ⟨hT, hv⟩)]

theorem typ_insert_notMem {A S : Finset V} {v : V} (hv : v ∉ A) (hS : S ⊆ A) : typ A (insert v S) = 1 := by
  unfold typ
  have h : insert v S \ A = {v} := by
    ext w
    simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact h
      · exact absurd (hS h) h'
    · rintro rfl
      exact ⟨Or.inl rfl, hv⟩
  rw [h, card_singleton]

theorem card_inter_add_typ (A e : Finset V) : (e ∩ A).card + typ A e = e.card := by
  rw [typ, card_inter_add_card_sdiff]

theorem card_inter_add_sdiff' (A N : Finset V) : ((N ∩ A).card : ℝ) + ((N \ A).card : ℝ) = N.card := by
  exact_mod_cast card_inter_add_card_sdiff N A

/-! ## The ratio -/

theorem card_compl_real (A : Finset V) : ((univ \ A).card : ℝ) = (Fintype.card V : ℝ) - A.card := by
  rw [card_sdiff_of_subset (subset_univ A), card_univ, Nat.cast_sub (card_le_univ A)]

theorem card_eq_ratio (A : Finset V) (hV : 0 < Fintype.card V) : (A.card : ℝ) = ratio A * Fintype.card V := by
  have : (Fintype.card V : ℝ) ≠ 0 := by positivity
  rw [ratio, div_mul_cancel₀ _ this]

theorem card_compl_eq_ratio (A : Finset V) (hV : 0 < Fintype.card V) :
    ((univ \ A).card : ℝ) = (1 - ratio A) * Fintype.card V := by
  rw [card_compl_real, sub_mul, one_mul, ← card_eq_ratio A hV]

theorem ratio_nonneg (A : Finset V) : 0 ≤ ratio A := by unfold ratio; positivity

theorem ratio_le_one (A : Finset V) : ratio A ≤ 1 := by
  unfold ratio
  exact div_le_one_of_le₀ (by exact_mod_cast card_le_univ A) (by positivity)

/-! ## Sums over the sets of a fixed size of a function of the type -/

theorem sum_typ (A : Finset V) (r : ℕ) (h : ℕ → ℝ) :
    ∑ T ∈ (univ : Finset V).powersetCard r, h (typ A T) =
      ∑ j ∈ range (r + 1), ((univ \ A).card.choose j * A.card.choose (r - j) : ℝ) * h j := by
  rw [← sum_fiberwise_of_maps_to (s := (univ : Finset V).powersetCard r) (t := range (r + 1)) (g := fun T => typ A T)
    (fun T hT => by
      have h1 := (mem_powersetCard.1 hT).2
      have h2 := typ_le A T
      simp only [mem_range]
      omega)]
  refine sum_congr rfl fun j hj => ?_
  have h1 := card_typ A r j (by simpa [Nat.lt_succ_iff] using mem_range.1 hj)
  rw [sum_congr rfl (g := fun _ => h j) (fun T hT => by rw [(mem_filter.1 hT).2]), sum_const, h1, nsmul_eq_mul]
  push_cast
  ring

/-- The upper bound for such a sum by powers. -/
theorem sum_typ_le (A : Finset V) (hV : 0 < Fintype.card V) (r : ℕ) (h : ℕ → ℝ) (h0 : ∀ j, 0 ≤ h j) :
    ∑ T ∈ (univ : Finset V).powersetCard r, h (typ A T) ≤
      (∑ j ∈ range (r + 1), ratio A ^ (r - j) * (1 - ratio A) ^ j / ((r - j).factorial * j.factorial) * h j) * (Fintype.card V : ℝ) ^ r := by
  rw [sum_typ, sum_mul]
  refine sum_le_sum fun j hj => ?_
  have hjr : j ≤ r := by simpa [Nat.lt_succ_iff] using mem_range.1 hj
  have h1 := choose_le (univ \ A).card j
  have h2 := choose_le A.card (r - j)
  have h3 : (((univ \ A).card.choose j : ℕ) : ℝ) * ((A.card.choose (r - j) : ℕ) : ℝ) ≤
      (((univ \ A).card : ℝ) ^ j / j.factorial) * ((A.card : ℝ) ^ (r - j) / (r - j).factorial) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right h3 (h0 j)).trans (le_of_eq ?_)
  rw [card_compl_eq_ratio A hV, card_eq_ratio A hV, mul_pow, mul_pow]
  have h4 : (Fintype.card V : ℝ) ^ r = (Fintype.card V : ℝ) ^ j * (Fintype.card V : ℝ) ^ (r - j) := by
    rw [← pow_add]; congr 1; omega
  rw [h4]
  have : ((j.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have : (((r - j).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- `∑_{j odd} a^{r-j} b^j / ((r-j)! j!) = (1 - (a-b)^r) / (2 r!)` -/
theorem sum_odd_eq (r : ℕ) (a : ℝ) :
    ∑ j ∈ range (r + 1), a ^ (r - j) * (1 - a) ^ j / ((r - j).factorial * j.factorial) * (if Odd j then 1 else 0) =
      (1 - (2 * a - 1) ^ r) / 2 / r.factorial := by
  have h1 : (((1 - a) + a) ^ r : ℝ) = 1 := by rw [sub_add_cancel, one_pow]
  have h2 : ((-(1 - a) + a) ^ r : ℝ) = (2 * a - 1) ^ r := by congr 1; ring
  have h4 : (1 - (2 * a - 1) ^ r) / 2 / (r.factorial : ℝ) = (((1 - a) + a) ^ r - (-(1 - a) + a) ^ r) / (2 * r.factorial) := by
    rw [h1, h2, div_div]
  rw [h4, add_pow, add_pow, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun j hj => ?_
  have hjr : j ≤ r := by simpa [Nat.lt_succ_iff] using mem_range.1 hj
  have h3 : (r.choose j : ℝ) = r.factorial / (j.factorial * (r - j).factorial) := Nat.cast_choose ℝ hjr
  rw [h3]
  have : ((j.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have : (((r - j).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have : ((r.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  split_ifs with hodd
  · rw [hodd.neg_pow]
    field_simp
    ring
  · rw [(Nat.not_odd_iff_even.1 hodd).neg_pow]
    field_simp
    ring

/-- `∑_j a^{r-j} b^j / ((r-j)! j!) = 1 / r!` -/
theorem sum_all_eq (r : ℕ) (a : ℝ) :
    ∑ j ∈ range (r + 1), a ^ (r - j) * (1 - a) ^ j / ((r - j).factorial * j.factorial) = 1 / r.factorial := by
  have h1 : (((1 - a) + a) ^ r : ℝ) = 1 := by rw [sub_add_cancel, one_pow]
  have h4 : 1 / (r.factorial : ℝ) = ((1 - a) + a) ^ r / r.factorial := by rw [h1]
  rw [h4, add_pow, sum_div]
  refine sum_congr rfl fun j hj => ?_
  have hjr : j ≤ r := by simpa [Nat.lt_succ_iff] using mem_range.1 hj
  have h3 : (r.choose j : ℝ) = r.factorial / (j.factorial * (r - j).factorial) := Nat.cast_choose ℝ hjr
  rw [h3]
  have : ((j.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have : (((r - j).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have : ((r.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- The number of `(r + 1)`-sets that contain a given vertex outside `A` and whose type satisfies `P`. -/
theorem card_contain_le (A : Finset V) (r : ℕ) {v : V} (hv : v ∉ A) (P : ℕ → Prop) [DecidablePred P] :
    (((univ : Finset V).powersetCard (r + 1)).filter fun T => v ∈ T ∧ P (typ A T)).card ≤
      (((univ : Finset V).powersetCard r).filter fun T => P (typ A T + 1)).card := by
  refine card_le_card_of_injOn (fun T => T.erase v) ?_ ?_
  · intro T hT
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hT
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, ?_⟩
    · rw [card_erase_of_mem h2, (mem_powersetCard.1 h1).2]; rfl
    · show P (typ A (T.erase v) + 1)
      rw [typ_erase_notMem hv h2]
      exact h3
  · intro T hT T' hT' h
    have h2 := (mem_filter.1 hT).2.1
    have h2' := (mem_filter.1 hT').2.1
    rw [← insert_erase h2, ← insert_erase h2']
    exact congrArg (insert v) h

/-! ## The partition given by a largest neighbourhood -/

variable {G : KGraph k V} {A : Finset V}

theorem Setup.card_V (h : Setup G A) : 0 < Fintype.card V := by
  obtain ⟨v, _⟩ := h.pos
  exact Fintype.card_pos_iff.2 ⟨v⟩

theorem Setup.card_pos (h : Setup G A) : (0 : ℝ) < A.card := by exact_mod_cast h.pos.card_pos

/-- `A` contains no edge. -/
theorem Setup.not_sub (h : Setup G A) : ∀ e ∈ G.edges, ¬ e ⊆ A := by
  obtain ⟨T, hT, rfl⟩ := h.nbhd
  exact h.indep T hT

/-- A set of `k - 1` vertices outside `A`. -/
theorem Setup.exists_sub (h : Setup G A) : ∃ T : Finset V, T.card + 1 = k ∧ T ⊆ univ \ A := by
  obtain ⟨T, hT, rfl⟩ := h.nbhd
  exact ⟨T, hT, fun v hv => mem_sdiff.2 ⟨mem_univ _, fun h' => notMem_of_mem_nbhd hT h' hv⟩⟩

theorem Setup.compl_pos (h : Setup G A) (hk : 2 ≤ k) : 0 < (univ \ A).card := by
  obtain ⟨T, hT, hT'⟩ := h.exists_sub
  have := card_le_card hT'
  omega

theorem Setup.ratio_pos (h : Setup G A) : 0 < ratio A := by
  have h1 := h.card_pos
  have h2 : (0 : ℝ) < Fintype.card V := by exact_mod_cast h.card_V
  unfold ratio
  positivity

theorem Setup.ratio_lt_one (h : Setup G A) (hk : 2 ≤ k) : ratio A < 1 := by
  have h1 : (0 : ℝ) < (univ \ A).card := by exact_mod_cast h.compl_pos hk
  have h2 : (0 : ℝ) < Fintype.card V := by exact_mod_cast h.card_V
  rw [card_compl_eq_ratio A h.card_V] at h1
  have := pos_of_mul_pos_left h1 h2.le
  linarith

theorem Setup.codeg_le (h : Setup G A) {T : Finset V} (hT : T.card + 1 = k) : ((G.nbhd T).card : ℝ) ≤ A.card := by
  exact_mod_cast h.max T hT

/-- The neighbourhoods of the sets inside `A` lie in the complement. -/
theorem Setup.nbhd_sub (h : Setup G A) {T : Finset V} (hT : T.card + 1 = k) (hTA : T ⊆ A) : G.nbhd T ⊆ univ \ A := by
  obtain ⟨T₀, hT₀, rfl⟩ := h.nbhd
  intro v hv
  exact mem_sdiff.2 ⟨mem_univ _, disjoint_left.1 (nbhd_disjoint h.indep hT₀ hT hTA) hv⟩

theorem Setup.codeg_le_compl (h : Setup G A) {T : Finset V} (hT : T.card + 1 = k) (hTA : T ⊆ A) :
    ((G.nbhd T).card : ℝ) ≤ (univ \ A).card := by
  exact_mod_cast card_le_card (h.nbhd_sub hT hTA)

/-- Part (iii) of the lemma on the partition, for an arbitrary set in the neighbourhood. -/
theorem codeg_add_le {G : KGraph k V} (hG : G.IndepNbhds) {T T' : Finset V} (hT : T.card + 1 = k) (hT' : T'.card + 1 = k)
    (h : T' ⊆ G.nbhd T) : (G.nbhd T').card + (G.nbhd T).card ≤ Fintype.card V := by
  rw [← card_union_of_disjoint (nbhd_disjoint hG hT hT' h)]
  exact card_le_univ _

end Powers
