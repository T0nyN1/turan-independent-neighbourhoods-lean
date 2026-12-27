import PowersFive.Local.Basic
import Powers.Local.Added

/-!
# Local comparison for 5-graphs: the contribution of new vertices in the odd 5-graph

`valA p m l ρ ρ'` and `valB p m l ρ ρ'` are the contributions of one vertex of the part `A` or `B` to `S_p` of the odd 5-graph with `|A| = m`, `|B| = l`, without
lower order terms; `ρ = m ^ (p - 1)`, `ρ' = l ^ (p - 1)`. New vertices may be put into either part.
-/

namespace PowersFive.Local

open Finset Powers
open Powers.Local (rpow_eq_mul tangent choose_two_add choose_three_add choose_two_lower choose_three_lower typ_add)

set_option linter.unusedSectionVars false

noncomputable def valA (p m l ρ ρ' : ℝ) : ℝ := m ^ 3 * l / 6 * (3 * ρ + ρ' + p * ρ) + m * l ^ 3 / 6 * (ρ + 3 * ρ' + p * ρ)

noncomputable def valB (p m l ρ ρ' : ℝ) : ℝ := m ^ 4 / 24 * (4 * ρ + p * ρ') + m ^ 2 * l ^ 2 / 4 * (2 * ρ + 2 * ρ' + p * ρ')

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `S_p` of the odd 5-graph with parts of sizes `a` and `b`. -/
noncomputable def Sf (p : ℝ) (a b : ℕ) : ℝ :=
  (a.choose 4 : ℝ) * (b : ℝ) ^ p + b * (a.choose 3 : ℝ) * ((a - 3 : ℕ) : ℝ) ^ p + (b.choose 2 : ℝ) * (a.choose 2 : ℝ) * ((b - 2 : ℕ) : ℝ) ^ p +
    (b.choose 3 : ℝ) * a * ((a - 1 : ℕ) : ℝ) ^ p

/-- `S_p` of the odd 5-graph without the vertices of `X`. -/
theorem S_del_odd (R X : Finset V) {p : ℝ} (hp : p ≠ 0) : (del (odd 5 R) X).S p = Sf p (R \ X).card ((univ \ R) \ X).card := by
  have key : ∀ j i d : ℕ, j + i = 4 → (∀ T, T.card = 4 → typ R T = j → Disjoint T X → ((del (odd 5 R) X).nbhd T).card = d) →
      ∑ T ∈ (quad V).filter (fun T => typ R T = j), (((del (odd 5 R) X).nbhd T).card : ℝ) ^ p =
        (((univ \ R) \ X).card.choose j : ℝ) * ((R \ X).card.choose i : ℝ) * (d : ℝ) ^ p := by
    intro j i d hij h
    have h1 : ∀ T ∈ (quad V).filter (fun T => typ R T = j), (((del (odd 5 R) X).nbhd T).card : ℝ) ^ p =
        if Disjoint T X then (d : ℝ) ^ p else 0 := by
      intro T hT
      obtain ⟨h2, h3⟩ := mem_filter.1 hT
      split_ifs with h4
      · rw [h T (mem_quad.1 h2) h3 h4]
      · rw [nbhd_del_empty _ h4, card_empty, Nat.cast_zero, Real.zero_rpow hp]
    rw [sum_congr rfl h1, ← sum_filter, sum_const, nsmul_eq_mul, filter_filter, card_typ_sub R X j i hij]
    push_cast; ring
  have dodd : ∀ T, T.card = 4 → Disjoint T X → Odd (typ R T) → ((del (odd 5 R) X).nbhd T).card = (R \ X).card - (4 - typ R T) := by
    intro T hT hTX ho
    rw [nbhd_del_odd R hT hTX, ite_eq_left ho, card_sdiff]
    have h4 : T ∩ (R \ X) = T ∩ R := by
      ext v; simp only [mem_inter, mem_sdiff]
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, disjoint_left.1 hTX h.1⟩⟩
    have h5 := typ_add R T
    rw [h4]; omega
  have deven : ∀ T, T.card = 4 → Disjoint T X → ¬ Odd (typ R T) → typ R T ≠ 4 →
      ((del (odd 5 R) X).nbhd T).card = ((univ \ R) \ X).card - typ R T := by
    intro T hT hTX ho h4'
    rw [nbhd_del_odd R hT hTX, ite_eq_right ho, ite_eq_right h4', card_sdiff]
    have h4 : T ∩ ((univ \ R) \ X) = T \ R := by
      ext v; simp only [mem_inter, mem_sdiff, mem_univ, true_and]
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, disjoint_left.1 hTX h.1⟩⟩
    rw [h4]; rfl
  have h0 : (del (odd 5 R) X).S p = ∑ T ∈ quad V, (((del (odd 5 R) X).nbhd T).card : ℝ) ^ p := rfl
  rw [h0, sum_typ R _ fun T hT => mem_quad.1 hT,
    key 0 4 ((univ \ R) \ X).card rfl fun T hT ht hTX => by rw [deven T hT hTX (by rw [ht]; decide) (by omega), ht]; rfl,
    key 1 3 ((R \ X).card - 3) rfl fun T hT ht hTX => by rw [dodd T hT hTX (by rw [ht]; decide), ht],
    key 2 2 (((univ \ R) \ X).card - 2) rfl fun T hT ht hTX => by rw [deven T hT hTX (by rw [ht]; decide) (by omega), ht],
    key 3 1 ((R \ X).card - 1) rfl fun T hT ht hTX => by rw [dodd T hT hTX (by rw [ht]; decide), ht],
    key 4 0 0 rfl fun T hT ht hTX => by
      rw [nbhd_del_odd R hT hTX, ite_eq_right (by rw [ht]; decide), ite_eq_left ht, card_empty]]
  unfold Sf
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul, mul_one, Nat.cast_zero, Real.zero_rpow hp, mul_zero, add_zero]

theorem S_odd_eq (R : Finset V) {p : ℝ} (hp : p ≠ 0) : (odd 5 R).S p = Sf p R.card (univ \ R).card := by
  have := S_del_odd R ∅ hp
  rwa [del_empty, sdiff_empty, sdiff_empty] at this

theorem choose_four_add (m q : ℕ) : m.choose 4 + q * m.choose 3 ≤ (m + q).choose 4 := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h : (m + (q + 1)).choose 4 = (m + q).choose 3 + (m + q).choose 4 := Nat.choose_succ_succ _ _
    have h1 : m.choose 3 ≤ (m + q).choose 3 := Nat.choose_le_choose _ (Nat.le_add_right _ _)
    rw [h]
    have : (q + 1) * m.choose 3 = q * m.choose 3 + m.choose 3 := by ring
    omega

theorem choose_four_lower {m : ℕ} {μ : ℝ} (h0 : 0 ≤ μ) (h : μ ≤ (m : ℝ) - 3) : μ ^ 4 / 24 ≤ (m.choose 4 : ℝ) := by
  have h2 : 3 ≤ m := by
    have : (3 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have h3 : (m.choose 4 : ℝ) = m * (m - 1) * (m - 2) * (m - 3) / 24 := by
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' h2
    rw [Nat.cast_choose_eq_ascPochhammer_div]
    simp [ascPochhammer, Nat.factorial]
    ring
  rw [h3]
  have h1 : μ * μ * μ * μ ≤ m * ((m : ℝ) - 1) * (m - 2) * (m - 3) :=
    mul_le_mul (mul_le_mul (mul_le_mul (by linarith) (by linarith) h0 (by linarith)) (by linarith) h0
      (mul_nonneg (by linarith) (by linarith))) h h0 (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
  have e : μ ^ 4 = μ * μ * μ * μ := by ring
  rw [e]; linarith

section Added

variable {p μ ν : ℝ} {m l : ℕ}

/-- New vertices in `A`. -/
theorem added_A (q : ℕ) (hp : 1 ≤ p) (hμ : 0 < μ) (hν : 0 < ν) (hm : μ ≤ (m : ℝ) - 3) (hl : ν ≤ (l : ℝ) - 3) :
    (q : ℝ) * valA p μ ν (μ ^ (p - 1)) (ν ^ (p - 1)) ≤ Sf p (m + q) l - Sf p m l := by
  have hr : 0 ≤ p - 1 := by linarith
  have m2 : 3 ≤ m := by
    have : (3 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have l2 : 3 ≤ l := by
    have : (3 : ℝ) ≤ l := by linarith
    exact_mod_cast this
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  unfold Sf
  rw [Nat.cast_sub (by omega : 3 ≤ m + q), Nat.cast_sub m2, Nat.cast_sub (by omega : 2 ≤ l), Nat.cast_sub (by omega : 1 ≤ m + q),
    Nat.cast_sub (by omega : 1 ≤ m)]
  push_cast
  have c4 : (m.choose 4 : ℝ) + q * m.choose 3 ≤ (m + q).choose 4 := by exact_mod_cast choose_four_add m q
  have c3 : (m.choose 3 : ℝ) + q * m.choose 2 ≤ (m + q).choose 3 := by exact_mod_cast choose_three_add m q
  have c2 : (m.choose 2 : ℝ) + q * m ≤ (m + q).choose 2 := by exact_mod_cast choose_two_add m q
  have d2 := choose_two_lower hμ.le (by linarith : μ ≤ (m : ℝ) - 2)
  have d3 := choose_three_lower hμ.le (by linarith : μ ≤ (m : ℝ) - 2)
  have d2' := choose_two_lower hν.le (by linarith : ν ≤ (l : ℝ) - 2)
  have d3' := choose_three_lower hν.le (by linarith : ν ≤ (l : ℝ) - 2)
  set ρ := μ ^ (p - 1) with hρ
  set ρ' := ν ^ (p - 1) with hρ'
  have ρ0 : 0 < ρ := Real.rpow_pos_of_pos hμ _
  have ρ0' : 0 < ρ' := Real.rpow_pos_of_pos hν _
  have pμ : ∀ t, μ ≤ t → μ * ρ ≤ t ^ p := fun t ht => by
    rw [← rpow_eq_mul hμ.le hp]; exact Real.rpow_le_rpow hμ.le ht (by linarith)
  have pν : ∀ t, ν ≤ t → ν * ρ' ≤ t ^ p := fun t ht => by
    rw [← rpow_eq_mul hν.le hp]; exact Real.rpow_le_rpow hν.le ht (by linarith)
  have tg : ∀ t, μ ≤ t → p * ρ * q ≤ (t + q) ^ p - t ^ p := fun t ht => by
    have h1 := tangent (lt_of_lt_of_le hμ ht) (by linarith : t ≤ t + q) hp
    rw [add_sub_cancel_left] at h1
    refine le_trans ?_ h1
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hμ.le ht hr) (by linarith)) q0
  have n2 : (0 : ℝ) ≤ m.choose 2 := Nat.cast_nonneg _
  have n3 : (0 : ℝ) ≤ m.choose 3 := Nat.cast_nonneg _
  have nm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  -- type 0
  have t0 : q * (μ ^ 3 / 6) * (ν * ρ') ≤ ((m + q).choose 4 - m.choose 4 : ℝ) * (l : ℝ) ^ p := by
    have h1 := mul_le_mul_of_nonneg_left d3 q0
    refine mul_le_mul (by linarith) (pν l (by linarith)) (by positivity) ?_
    have : 0 ≤ q * (μ ^ 3 / 6) := by positivity
    linarith
  -- type 1
  have t1 : ν * (q * (μ ^ 2 / 2) * (μ * ρ) + μ ^ 3 / 6 * (p * ρ * q)) ≤
      l * ((m + q).choose 3 : ℝ) * ((m : ℝ) + q - 3) ^ p - l * (m.choose 3 : ℝ) * ((m : ℝ) - 3) ^ p := by
    have h1 := tg ((m : ℝ) - 3) hm
    have e1 : (m : ℝ) - 3 + q = m + q - 3 := by ring
    rw [e1] at h1
    have h2 : q * (μ ^ 2 / 2) * (μ * ρ) ≤ ((m + q).choose 3 - m.choose 3 : ℝ) * ((m : ℝ) + q - 3) ^ p := by
      have h1 := mul_le_mul_of_nonneg_left d2 q0
      refine mul_le_mul (by linarith) (pμ _ (by linarith)) (by positivity) ?_
      have : 0 ≤ q * (μ ^ 2 / 2) := by positivity
      linarith
    have h3 : μ ^ 3 / 6 * (p * ρ * q) ≤ (m.choose 3 : ℝ) * (((m : ℝ) + q - 3) ^ p - ((m : ℝ) - 3) ^ p) :=
      mul_le_mul d3 h1 (by positivity) (Nat.cast_nonneg _)
    have h4 : ν * (q * (μ ^ 2 / 2) * (μ * ρ) + μ ^ 3 / 6 * (p * ρ * q)) ≤
        l * (((m + q).choose 3 - m.choose 3 : ℝ) * ((m : ℝ) + q - 3) ^ p + (m.choose 3 : ℝ) * (((m : ℝ) + q - 3) ^ p - ((m : ℝ) - 3) ^ p)) :=
      mul_le_mul (by linarith) (add_le_add h2 h3) (by positivity) (Nat.cast_nonneg _)
    refine h4.trans (le_of_eq ?_)
    ring
  -- type 2
  have t2 : ν ^ 2 / 2 * (q * μ) * (ν * ρ') ≤ (l.choose 2 : ℝ) * ((m + q).choose 2 - m.choose 2 : ℝ) * ((l : ℝ) - 2) ^ p := by
    have h1 := mul_le_mul_of_nonneg_left (show μ ≤ m by linarith) q0
    have h2 : 0 ≤ q * μ := by positivity
    exact mul_le_mul (mul_le_mul d2' (by linarith) h2 (Nat.cast_nonneg _)) (pν _ (by linarith)) (by positivity)
      (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  -- type 3
  have t3 : ν ^ 3 / 6 * (q * (μ * ρ) + μ * (p * ρ * q)) ≤
      (l.choose 3 : ℝ) * (((m : ℝ) + q) * ((m : ℝ) + q - 1) ^ p - m * ((m : ℝ) - 1) ^ p) := by
    refine mul_le_mul d3' ?_ (by positivity) (Nat.cast_nonneg _)
    have h1 := tg ((m : ℝ) - 1) (by linarith)
    have e1 : (m : ℝ) - 1 + q = m + q - 1 := by ring
    rw [e1] at h1
    have h2 := mul_le_mul_of_nonneg_left (pμ ((m : ℝ) + q - 1) (by linarith)) q0
    have h3 := mul_le_mul (show μ ≤ m by linarith) h1 (by positivity) nm
    linarith
  have e : (q : ℝ) * valA p μ ν ρ ρ' = q * (μ ^ 3 / 6) * (ν * ρ') + ν * (q * (μ ^ 2 / 2) * (μ * ρ) + μ ^ 3 / 6 * (p * ρ * q)) +
      ν ^ 2 / 2 * (q * μ) * (ν * ρ') + ν ^ 3 / 6 * (q * (μ * ρ) + μ * (p * ρ * q)) := by unfold valA; ring
  rw [e]
  linarith

/-- New vertices in `B`. -/
theorem added_B (q : ℕ) (hp : 1 ≤ p) (hμ : 0 < μ) (hν : 0 < ν) (hm : μ ≤ (m : ℝ) - 3) (hl : ν ≤ (l : ℝ) - 3) :
    (q : ℝ) * valB p μ ν (μ ^ (p - 1)) (ν ^ (p - 1)) ≤ Sf p m (l + q) - Sf p m l := by
  have hr : 0 ≤ p - 1 := by linarith
  have m2 : 3 ≤ m := by
    have : (3 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have l2 : 3 ≤ l := by
    have : (3 : ℝ) ≤ l := by linarith
    exact_mod_cast this
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  unfold Sf
  rw [Nat.cast_sub m2, Nat.cast_sub (by omega : 2 ≤ l), Nat.cast_sub (by omega : 2 ≤ l + q), Nat.cast_sub (by omega : 1 ≤ m)]
  push_cast
  have c3 : (l.choose 3 : ℝ) + q * l.choose 2 ≤ (l + q).choose 3 := by exact_mod_cast choose_three_add l q
  have c2 : (l.choose 2 : ℝ) + q * l ≤ (l + q).choose 2 := by exact_mod_cast choose_two_add l q
  have d2 := choose_two_lower hμ.le (by linarith : μ ≤ (m : ℝ) - 2)
  have d3 := choose_three_lower hμ.le (by linarith : μ ≤ (m : ℝ) - 2)
  have d4 := choose_four_lower hμ.le hm
  have d2' := choose_two_lower hν.le (by linarith : ν ≤ (l : ℝ) - 2)
  set ρ := μ ^ (p - 1) with hρ
  set ρ' := ν ^ (p - 1) with hρ'
  have ρ0 : 0 < ρ := Real.rpow_pos_of_pos hμ _
  have ρ0' : 0 < ρ' := Real.rpow_pos_of_pos hν _
  have pμ : ∀ t, μ ≤ t → μ * ρ ≤ t ^ p := fun t ht => by
    rw [← rpow_eq_mul hμ.le hp]; exact Real.rpow_le_rpow hμ.le ht (by linarith)
  have pν : ∀ t, ν ≤ t → ν * ρ' ≤ t ^ p := fun t ht => by
    rw [← rpow_eq_mul hν.le hp]; exact Real.rpow_le_rpow hν.le ht (by linarith)
  have tg : ∀ t, ν ≤ t → p * ρ' * q ≤ (t + q) ^ p - t ^ p := fun t ht => by
    have h1 := tangent (lt_of_lt_of_le hν ht) (by linarith : t ≤ t + q) hp
    rw [add_sub_cancel_left] at h1
    refine le_trans ?_ h1
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hν.le ht hr) (by linarith)) q0
  have n2 : (0 : ℝ) ≤ l.choose 2 := Nat.cast_nonneg _
  have nm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have nl : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  -- type 0
  have t0 : μ ^ 4 / 24 * (p * ρ' * q) ≤ (m.choose 4 : ℝ) * (((l : ℝ) + q) ^ p - (l : ℝ) ^ p) :=
    mul_le_mul d4 (tg l (by linarith)) (by positivity) (Nat.cast_nonneg _)
  -- type 1
  have t1 : q * (μ ^ 3 / 6) * (μ * ρ) ≤ q * (m.choose 3 : ℝ) * ((m : ℝ) - 3) ^ p :=
    mul_le_mul (mul_le_mul_of_nonneg_left d3 q0) (pμ _ hm) (by positivity) (by positivity)
  -- type 2
  have t2 : μ ^ 2 / 2 * (q * ν * (ν * ρ') + ν ^ 2 / 2 * (p * ρ' * q)) ≤
      (m.choose 2 : ℝ) * (((l + q).choose 2 : ℝ) * ((l : ℝ) + q - 2) ^ p - (l.choose 2 : ℝ) * ((l : ℝ) - 2) ^ p) := by
    have h1 := tg ((l : ℝ) - 2) (by linarith)
    have e1 : (l : ℝ) - 2 + q = l + q - 2 := by ring
    rw [e1] at h1
    have h2 : q * ν * (ν * ρ') ≤ ((l + q).choose 2 - l.choose 2 : ℝ) * ((l : ℝ) + q - 2) ^ p := by
      have h1 := mul_le_mul_of_nonneg_left (show ν ≤ l by linarith) q0
      refine mul_le_mul (by linarith) (pν _ (by linarith)) (by positivity) ?_
      have : 0 ≤ q * ν := by positivity
      linarith
    have h3 : ν ^ 2 / 2 * (p * ρ' * q) ≤ (l.choose 2 : ℝ) * (((l : ℝ) + q - 2) ^ p - ((l : ℝ) - 2) ^ p) :=
      mul_le_mul d2' h1 (by positivity) (Nat.cast_nonneg _)
    refine mul_le_mul d2 ?_ (by positivity) (Nat.cast_nonneg _)
    linarith
  -- type 3
  have t3 : q * (ν ^ 2 / 2) * (μ * (μ * ρ)) ≤ ((l + q).choose 3 - l.choose 3 : ℝ) * (m * ((m : ℝ) - 1) ^ p) := by
    have h1 := mul_le_mul_of_nonneg_left d2' q0
    refine mul_le_mul (by linarith) (mul_le_mul (by linarith) (pμ _ (by linarith)) (by positivity) nm) (by positivity) ?_
    have : 0 ≤ q * (ν ^ 2 / 2) := by positivity
    linarith
  have e : (q : ℝ) * valB p μ ν ρ ρ' = μ ^ 4 / 24 * (p * ρ' * q) + q * (μ ^ 3 / 6) * (μ * ρ) +
      μ ^ 2 / 2 * (q * ν * (ν * ρ') + ν ^ 2 / 2 * (p * ρ' * q)) + q * (ν ^ 2 / 2) * (μ * (μ * ρ)) := by unfold valB; ring
  rw [e]
  linarith

end Added

/-! ## Scaling -/

theorem scale_aux {p P m l n κ v : ℝ} (f : ℝ → ℝ → ℝ → ℝ → ℝ) (hp : 1 ≤ p) (hpP : p ≤ P) (hm : 0 < m) (hl : 0 < l)
    (hκ : 0 ≤ κ) (hκ1 : κ < 1) (hf : ∀ c r : ℝ, f (c * m) (c * l) (r * m ^ (p - 1)) (r * l ^ (p - 1)) = c ^ 4 * r * f m l (m ^ (p - 1)) (l ^ (p - 1)))
    (h0 : 0 ≤ f m l (m ^ (p - 1)) (l ^ (p - 1))) (h1 : f m l (m ^ (p - 1)) (l ^ (p - 1)) ≤ v) :
    f m l (m ^ (p - 1)) (l ^ (p - 1)) - 4 * P * κ * v ≤ f ((1 - κ) * m) ((1 - κ) * l) (((1 - κ) * m) ^ (p - 1)) (((1 - κ) * l) ^ (p - 1)) := by
  have hc : 0 < 1 - κ := by linarith
  set c := 1 - κ with hcdef
  rw [Real.mul_rpow hc.le hm.le, Real.mul_rpow hc.le hl.le, hf]
  have e2 : c ^ 4 * c ^ (p - 1) = c ^ (p + 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hc]; congr 1; push_cast; ring
  have h2 : 1 - (p + 3) * κ ≤ c ^ (p + 3) := by
    have := one_add_mul_self_le_rpow_one_add (s := -κ) (by linarith) (by linarith : 1 ≤ p + 3)
    have e3 : 1 + -κ = c := by rw [hcdef]; ring
    rw [e3] at this
    linarith
  rw [e2]
  have h3 := mul_le_mul_of_nonneg_right h2 h0
  have h4 : (p + 3) * κ * f m l (m ^ (p - 1)) (l ^ (p - 1)) ≤ 4 * P * κ * v :=
    mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hκ) h1 h0 (mul_nonneg (by linarith) hκ)
  linarith

section Scale

variable {p P m l n : ℝ}

theorem val_nonneg (hp : 1 ≤ p) (hm : 0 < m) (hl : 0 < l) {ρ ρ' : ℝ} (hA : 0 < ρ) (hB : 0 < ρ') : 0 < valA p m l ρ ρ' ∧ 0 < valB p m l ρ ρ' := by
  unfold valA valB; constructor <;> positivity

/-- Upper bounds. -/
theorem val_le (hp : 1 ≤ p) (hpP : p ≤ P) (hm : 0 < m) (hl : 0 < l) (hmn : m ≤ n) (hln : l ≤ n) {ρ ρ' N : ℝ} (hA : 0 < ρ) (hB : 0 < ρ')
    (hA' : ρ ≤ N) (hB' : ρ' ≤ N) : valA p m l ρ ρ' ≤ 2 * P * (N * n ^ 4) ∧ valB p m l ρ ρ' ≤ 2 * P * (N * n ^ 4) := by
  have hP : 1 ≤ P := hp.trans hpP
  have hn : 0 < n := hm.trans_le hmn
  have hN : 0 < N := hA.trans_le hA'
  have wA : p * ρ ≤ P * N := mul_le_mul hpP hA' hA.le (by linarith)
  have wB : p * ρ' ≤ P * N := mul_le_mul hpP hB' hB.le (by linarith)
  have hPN : N ≤ P * N := le_mul_of_one_le_left hN.le hP
  have pA : 0 < p * ρ := by positivity
  have pB : 0 < p * ρ' := by positivity
  have a1 : m ^ 3 * l / 6 ≤ n ^ 4 / 6 := by
    have : m ^ 3 * l ≤ n ^ 3 * n := mul_le_mul (pow_le_pow_left₀ hm.le hmn 3) hln hl.le (by positivity)
    linarith
  have a2 : m * l ^ 3 / 6 ≤ n ^ 4 / 6 := by
    have : m * l ^ 3 ≤ n * n ^ 3 := mul_le_mul hmn (pow_le_pow_left₀ hl.le hln 3) (by positivity) hn.le
    linarith
  have a3 : m ^ 4 / 24 ≤ n ^ 4 / 24 := by
    have := pow_le_pow_left₀ hm.le hmn 4
    linarith
  have a4 : m ^ 2 * l ^ 2 / 4 ≤ n ^ 4 / 4 := by
    have : m ^ 2 * l ^ 2 ≤ n ^ 2 * n ^ 2 := mul_le_mul (pow_le_pow_left₀ hm.le hmn 2) (pow_le_pow_left₀ hl.le hln 2) (by positivity) (by positivity)
    linarith
  have pos : 0 ≤ P * N * n ^ 4 := by positivity
  constructor
  · have b1 := mul_le_mul a1 (show 3 * ρ + ρ' + p * ρ ≤ 5 * (P * N) by linarith) (by positivity) (by positivity)
    have b2 := mul_le_mul a2 (show ρ + 3 * ρ' + p * ρ ≤ 5 * (P * N) by linarith) (by positivity) (by positivity)
    unfold valA; linarith
  · have b1 := mul_le_mul a3 (show 4 * ρ + p * ρ' ≤ 5 * (P * N) by linarith) (by positivity) (by positivity)
    have b2 := mul_le_mul a4 (show 2 * ρ + 2 * ρ' + p * ρ' ≤ 5 * (P * N) by linarith) (by positivity) (by positivity)
    unfold valB; linarith

theorem val_scale (hp : 1 ≤ p) (hpP : p ≤ P) (hn : 0 < n) (hm : 0 < m) (hl : 0 < l) (hmn : m ≤ n) (hln : l ≤ n) {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ < 1) :
    valA p m l (m ^ (p - 1)) (l ^ (p - 1)) - 8 * P ^ 2 * κ * (n ^ (p - 1) * n ^ 4) ≤
        valA p ((1 - κ) * m) ((1 - κ) * l) (((1 - κ) * m) ^ (p - 1)) (((1 - κ) * l) ^ (p - 1)) ∧
      valB p m l (m ^ (p - 1)) (l ^ (p - 1)) - 8 * P ^ 2 * κ * (n ^ (p - 1) * n ^ 4) ≤
        valB p ((1 - κ) * m) ((1 - κ) * l) (((1 - κ) * m) ^ (p - 1)) (((1 - κ) * l) ^ (p - 1)) := by
  have hr : 0 ≤ p - 1 := by linarith
  have hA := Real.rpow_pos_of_pos hm (p - 1)
  have hB := Real.rpow_pos_of_pos hl (p - 1)
  obtain ⟨u1, u2⟩ := val_le hp hpP hm hl hmn hln hA hB (Real.rpow_le_rpow hm.le hmn hr) (Real.rpow_le_rpow hl.le hln hr)
  obtain ⟨v1, v2⟩ := val_nonneg hp hm hl hA hB
  constructor
  · have := scale_aux (n := n) (fun m l ρ ρ' => valA p m l ρ ρ') hp hpP hm hl hκ hκ1 (fun c r => by simp only [valA]; ring) v1.le u1
    linarith
  · have := scale_aux (n := n) (fun m l ρ ρ' => valB p m l ρ ρ') hp hpP hm hl hκ hκ1 (fun c r => by simp only [valB]; ring) v2.le u2
    linarith

end Scale

end PowersFive.Local
