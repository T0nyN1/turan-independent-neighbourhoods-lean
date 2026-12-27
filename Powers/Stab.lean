import Powers.Adm
import Powers.Stab.Exact

/-!
# Part Stab: stability and the exact result for admissible pairs, and the results for large exponents

* `count_of`, `stab_of`, `exact_of`: the steps with the inequalities of part Main as hypotheses; `countStep`, `stabStep`, `exactStep` without them.
* `exact_adm`: the exact result for admissible pairs and all exponents `p ≥ 1` (the paper assumes `p ≥ 2`).
* `S_le_adm`: the upper bound with an error term; `S_le_lam`: without an error term, for every finite vertex set.
* `largeExponents`: Theorem 4.1, `thresholdUpper`: Theorem 1.1 (i).
-/

namespace Powers

open Finset

variable {k : ℕ}

theorem count_of : MainIneq → MainParts → CountStep := Stab.count_of

theorem stab_of : Crude → MainIneq → CountStep → StabStep := Stab.stab_of

theorem exact_of : StabStep → ExactStep := Stab.exact_of

theorem countStep : CountStep := count_of mainIneq mainParts

theorem stabStep : StabStep := stab_of crude mainIneq countStep

theorem exactStep : ExactStep := exact_of stabStep

/-- The exact result for admissible pairs and all exponents `p ≥ 1`. -/
theorem exact_adm {p η : ℝ} (hk : 3 ≤ k) (hp : 1 ≤ p) (hη : 0 < η) (hadm : Adm k p η) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G : KGraph k (Fin n), G.Best p → ∃ A : Finset (Fin n), G = odd k A :=
  Stab.exact_all stabStep hk hp hη hadm

/-- Theorem 4.2: the upper bound with an error term. -/
theorem bound_of (h1 : Crude) (h2 : MainIneq) {p η : ℝ} (hk : 3 ≤ k) (hp : 1 ≤ p) (hη : 0 ≤ η) (hadm : Adm k p η) {n : ℕ} (hn : 1 ≤ n)
    {G : KGraph k (Fin n)} (hG : G.IndepNbhds) :
    G.S p ≤ lam k p * (n : ℝ) ^ ((k : ℝ) - 1 + p) + 2 * (k : ℝ) ^ 2 * (n : ℝ) ^ ((k : ℝ) - 2 + p) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlam := lam_pos hk hp
  have hE : 0 < (n : ℝ) ^ ((k : ℝ) - 1 + p) := Real.rpow_pos_of_pos hn0 _
  have hE' : 0 < (n : ℝ) ^ ((k : ℝ) - 2 + p) := Real.rpow_pos_of_pos hn0 _
  have hkE : 0 ≤ (k : ℝ) ^ 2 * (n : ℝ) ^ ((k : ℝ) - 2 + p) := by positivity
  have hηl : (1 - η) * lam k p * (n : ℝ) ^ ((k : ℝ) - 1 + p) ≤ lam k p * (n : ℝ) ^ ((k : ℝ) - 1 + p) := by
    refine mul_le_mul_of_nonneg_right ?_ hE.le
    have := mul_nonneg hη hlam.le
    linarith
  rcases G.edges.eq_empty_or_nonempty with he | he
  · rw [Stab.S_eq_zero (by linarith) he]; positivity
  obtain ⟨A, hA⟩ := Stab.exists_setup (by omega) hG he
  rcases hadm (ratio A) (Stab.setup_ratio_pos hA hn) (Stab.setup_ratio_lt hA (by omega) hn) with h | h | h
  · have e1 := h1 k n p hk hp G A hA
    have e2 := mul_le_mul_of_nonneg_right h hE.le
    linarith
  · obtain ⟨ha, ξ, hξ1, hξ2, -, -, hθ⟩ := h
    have e1 := (h2 k n p ξ hk hp G A hA ha hξ1 hξ2).2 (by linarith)
    have e2 := mul_nonneg (show 0 ≤ 1 - θ k p (ratio A) ξ by linarith) (Stab.loss_nonneg hA (by omega) (show 0 ≤ p by linarith))
    have e3 := Stab.deficit_nonneg G A p
    have e4 := mul_le_mul_of_nonneg_right (F_le_lam (k := k) (show 0 < p by linarith) (Stab.ratio_mem hn A)) hE.le
    linarith
  · obtain ⟨ha, ξ, hξ1, hξ2, h⟩ := h
    have e1 := (h2 k n p ξ hk hp G A hA ha hξ1 hξ2).1
    have e2 := mul_le_mul_of_nonneg_right h hE.le
    linarith

theorem S_le_adm {p η : ℝ} (hk : 3 ≤ k) (hp : 1 ≤ p) (hη : 0 ≤ η) (hadm : Adm k p η) {n : ℕ} (hn : 1 ≤ n) {G : KGraph k (Fin n)}
    (hG : G.IndepNbhds) : G.S p ≤ lam k p * (n : ℝ) ^ ((k : ℝ) - 1 + p) + 2 * (k : ℝ) ^ 2 * (n : ℝ) ^ ((k : ℝ) - 2 + p) :=
  bound_of crude mainIneq hk hp hη hadm hn hG

/-- The error term disappears when all vertices are replaced by many copies. -/
theorem S_le_of_error {V : Type*} [Fintype V] [DecidableEq V] {p l C : ℝ} (hk : 2 ≤ k) (hp : 0 < p)
    (h : ∀ n : ℕ, 1 ≤ n → ∀ G : KGraph k (Fin n), G.IndepNbhds →
      G.S p ≤ l * (n : ℝ) ^ ((k : ℝ) - 1 + p) + C * (n : ℝ) ^ ((k : ℝ) - 2 + p))
    {G : KGraph k V} (hG : G.IndepNbhds) : G.S p ≤ l * (Fintype.card V : ℝ) ^ ((k : ℝ) - 1 + p) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hn
  · have : (univ : Finset V).powersetCard (k - 1) = ∅ := powersetCard_eq_empty.2 (by rw [card_univ, h0]; omega)
    unfold KGraph.S
    rw [this, sum_empty, h0, Nat.cast_zero, Real.zero_rpow (by linarith), mul_zero]
  obtain ⟨n, hne⟩ : ∃ n, n = Fintype.card V := ⟨_, rfl⟩
  rw [← hne] at hn ⊢
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨m, hm⟩ := exists_nat_gt (C * (n : ℝ) ^ ((k : ℝ) - 2 + p) / (G.S p - l * (n : ℝ) ^ ((k : ℝ) - 1 + p)))
  have hm' : C * (n : ℝ) ^ ((k : ℝ) - 2 + p) / (G.S p - l * (n : ℝ) ^ ((k : ℝ) - 1 + p)) < ((m + 1 : ℕ) : ℝ) :=
    hm.trans (by push_cast; linarith)
  rw [div_lt_iff₀ (by linarith)] at hm'
  have hm0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hc : Fintype.card (V × Fin (m + 1)) = n * (m + 1) := by rw [Fintype.card_prod, Fintype.card_fin, hne]
  have e : Fin (n * (m + 1)) ≃ V × Fin (m + 1) := (Fintype.equivFinOfCardEq hc).symm
  have h1 := h (n * (m + 1)) (Nat.mul_pos hn (Nat.succ_pos m)) _ (pull_indep (pull_indep hG (Prod.fst : V × Fin (m + 1) → V)) e)
  rw [S_pull_equiv, S_blow G (by omega) hp, Nat.cast_mul, Real.mul_rpow hn0.le hm0.le, Real.mul_rpow hn0.le hm0.le,
    Stab.pow_step (n := m + 1) (Nat.succ_pos m)] at h1
  have hE : 0 < ((m + 1 : ℕ) : ℝ) ^ ((k : ℝ) - 2 + p) := Real.rpow_pos_of_pos hm0 _
  have h2 := mul_lt_mul_of_pos_right hm' hE
  linarith

/-- The upper bound without an error term, for admissible pairs (also with margin `0`) and every finite vertex set. -/
theorem S_le_lam {V : Type*} [Fintype V] [DecidableEq V] {p η : ℝ} (hk : 3 ≤ k) (hp : 1 ≤ p) (hη : 0 ≤ η) (hadm : Adm k p η)
    {G : KGraph k V} (hG : G.IndepNbhds) : G.S p ≤ lam k p * (Fintype.card V : ℝ) ^ ((k : ℝ) - 1 + p) :=
  S_le_of_error (by omega) (by linarith) (fun _ hn _ hG => S_le_adm hk hp hη hadm hn hG) hG

/-! ## Large exponents -/

/-- All pairs in `Range` are admissible with a positive margin. -/
theorem adm_of_range (h5 : AdmHand) (h6 : AdmSmall) {p : ℝ} (h : Range k p) : 4 ≤ k ∧ 2 ≤ p ∧ ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ Adm k p η := by
  rcases h with ⟨hk, hp⟩ | h
  · have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
    exact ⟨hk, by linarith, _, lt_min (by norm_num) (div_pos (by norm_num) (by linarith)), (min_le_left _ _).trans (by norm_num), h5 k p hk hp⟩
  · have h7 := h6 k p h
    have : 4 ≤ k ∧ 2 ≤ p := by
      rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact ⟨by norm_num, by linarith⟩
    exact ⟨this.1, this.2, 1 / 1000, by norm_num, by norm_num, h7⟩

theorem largeExponents_of (h1 : Crude) (h2 : MainIneq) (h3 : StabStep) (h4 : ExactStep) (h5 : AdmHand) (h6 : AdmSmall) : LargeExponents := by
  intro k p hr
  obtain ⟨hk4, hp2, η, hη, hη1, hadm⟩ := adm_of_range h5 h6 hr
  have hk : 3 ≤ k := by omega
  have hp : 1 ≤ p := by linarith
  have hlam := lam_pos hk hp
  refine ⟨fun n G hn hG => bound_of h1 h2 hk hp hη.le hadm hn hG, ?_, ?_, h4 k p η hk hp2 hη hadm⟩
  · obtain ⟨C, -, hC⟩ := exists_odd_ge hk p
    exact ⟨C, hC p hp le_rfl⟩
  obtain ⟨C, n₁, h3⟩ := h3 k p η hk hp hη hadm
  refine ⟨|C|, η / 2 * lam k p, max n₁ 1, by positivity, fun n hn G hG ε hε hε1 hS => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hE : 0 < (n : ℝ) ^ ((k : ℝ) - 1 + p) := Real.rpow_pos_of_pos hn0 _
  have hS' : (1 - η / 2) * lam k p * (n : ℝ) ^ ((k : ℝ) - 1 + p) ≤ G.S p :=
    (mul_le_mul_of_nonneg_right (by linarith) hE.le).trans hS
  have hne : G.edges.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h0
    rw [Stab.S_eq_zero (by linarith) h0] at hS'
    have : 0 < (1 - η / 2) * lam k p * (n : ℝ) ^ ((k : ℝ) - 1 + p) := mul_pos (mul_pos (by linarith) hlam) hE
    linarith
  obtain ⟨A, hA⟩ := Stab.exists_setup (by omega) hG hne
  refine ⟨A, ((h3 n ((le_max_left _ _).trans hn) G A hA hS').2.2).trans ?_⟩
  have hν : 0 ≤ (n : ℝ) ^ (1 - p) := Real.rpow_nonneg hn0.le _
  have hkn : (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * n := by rw [← pow_succ]; congr 1; omega
  have e1 : max (lam k p * (n : ℝ) ^ ((k : ℝ) - 1 + p) - G.S p) 0 * (n : ℝ) ^ (1 - p) ≤ ε * (n : ℝ) ^ k := by
    have e2 : max (lam k p * (n : ℝ) ^ ((k : ℝ) - 1 + p) - G.S p) 0 ≤ ε * (n : ℝ) ^ ((k : ℝ) - 1 + p) := max_le (by linarith) (by positivity)
    refine (mul_le_mul_of_nonneg_right e2 hν).trans (le_of_eq ?_)
    rw [Stab.pow_split_one (by omega) hn1, hkn, mul_assoc, mul_assoc, mul_comm ((n : ℝ) ^ p), Stab.pow_one_sub hn1]
  have e3 : (n : ℝ) ^ (k - 1) = 1 / n * (n : ℝ) ^ k := by rw [hkn]; field_simp
  have e4 : 0 ≤ max (lam k p * (n : ℝ) ^ ((k : ℝ) - 1 + p) - G.S p) 0 * (n : ℝ) ^ (1 - p) := mul_nonneg (le_max_right _ _) hν
  calc _ ≤ |C| * (max (lam k p * (n : ℝ) ^ ((k : ℝ) - 1 + p) - G.S p) 0 * (n : ℝ) ^ (1 - p) + (n : ℝ) ^ (k - 1)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * (ε * (n : ℝ) ^ k + 1 / n * (n : ℝ) ^ k) := by rw [← e3]; gcongr
    _ = _ := by ring

theorem thresholdUpper_of (h : LargeExponents) : ThresholdUpper := by
  refine ⟨fun k hk p hp => (h k p (Or.inl ⟨hk, hp⟩)).2.2.2, fun k hk => ?_⟩
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have key : ∀ p : ℝ, 3 * ((k : ℝ) - 1) ≤ p → AsympOptimal k p := by
    intro p hp
    refine (asympOptimal_iff (by omega) (by linarith)).2 fun ε hε => ?_
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 * (k : ℝ) ^ 2 / ε)
    refine ⟨max n₀ 1, fun n hn G hG => ?_⟩
    have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have h1 := (h k p (Or.inl ⟨hk, hp⟩)).1 n G hn1 hG
    have h2 := hn₀.trans_le (show (n₀ : ℝ) ≤ n by exact_mod_cast (le_max_left _ _).trans hn)
    rw [div_lt_iff₀ hε] at h2
    have h3 := mul_le_mul_of_nonneg_right h2.le (Real.rpow_nonneg hn0.le ((k : ℝ) - 2 + p))
    have h4 := Stab.pow_step (k := k) hn1 p
    have h5 : ε * (n : ℝ) ^ ((k : ℝ) - 1 + p) = n * ε * (n : ℝ) ^ ((k : ℝ) - 2 + p) := by rw [h4]; ring
    linarith
  exact ⟨key, csInf_le ⟨1, fun q hq => hq.1⟩ ⟨by linarith, key⟩⟩

/-- Theorem 4.1. -/
theorem largeExponents : LargeExponents := largeExponents_of crude mainIneq stabStep exactStep admHand admSmall

/-- Theorem 1.1 (i). -/
theorem thresholdUpper : ThresholdUpper := thresholdUpper_of largeExponents

end Powers
