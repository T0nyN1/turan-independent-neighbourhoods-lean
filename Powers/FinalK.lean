import Powers.Odd
import Powers.Stab
import Powers.Threshold
import Powers.Hinge
import Powers.Sizes
import Powers.LocalFull
import Powers.Stable.Edge
import Powers.Stable.Near

/-!
# Paper III: the theorems without the range `1 < p ≤ 3.89` for `4`-graphs

Sections 2 to 6, and the parts of Section 8 that do not depend on Theorem 7.1. Numbers are those of the paper.
The statements are in `Powers.Defs`, `Powers.More`, `Powers.Steps`, and (`LocalFourFull`) in `Powers.LocalFull`.
-/

namespace Powers

/-- (2.5): `λ_{k,p}` is the constant of the odd `k`-graphs. -/
theorem final_oddValue : OddValue := oddValue
/-- The two final inequalities of Proposition 2.7. -/
theorem final_mainIneq : MainIneq := mainIneq
/-- Theorem 1.1 (i). -/
theorem final_thresholdUpper : ThresholdUpper := thresholdUpper
/-- Theorem 1.1 (ii), and the first sentence of Proposition 5.3 (ii). -/
theorem final_thresholdLower : ThresholdLower := thresholdLower_of thresholdUpper
/-- Theorem 1.1 (iii), Proposition 5.3 (i). -/
theorem final_notOptimal : NotOptimal := notOptimal
/-- Theorem 5.1, and the second sentence of Proposition 5.3 (ii). -/
theorem final_notOptimalLinear : NotOptimalLinear := notOptimalLinear_of thresholdUpper
/-- Theorem 3.3 (i). -/
theorem final_admHand : AdmHand := admHand
/-- Theorem 3.3 (ii). -/
theorem final_admSmall : AdmSmall := admSmall
/-- Theorem 4.1. -/
theorem final_largeExponents : LargeExponents := largeExponents
/-- Theorem 4.2. -/
theorem final_bound {k : ℕ} {p η : ℝ} (hk : 3 ≤ k) (hp : 1 ≤ p) (hη : 0 ≤ η) (hadm : Adm k p η) {n : ℕ} (hn : 1 ≤ n) {G : KGraph k (Fin n)}
    (hG : G.IndepNbhds) : G.S p ≤ lam k p * (n : ℝ) ^ ((k : ℝ) - 1 + p) + 2 * (k : ℝ) ^ 2 * (n : ℝ) ^ ((k : ℝ) - 2 + p) :=
  S_le_adm hk hp hη hadm hn hG
/-- Theorem 4.2 without the error term. -/
theorem final_bound_sharp {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V] {p η : ℝ} (hk : 3 ≤ k) (hp : 1 ≤ p) (hη : 0 ≤ η) (hadm : Adm k p η)
    {G : KGraph k V} (hG : G.IndepNbhds) : G.S p ≤ lam k p * (Fintype.card V : ℝ) ^ ((k : ℝ) - 1 + p) :=
  S_le_lam hk hp hη hadm hG
/-- Theorem 4.3. -/
theorem final_stab : StabStep := stabStep
/-- Remark 4.4. -/
theorem final_count : CountStep := countStep
/-- Theorem 4.5, for all `p ≥ 1`. -/
theorem final_exact {k : ℕ} {p η : ℝ} (hk : 3 ≤ k) (hp : 1 ≤ p) (hη : 0 < η) (hadm : Adm k p η) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G : KGraph k (Fin n), G.Best p → ∃ A : Finset (Fin n), G = odd k A := exact_adm hk hp hη hadm
/-- Proposition 6.1. -/
theorem final_hinge : Hinge := hinge
/-- Theorem 6.2, for convex functions. -/
theorem final_convexFour : ConvexFour := convexFour
/-- Theorem 6.2, for powers. -/
theorem final_powersFour : PowersFour := powersFour
/-- (7.1): `48 |G| ≤ n ^ 4` for every `4`-graph with independent neighbourhoods. -/
theorem final_edgeDensity : EdgeDensity := edgeDensity
/-- Lemma 8.2 and Lemma 8.12: the best proportion for `4`-graphs. -/
theorem final_splitFour : SplitFour := splitFour
/-- Lemma 8.2: `L(p) > 2 ^ (-p)`. -/
theorem final_lam_gt {p : ℝ} (hp : 1 < p) : (1 / 2 : ℝ) ^ p < 6 * lam 4 p := by
  obtain ⟨α, hα⟩ := exists_isSplit splitFour
  have h1 := (splitFour.2 α hα).2.2.2 p hp
  have h2 := splitFour.1 p hp.le
  have h3 := hα p hp.le
  have h4 : F 4 p (1 / 2) ≠ F 4 p (α p) := fun h => by
    have := h2.unique ⟨⟨le_rfl, by norm_num⟩, fun a ha => by rw [h]; exact h3.2 a ha⟩ h3
    linarith [h1.1]
  have h5 := lt_of_le_of_ne (h3.2 (1 / 2) ⟨le_rfl, by norm_num⟩) h4
  have h6 := F_le_lam (k := 4) (show 0 < p by linarith) (show α p ∈ Set.Icc (0 : ℝ) 1 from ⟨by linarith [h1.1], h1.2.1.le⟩)
  rw [← six_F_half hp.le]; linarith
/-- Theorem 8.3: the local comparison for `4`-graphs. -/
theorem final_localFour : LocalFourFull := localFourFull
/-- Theorem 8.13: the best sizes for `4`-graphs. -/
theorem final_sizes : Sizes := sizes
/-- Theorem 8.13: at most two sizes are best, and then they are consecutive. -/
theorem final_sizes_consecutive {P₀ P : ℝ} (h0 : 1 < P₀) (h : P₀ < P) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ p ∈ Set.Icc P₀ P, ∀ m m' : ℕ,
    BestSize p n m → BestSize p n m' → m < m' → m' = m + 1 := by
  obtain ⟨α, hα⟩ := exists_isSplit splitFour
  obtain ⟨n₀, C, αh, -, -, h1, -⟩ := sizes α hα P₀ P h0 h
  refine ⟨n₀, fun n hn p hp m m' hm hm' hlt => ?_⟩
  have e1 := abs_le.1 ((h1 n hn p hp m).1 hm)
  have e2 := abs_le.1 ((h1 n hn p hp m').1 hm')
  have : (m' : ℝ) ≤ m + 1 := by linarith [e1.1, e1.2, e2.1, e2.2]
  have : m' ≤ m + 1 := by exact_mod_cast this
  omega
/-- Proposition 8.15: the best sizes for `p = 2`, for every `n`. -/
theorem final_squaresOdd : (∀ (n : ℕ) (A : Finset (Fin n)), (odd 4 A).S 2 = Pn n A.card) ∧
    (∀ n ≥ 9, ∀ m ≤ n, (∀ m' ≤ n, Pn n m' ≤ Pn n m) ↔ max m (n - m) = hn n) ∧
    (∀ m ≤ 8, (∀ m' ≤ 8, Pn 8 m' ≤ Pn 8 m) ↔ max m (8 - m) = 6 ∨ max m (8 - m) = 7) ∧
    (∀ n, 4 ≤ n → n ≤ 7 → ∀ m ≤ n, (∀ m' ≤ n, Pn n m' ≤ Pn n m) ↔ max m (n - m) = (3 * n + 3) / 4) :=
  ⟨fun _ A => Sz.S_two A, fun _ hn _ hm => Sz.Pn_max_iff hn hm, by decide, fun n h4 h7 => by interval_cases n <;> decide⟩

end Powers
