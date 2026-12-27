import PowersFive.Join

/-!
# Paper IV: the theorems, without hypotheses

The statements are in `PowersFive/Defs.lean`, `PowersFive/More.lean` and `PowersFive/Steps.lean`.
-/

namespace PowersFive

open Finset Powers

/-- Theorem 1.1. -/
theorem final_fiveBound : FiveBound := fiveBound_of_parts lowStrips highStrip'

/-- Theorem 1.1, the constant for large `n`. -/
theorem final_fiveBest : FiveBest := fiveBest

/-- Theorem 1.2. -/
theorem final_fiveExact : FiveExact := fiveExact_of_parts lowStrips highStrip'

/-- Theorem 1.3. -/
theorem final_classification : Classification := classification_of_parts lowStrips highStrip'

/-- Lemma 2.3. -/
theorem final_splitFive : SplitFive := splitFive

/-- Lemma 2.3 with the end point `p = 1`. -/
theorem final_splitFiveFull : SplitFiveFull := splitFiveFull

/-- (2.5) -/
theorem final_grid : Grid := grid

/-- Lemma 2.4, the best sizes. -/
theorem final_sizesFive : Sizes := sizes

/-- Lemma 2.4, the expansion of the maximum. -/
theorem final_sizesExpansion : SizesExpansion := sizesExpansion

/-- Theorem 2.5, the local theorem. -/
theorem final_localFive : LocalFive := localFive

/-- Theorem 7.2, stability. -/
theorem final_stableFive : StableFive := stableFive_of_parts lowStrips highStrip'

/-- Stability with a rate, for every largest neighbourhood. -/
theorem final_stableRate (P₀ : ℝ) (h : 1 < P₀) : StableLinearOn (Set.Icc P₀ (511 / 100)) :=
  stableLinearOf P₀ (511 / 100) _ h.le (rangeFive h) fun _ _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩

/-- Corollary 7.3. -/
theorem final_uniqueFive : UniqueFive := uniqueFive_of_parts lowStrips highStrip'

/-- Theorem 1.1 in full: the bound for all `p ≥ 1`, all `n` and all 5-graphs with independent neighbourhoods. -/
theorem final_bound (p : ℝ) (hp : 1 ≤ p) (n : ℕ) (G : KGraph 5 (Fin n)) (hG : G.IndepNbhds) : G.S p ≤ lam 5 p * (n : ℝ) ^ (4 + p) := final_fiveBound.1 p hp n G hG

end PowersFive
