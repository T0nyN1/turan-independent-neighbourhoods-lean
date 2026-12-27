import Turan5.Pair.Root
import Turan5.Pair.Left

/-!
# Supporting pairs: Lemma 3.5, the parameters in the root boxes, Lemma 3.14

* `pairExists : PairExists` (`Turan5/Pair/Exists.lean`)
* `intoRoot : IntoRoot` (`Turan5/Pair/Root.lean`)
* `leftWitness : LeftWitness` (here, from `Turan5/Pair/Left.lean`)
-/

namespace Turan5

open Finset Pair

/-- **Lemma 3.14** for the left witness: `d₀ > 0.03 a`. -/
theorem leftWitness : LeftWitness := by
  intro V _ _ G μ A I₀ I₁ κ r e η hc hη hA hS ha ha' he0 he h hr hr'
  have hκ : κ < 1 := lt_of_le_of_ne hS.κ_le fun h1 => hr.ne' (hS.r_eq h1)
  refine left_of_line hc hη hA ha ha' he0 he h hr hr' hS.κ_pos hS.κ_le hS.line hS.indep₀ ?_
  change 0 < yOf μ A I₀
  rw [hS.on₀]
  have h1 := mul_nonneg hS.κ_pos.le (dOf_nonneg hc.weight.pos A I₀)
  have h2 := mul_pos (sub_pos.2 hκ) hr
  linarith

end Turan5
