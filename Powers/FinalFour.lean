import Powers.FinalK
import Powers.Stable
import Powers.Main
import Powers.Adm
import Powers.Local
import Powers.Assemble
import Powers.Low
import Powers.Band

/-!
# Paper III: the theorems on `4`-graphs for all `p ≥ 1`

Theorems 1.2, 7.1, 8.1, 8.6 and their corollaries. Numbers are those of the paper.
The bound for `1 ≤ p ≤ 3.89` and `1/2 ≤ a ≤ 0.722` is `rangeFour`; it replaces Propositions 7.7, 7.11 and 7.15 of the paper.
-/

namespace Powers

/-- The bound for `1 ≤ p ≤ 3.89`, `1/2 ≤ a ≤ 0.722`: `low` for `p ≤ 8/5`, `Band.band` for `8/5 ≤ p ≤ 49/20`, `tail_of` for larger `p`. -/
theorem rangeFour : RangeFour := rangeFour_of_parts low Band.band

/-- Theorem 7.1, that is Theorem 1.2 (i), and `p₀(4) = 1`. -/
theorem final_fourBound : FourBound := fourBound_of rangeFour hinge crude mainIneq admSmall
/-- Stability, qualitative form. -/
theorem final_stableFour : StableFour := stableFour_of rangeFour hinge crude mainIneq admSmall splitFour
/-- Theorem 8.6. -/
theorem final_stableLinear : StableLinear := stableLinear_of rangeFour hinge crude mainIneq admSmall splitFour
/-- Theorem 8.1, that is Theorem 1.2 (ii). -/
theorem final_fourExact : FourExact := fourExact_of final_stableFour localFour
/-- Proposition 8.15 and Corollary 8.16. -/
theorem final_squaresFour : SquaresFour := squaresFour_of final_fourExact
/-- Corollary 8.14. -/
theorem final_uniqueFour : UniqueFour := uniqueFour_of final_fourExact sizes

end Powers
