import Powers.Stable.ExactFour

/-!
# Part Stable: the bound, stability and the exact result for 4-graphs

* `equalBest`, `equalNear`, `edgeDensity`: no hypotheses.
* `fourBound_of`: Theorem 1.2 (i).
* `stableFour_of`, `stableLinear_of`: stability, uniformly in `p ∈ [1, P]`.
* `fourExact_of`: Theorem 1.2 (ii).

The only hypothesis that needs certificates for `1 ≤ p ≤ 3.89` is `RangeFour`; `Powers/Stable/Glue.lean` puts it together from regions.
-/

namespace Powers

theorem stableFour_of (hR : RangeFour) (hH : Hinge) (hC : Crude) (hM : MainIneq) (hA : AdmSmall) (hS : SplitFour) : StableFour :=
  stableFour_of_range hS (range_all hR hH ⟨hC, hM, hA⟩)

theorem stableLinear_of (hR : RangeFour) (hH : Hinge) (hC : Crude) (hM : MainIneq) (hA : AdmSmall) (hS : SplitFour) : StableLinear :=
  stableLinear_of_range hS (range_all hR hH ⟨hC, hM, hA⟩)

end Powers
