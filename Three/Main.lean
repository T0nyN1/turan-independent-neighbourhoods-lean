import Three.Bounds
import Three.Exact

/-! # The theorems of paper II: stability and the exact results. For the bounds see `Bounds.lean`, for the sizes `Sizes.lean`. -/

namespace Three

/-- Theorem 4.1. -/
theorem stability : Stability := stability_of density Conv.nodes (Conv.largeFirst_of density) Conv.hinge tight strict

/-- Theorem 1.3. -/
theorem exactMaximum : ExactMaximum := exactMaximum_of stability

/-- Theorem 1.3 for powers. -/
theorem exactPowers : ExactPowers := exactPowers_of exactMaximum

/-- Theorem 6.1. -/
theorem exactSquares : ExactSquares := exactSquares_of density Conv.nodes (Conv.largeFirst_of density) Conv.hinge tight strict

end Three
