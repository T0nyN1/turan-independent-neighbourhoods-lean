import Three.Exact.General
import Three.Exact.Squares

/-! # Section 4: stability and the exact maximum

The sum for `O(A, V \ A)`, the stability theorem, Theorem 1.3 for strictly convex functions and for powers, and
Theorem 6.1 for the sum of squares with `n ≥ 10⁶`. The step statements that are used are hypotheses here. -/

namespace Three

theorem sumOdd : SumOdd := fun φ n A _ h0 => by
  rw [Exact.sum_odd_eq A h0, Fintype.card_fin]

/-- Stability. -/
theorem stability_of (hD : Density) (hN : Nodes) (hL : LargeFirst) (hH : Hinge) (hT : Tight)
    (hS : Strict) : Stability :=
  Exact.stability hD hN hL hH hT hS

/-- Theorem 1.3 for strictly convex functions. -/
theorem exactMaximum_of (hS : Stability) : ExactMaximum := Exact.exactMaximum hS

/-- Theorem 1.3 for powers. -/
theorem exactPowers_of (hE : ExactMaximum) : ExactPowers := Exact.exactPowers hE

/-- Theorem 6.1. -/
theorem exactSquares_of (hD : Density) (hN : Nodes) (hL : LargeFirst) (hH : Hinge) (hT : Tight)
    (hS : Strict) : ExactSquares :=
  Exact.exactSquares hD hN hL hH hT hS

end Three
