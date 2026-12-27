import PowersFive.Dual

/-!
# The corner `p → 1`, `a` near `2/3`: statements

Write `q = p - 1`, `b = 1 - a`, `Z = ze b`, `X = a - th Z`. The slope of the selection is `14/25` for `a ≤ 2/3` and `27/50` for `a > 2/3`.

* `OuterCorner`: the part `ze ≥ 1/16`. It comes from two ordinary leaves and is proved in `PowersFive/Low/Outer.lean`.
* `CornerCert`: what this folder proves, see `Main.lean`.
-/

namespace PowersFive.Low.Corner

open PowersFive.Dual

/-- The pairs with `P₀ ≤ p ≤ 1.01` and `0.662 ≤ a ≤ 0.677`. -/
def cornerSet (P₀ : ℝ) : Set (ℝ × ℝ) := {q | P₀ ≤ q.1 ∧ q.1 ≤ 101 / 100 ∧ 331 / 500 ≤ q.2 ∧ q.2 ≤ 677 / 1000}

/-- Certificates with a uniform slack for `ze ≥ 1/16`, from two leaves: slope `14/25` for `a ∈ [0.661, 2/3]`, slope `27/50` for `a ∈ [2/3, 0.678]`.
The constants may depend on `P₀`. -/
def OuterCorner : Prop :=
  ∀ P₀ : ℝ, 1 < P₀ → ∃ K σ : ℝ, 0 < σ ∧ ∀ p a k ze th X Z : ℝ, P₀ ≤ p → p ≤ 101 / 100 →
    (661 / 1000 ≤ a ∧ a ≤ 2 / 3 ∧ k = 14 / 25 ∨ 2 / 3 ≤ a ∧ a ≤ 678 / 1000 ∧ k = 27 / 50) →
    1 / 16 ≤ ze → ze ≤ 1 → 1 ≤ th → th * k ≤ 1 → Z = ze * (1 - a) → X = a - th * Z → CertS K σ p a k X Z []

/-- One selection is enough in the corner, for every `P₀ > 1`. -/
def CornerCert : Prop := ∀ P₀ : ℝ, 1 < P₀ → CertOne (cornerSet P₀)

end PowersFive.Low.Corner
