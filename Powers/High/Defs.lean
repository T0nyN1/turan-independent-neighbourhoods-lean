import Powers.Stable.Glue

/-!
# Exponents from 8/5 to 3.89: the scalar inequalities

`b = 1 - a`. All quantities are divided by `a ^ (p - 1)`; `B` stands for `(b / a) ^ (p - 1)`. For a triple `S` the numbers `X` and `Z` are
`|N(S) ∩ A| / n` and `|N(S) \ A| / n`, so `0 ≤ X`, `0 ≤ Z ≤ b` and `X + Z ≤ a`.

* `vee a δ M X Z` bounds `6 S_p / n ^ (3 + p)` if `X` is not close to `0`; this follows from equal contributions of the vertices of
  `N(S) ∩ A`. Here `M` is an upper bound for `s - δ x` over all triples with one vertex in `B`.
* (i) A triple with one vertex in `B` for which `s - δ x` is maximal has `s - δ x ≤ a - δ (a - y₀)`.
* (ii) With this value of `M`, no triple lies above the segment from `(0, b)` to `(a - y₁, y₁)`.
* (iii) Then one selected triple settles the triples with one vertex in `B`.
-/

namespace Powers.High

/-- The bound from equal contributions over `N(S) ∩ A`, divided by `a ^ (p - 1)`. -/
def vee (a δ M X Z : ℝ) : ℝ :=
  3 * a * (1 - a) * M - 3 * X * Z * (M - (1 - δ) * (1 - X - Z) - δ * (1 - a - Z)) + (1 - a) ^ 3 - Z ^ 3

/-- The value of `γ₁ - ω₁`, bounded by a chord: `γ₁ = s ^ p + l₁ x + l₂ y`, `ω₁` its value at `(a, 0)`. -/
def gee (a m l₁ l₂ X Z : ℝ) : ℝ := l₂ * Z - l₁ * (a - X) - m * (a - X - Z)

/-- The scalar inequalities for one pair `(p, a)`. `Λ` is a lower bound for `6 lam 4 p / a ^ (p - 1)`, `m` is the slope of the chord of
`s ^ p` between `1 - a` and `a`, `l₁` and `l₂` are the multipliers. -/
structure Good (a B δ Λ y₀ y₁ m l₁ l₂ η : ℝ) : Prop where
  delta : 0 ≤ δ
  y₀_nonneg : 0 ≤ y₀
  y₁_nonneg : 0 ≤ y₁
  y₁_le : y₁ ≤ 1 - a
  slope : m * (2 * a - 1) = a - (1 - a) * B
  slope_nonneg : 0 ≤ m
  mult : m * (2 * a - 1) ≤ l₂ * (a - y₁)
  small : 1 - a ≤ a - δ * (a - y₀)
  corner : l₂ * (1 - a) ≤ m * (2 * a - 1) + l₁ * a
  one : ∀ X Z : ℝ, 0 ≤ X → 0 ≤ Z → Z ≤ 1 - a → X + Z ≤ a → a - δ * (a - y₀) ≤ X + Z - δ * X →
    vee a δ (X + Z - δ * X) X Z ≤ Λ - η
  two : ∀ X Z : ℝ, 0 ≤ X → 0 ≤ Z → Z ≤ 1 - a → X + Z ≤ a → (2 * a - 1) * X ≤ (X + Z - (1 - a)) * (a - y₁) →
    vee a δ (a - δ * (a - y₀)) X Z ≤ Λ - η
  three : ∀ X Z : ℝ, 0 ≤ X → 0 ≤ Z → Z ≤ 1 - a → X + Z ≤ a → 1 - a ≤ X + Z → (X + Z - (1 - a)) * (a - y₁) ≤ (2 * a - 1) * X →
    0 ≤ gee a m l₁ l₂ X Z →
    a ^ 2 * (1 - a) * gee a m l₁ l₂ X Z ≤
      X ^ 2 * Z * (m * (2 * a - 1) + l₁ * a - l₂ * (1 - a) + 2 * gee a m l₁ l₂ X Z) + m / 3 * Z ^ 3 * (X + Z - (1 - a))

/-- The scalar inequalities on a set of pairs `(p, a)`, with fixed margins `η` and `θ`. -/
def GoodOn (Q : Set (ℝ × ℝ)) (η θ : ℝ) : Prop :=
  ∀ q ∈ Q, ∃ B δ Λ y₀ y₁ m l₁ l₂ : ℝ, B * q.2 ^ (q.1 - 1) = (1 - q.2) ^ (q.1 - 1) ∧ δ * (3 + q.1) ≤ 1 - B ∧
    Λ * q.2 ^ (q.1 - 1) ≤ 6 * lam 4 q.1 ∧ 0 ≤ l₁ ∧ 3 * l₁ ≤ (1 - θ) * B ∧ m ≤ 10 ∧ 0 ≤ l₂ ∧ l₂ ≤ 10 ∧ Good q.2 B δ Λ y₀ y₁ m l₁ l₂ η

end Powers.High
