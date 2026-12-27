import Turan5.Uniform.Basic
import Turan5.Weighted

/-!
# The projection to an independent set and weak duality (Sections 3.4 and 3.6 of the paper)

Patterns are ordered here: a pattern is a function `Fin 5 → Fin 4` or `Fin 4 → Fin 4` with values in the four atoms
`0 = A \ I`, `1 = A ∩ I`, `2 = B \ I`, `3 = B ∩ I`, where `B` is the complement of `A`. No multinomial coefficients occur.
-/

namespace Turan5

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The atom that contains `v`. -/
def atom (A I : Finset V) (v : V) : Fin 4 :=
  if v ∈ A then (if v ∈ I then 1 else 0) else (if v ∈ I then 3 else 2)

/-- The weight of the part of `N` in the atom `i`. -/
def atomWt (μ : V → ℝ) (A I N : Finset V) (i : Fin 4) : ℝ := wt μ (N.filter fun v => atom A I v = i)

/-- The vector `u` of the weights of the atoms. -/
def atomVec (μ : V → ℝ) (A I : Finset V) (i : Fin 4) : ℝ := atomWt μ A I univ i

/-- The number of entries of a pattern in `B`. -/
def numB {k : ℕ} (x : Fin k → Fin 4) : ℕ := (univ.filter fun i => 2 ≤ x i).card

/-- A pattern is allowed if not all of its entries lie in `A` and not all of them lie in `I`. -/
def Allowed (x : Fin 5 → Fin 4) : Prop := (∃ i, 2 ≤ x i) ∧ ∃ i, x i = 0 ∨ x i = 2

instance (x : Fin 5 → Fin 4) : Decidable (Allowed x) := inferInstanceAs (Decidable (_ ∧ _))

/-- The value of the symmetric form with coefficients `C` at `u`: `Σ_x u(x₁)⋯u(x₅) C(x)`. -/
def formVal (C : (Fin 5 → Fin 4) → ℝ) (u : Fin 4 → ℝ) : ℝ := ∑ x : Fin 5 → Fin 4, (∏ i, u (x i)) * C x

/-- The dual coefficient (3.19) of the paper; `ι` is the set of rows, `ε = 1` or `-1` the sign of the prices. -/
noncomputable def dualCoef {ι : Type} [Fintype ι] (α β : ι → Fin 4 → ℝ) (ω : Fin 4 → ℝ)
    (ξ : ι → (Fin 4 → Fin 4) → ℝ) (π : ℕ → ℝ) (ε : ℝ) (x : Fin 5 → Fin 4) : ℝ :=
  1 / 5 * ∑ k, (40 / 81 * ω (x k) + ∑ ρ, β ρ (x k) * ξ ρ (k.removeNth x)) +
    if Allowed x then
      max 0 (1 + ε * π (numB x) - 1 / 5 * ∑ k, (ω (x k) + ∑ ρ, α ρ (x k) * ξ ρ (k.removeNth x)))
    else 0

/-- The probability that five random vertices form an edge and have exactly `j` entries outside of `A`, divided by `J`. -/
noncomputable def edgeShare (G : FiveGraph V) (μ : V → ℝ) (A : Finset V) (j : ℕ) : ℝ :=
  (∑ x : Fin 5 → V, if (univ.filter fun i => x i ∉ A).card = j then (∏ i, μ (x i)) * G.ind x else 0) / G.J μ

/-- One projection, with the error `η`. `ξ` need not be symmetric in the statement if this is not needed; symmetry is available as a hypothesis. -/
def ProjectionBound : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : FiveGraph V) (μ : V → ℝ) (A I : Finset V)
    (ι : Type) [Fintype ι] (α β : ι → Fin 4 → ℝ) (ω : Fin 4 → ℝ) (ξ : ι → (Fin 4 → Fin 4) → ℝ) (π : ℕ → ℝ) (ε Ω η : ℝ),
    Near G μ η → G.Indep A → G.Indep I → (∀ i, |ω i| ≤ Ω) →
    (∀ ρ γ, 0 ≤ ξ ρ γ) → (∀ ρ γ (σ : Equiv.Perm (Fin 4)), ξ ρ (γ ∘ σ) = ξ ρ γ) →
    (∀ ρ T, T.card = 4 → ∑ i, α ρ i * atomWt μ A I (G.nbhd T) i ≤ ∑ i, β ρ i * atomVec μ A I i) →
    (∀ ρ, 0 ≤ ∑ i, β ρ i * atomVec μ A I i) →
    min (40 / 81) (G.J μ) * ∑ j ∈ range 6, (1 + ε * π j) * edgeShare G μ A j ≤
      formVal (dualCoef α β ω ξ π ε) (atomVec μ A I) + 2 * Ω * η

/-- Two projections with shared prices (Proposition 3.11, before the convex hulls are used). -/
def TwoProjections : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : FiveGraph V) (μ : V → ℝ) (A : Finset V) (I : Fin 2 → Finset V)
    (ι : Type) [Fintype ι] (α β : ι → Fin 4 → ℝ) (ω : Fin 2 → Fin 4 → ℝ) (ξ : Fin 2 → ι → (Fin 4 → Fin 4) → ℝ)
    (π : ℕ → ℝ) (η : ℝ),
    Near G μ η → G.Indep A → (∀ s, G.Indep (I s)) → (∀ s i, |ω s i| ≤ 100) →
    (∀ s ρ γ, 0 ≤ ξ s ρ γ) → (∀ s ρ γ (σ : Equiv.Perm (Fin 4)), ξ s ρ (γ ∘ σ) = ξ s ρ γ) →
    (∀ s ρ T, T.card = 4 → ∑ i, α ρ i * atomWt μ A (I s) (G.nbhd T) i ≤ ∑ i, β ρ i * atomVec μ A (I s) i) →
    (∀ s ρ, 0 ≤ ∑ i, β ρ i * atomVec μ A (I s) i) →
    80 / 81 - 500 * η ≤ formVal (dualCoef α β (ω 0) (ξ 0) π 1) (atomVec μ A (I 0)) +
      formVal (dualCoef α β (ω 1) (ξ 1) π (-1)) (atomVec μ A (I 1))

/-- Lemma 3.10: a form with symmetric coefficients is at most `B` on the convex hull of `𝒱` if all its values at five
vectors of `𝒱` are at most `B`. -/
def ConvexBound : Prop :=
  ∀ (C : (Fin 5 → Fin 4) → ℝ) (𝒱 : Set (Fin 4 → ℝ)) (B : ℝ) (u : Fin 4 → ℝ), u ∈ convexHull ℝ 𝒱 →
    (∀ v : Fin 5 → Fin 4 → ℝ, (∀ i, v i ∈ 𝒱) → ∑ x : Fin 5 → Fin 4, (∏ i, v i (x i)) * C x ≤ B) →
    formVal C u ≤ B

end Turan5
