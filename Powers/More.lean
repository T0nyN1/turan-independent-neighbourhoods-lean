import Powers.Defs

/-!
# Further statements of paper III

In addition to `Powers/Defs.lean`.
-/

namespace Powers

open Finset

variable {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- (2.5): `λ_{k,p}` is the constant of the odd `k`-graphs, for all `k ≥ 3`, `p ≥ 1`. -/
def OddValue : Prop :=
  ∀ (k : ℕ) (p : ℝ), 3 ≤ k → 1 ≤ p →
    (∀ (n : ℕ) (A : Finset (Fin n)), 1 ≤ n → (odd k A).S p ≤ lam k p * (n : ℝ) ^ ((k : ℝ) - 1 + p)) ∧
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∃ A : Finset (Fin n),
      lam k p * (n : ℝ) ^ ((k : ℝ) - 1 + p) - C * (n : ℝ) ^ ((k : ℝ) - 2 + p) ≤ (odd k A).S p

/-- Theorem 5.1 and the second sentence of Proposition 5.3 (ii). -/
def NotOptimalLinear : Prop :=
  (∃ k₀ : ℕ, ∀ k ≥ k₀, ¬ AsympOptimal k ((k : ℝ) / 6)) ∧ 8 / 5 ≤ p₀ 6 ∧ 11 / 5 ≤ p₀ 7 ∧ ∀ k : ℕ, 8 ≤ k → 2 ≤ p₀ k

/-- The second part of Theorem 6.2. -/
def PowersFour : Prop :=
  ∀ (n : ℕ) (G : KGraph 4 (Fin n)) (D : ℕ), 4 ≤ n → G.IndepNbhds → G.MaxCodeg D → 722 / 1000 * (n : ℝ) ≤ D →
    (∀ p : ℝ, 1 ≤ p → G.S p ≤ F 4 p ((D : ℝ) / n) * (n : ℝ) ^ (3 + p) + p * (n : ℝ) ^ (2 + p)) ∧
    (G.edges.card : ℝ) ≤ (((D : ℝ) / n) ^ 3 * (1 - (D : ℝ) / n) + (D : ℝ) / n * (1 - (D : ℝ) / n) ^ 3) / 6 * (n : ℝ) ^ 4 + (n : ℝ) ^ 3 / 4

/-- Isomorphism of `k`-graphs on the same vertex set. -/
def Iso (G H : KGraph k V) : Prop := ∃ σ : Equiv.Perm V, ∀ e : Finset V, e ∈ G.edges ↔ e.map σ.toEmbedding ∈ H.edges

/-- Corollary 8.14. -/
def UniqueFour : Prop :=
  ∀ α : ℝ → ℝ, IsSplit α → ∀ P₀ P : ℝ, 1 < P₀ → P₀ < P → ∃ (n₀ : ℕ) (C : ℝ), ∀ n ≥ n₀, ∃ X : Finset ℝ,
    (∀ p ∈ X, p ∈ Set.Icc P₀ P) ∧ |(X.card : ℝ) - (α P - α P₀) * n| ≤ C ∧
    (∀ p ∈ Set.Icc P₀ P, p ∉ X → ∃ G : KGraph 4 (Fin n), G.Best p ∧ ∀ H : KGraph 4 (Fin n), H.Best p → Iso G H) ∧
    ∀ p ∈ X, ∃ G₁ G₂ : KGraph 4 (Fin n), G₁.Best p ∧ G₂.Best p ∧ ¬ Iso G₁ G₂ ∧
      ∀ H : KGraph 4 (Fin n), H.Best p → Iso G₁ H ∨ Iso G₂ H

/-- `ε_n` of Section 8.3. -/
noncomputable def epsn {n : ℕ} (G : KGraph 4 (Fin n)) (p : ℝ) : ℝ :=
  √(6 * lam 4 p - 6 * G.S p / (n : ℝ) ^ (3 + p)) + 1 / n

/-- Theorem 8.6; `T` is a triple with the largest codegree, so `A = N(T)` and `a = d(T) / n`. -/
def StableLinear : Prop :=
  ∀ P : ℝ, 1 ≤ P → (∃ η₀ C : ℝ, 0 < η₀ ∧ ∀ (n : ℕ) (G : KGraph 4 (Fin n)) (p : ℝ) (T : Finset (Fin n)), 1 ≤ p → p ≤ P →
      G.IndepNbhds → T.card = 3 → 0 < (G.nbhd T).card → (∀ T' : Finset (Fin n), T'.card = 3 → (G.nbhd T').card ≤ (G.nbhd T).card) →
      epsn G p ≤ η₀ → (dist G (odd 4 (G.nbhd T)) : ℝ) ≤ C * epsn G p * (n : ℝ) ^ 4 ∧
        6 * lam 4 p - 6 * F 4 p (((G.nbhd T).card : ℝ) / n) ≤ C * epsn G p) ∧
    ∀ α : ℝ → ℝ, IsSplit α → ∀ ζ : ℝ, 0 < ζ → ∃ η : ℝ, 0 < η ∧ ∀ (n : ℕ) (G : KGraph 4 (Fin n)) (p : ℝ) (T : Finset (Fin n)), 1 ≤ p → p ≤ P →
      G.IndepNbhds → T.card = 3 → 0 < (G.nbhd T).card → (∀ T' : Finset (Fin n), T'.card = 3 → (G.nbhd T').card ≤ (G.nbhd T).card) →
      epsn G p ≤ η → |((G.nbhd T).card : ℝ) / n - α p| ≤ ζ

end Powers
