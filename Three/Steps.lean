import Three.Defs

/-! # The steps of the proofs of paper II -/

namespace Three

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `S_(c)`, the sum for `φ(t) = max (t - c) 0`. -/
noncomputable def ThreeGraph.hinge (G : ThreeGraph V) (x : V → ℝ) (c : ℝ) : ℝ := G.S x fun t => max (t - c) 0

/-- Lemma 2.3: the density theorem of Füredi, Pikhurko and Simonovits for weighted 3-graphs. -/
def Density : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : ThreeGraph V) (x : V → ℝ), G.Free → IsWeight x → G.hinge x 0 ≤ 4 / 9

/-- Lemma 2.4 with the additional estimate (2.2). -/
def Nodes : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : ThreeGraph V) (x : V → ℝ) (a : ℝ), IsWeight x → 1 / 2 ≤ a → a < 1 →
    (∀ i j, i ≠ j → G.w x i j ≤ a) → G.hinge x 0 ≤ 3 * a ^ 2 * (1 - a) → G.hinge x (1 - a) ≤ 2 * a * (1 - a) * (a - (1 - a)) →
      ∀ φ, Admissible φ → G.S x φ ≤ F φ a ∧ φ (1 - a) / (1 - a) * (3 * a ^ 2 * (1 - a) - G.hinge x 0) ≤ F φ a - G.S x φ

/-- Lemma 2.5 for the largest codegree, and the estimate (4.2) for the edges with at most one vertex in `A`. -/
def LargeFirst : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : ThreeGraph V) (x : V → ℝ) (A : Finset V), G.Free → IsWeight x →
    (∀ e ∈ G.edges, ¬ e ⊆ A) → 2 / 3 < ∑ i ∈ A, x i →
      G.hinge x 0 ≤ 3 * (∑ i ∈ A, x i) ^ 2 * (1 - ∑ i ∈ A, x i) ∧
      (∑ i ∈ A, x i < 1 → ∑ e ∈ G.edges with (e ∩ A).card ≤ 1, ∏ i ∈ e, x i ≤
        2 * (1 - ∑ i ∈ A, x i) / (3 * ∑ i ∈ A, x i - 2) * ((3 * (∑ i ∈ A, x i) ^ 2 * (1 - ∑ i ∈ A, x i) - G.hinge x 0) / 6))

/-- Proposition 2.7. -/
def Hinge : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : ThreeGraph V) (x : V → ℝ) (a : ℝ), G.Free → IsWeight x → G.MaxWeight x a →
    (13 + 2 * Real.sqrt 2) / 23 ≤ a → G.hinge x (1 - a) ≤ 2 * a * (1 - a) * (a - (1 - a))

/-- Proposition 3.1, with the estimate (3.6) in the form in which it is used for stability. -/
def Tight : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : ThreeGraph V) (x : V → ℝ) (a : ℝ), G.Free → IsWeight x → G.MaxWeight x a →
    117 / 200 ≤ a → a ≤ 6883 / 10000 →
      G.hinge x (1 - a) ≤ 2 * a * (1 - a) * (a - (1 - a)) ∧
      ∀ u v, u ≠ v → G.w x u v = a → G.hinge x 0 ≤ 3 * a ^ 2 * (1 - a) - 6 / 100 * distW G (odd (G.nbhd u v)) x

/-- Proposition 3.2, with the uniform gap that is used for stability. -/
def Strict : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : ThreeGraph V) (x : V → ℝ) (a : ℝ), G.Free → IsWeight x → G.MaxWeight x a →
    1 / 2 ≤ a → a ≤ 117 / 200 →
      G.hinge x 0 ≤ 3 * (16 / 25) ^ 2 * (9 / 25) - 1 / 500 ∧ G.hinge x (9 / 25) < 2 * (16 / 25) * (9 / 25) * (16 / 25 - 9 / 25)

end Three
