import Mathlib

/-!
# 5-graphs with independent neighbourhoods: definitions and the statements to be proved

Paper: "The Turán problem for 5-graphs with independent neighbourhoods" (paper I).
The statements use only the definitions of this file.
-/

namespace Turan5

open Finset

/-- A `5`-graph on the vertex set `V`: a finite set of `5`-element subsets of `V`. -/
@[ext]
structure FiveGraph (V : Type*) where
  /-- the edges -/
  edges : Finset (Finset V)
  /-- every edge has five elements -/
  card_eq_five : ∀ e ∈ edges, e.card = 5

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The neighbourhood `N(T) = {v : T ∪ {v} ∈ G}`. It is used for sets `T` with four elements. -/
def FiveGraph.nbhd (G : FiveGraph V) (T : Finset V) : Finset V :=
  univ.filter fun v => insert v T ∈ G.edges

/-- `G` has independent neighbourhoods: no neighbourhood of a `4`-set contains an edge. -/
def FiveGraph.IndepNbhds (G : FiveGraph V) : Prop :=
  ∀ T : Finset V, T.card = 4 → ∀ e ∈ G.edges, ¬ e ⊆ G.nbhd T

/-- The odd `5`-graph `O(A, V \ A)`: its edges are the `5`-sets that meet the complement of `A` in
an odd number of vertices and are not contained in it. -/
def odd (A : Finset V) : FiveGraph V where
  edges := ((univ : Finset V).powersetCard 5).filter fun e => Odd (e \ A).card ∧ ¬ Disjoint e A
  card_eq_five := fun _ he => (mem_powersetCard.1 (mem_filter.1 he).1).2

/-- The number of edges of `odd A` if `|V| = n` and `|A| = m`. -/
def exOdd (n m : ℕ) : ℕ := m.choose 4 * (n - m) + m.choose 2 * (n - m).choose 3

/-- The largest number of edges of an odd `5`-graph on `n` vertices. -/
def exOddMax (n : ℕ) : ℕ := (range (n + 1)).sup (exOdd n)

/-- The number of `5`-sets in which `G` and `H` differ. -/
def dist (G H : FiveGraph V) : ℕ := (symmDiff G.edges H.edges).card

/-- Theorem 1.1, first part. -/
def DensityBound : Prop :=
  ∀ (n : ℕ) (G : FiveGraph (Fin n)), G.IndepNbhds → (G.edges.card : ℝ) ≤ 40 / 81 * (n ^ 5 / 120)

/-- Theorem 4.2 (linear stability); it contains Theorem 1.2. -/
def LinearStability : Prop :=
  ∃ (n₀ : ℕ) (C : ℝ), ∀ n ≥ n₀, ∀ G : FiveGraph (Fin n), G.IndepNbhds →
    ∃ A : Finset (Fin n), (dist G (odd A) : ℝ) ≤ C * ((exOddMax n : ℝ) - G.edges.card)

/-- Theorem 1.2: the exact maximum for large `n`, and uniqueness up to isomorphism. -/
def ExactMaximum : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G : FiveGraph (Fin n), G.IndepNbhds →
    G.edges.card ≤ exOdd n ((2 * n + 4) / 3) ∧
    (G.edges.card = exOdd n ((2 * n + 4) / 3) →
      ∃ A : Finset (Fin n), A.card = (2 * n + 4) / 3 ∧ G = odd A)

/-- The number of edges of `odd A`. -/
def CardOdd : Prop :=
  ∀ (n : ℕ) (A : Finset (Fin n)), (odd A).edges.card = exOdd n A.card

/-- Odd `5`-graphs have independent neighbourhoods. -/
def IndepOdd : Prop := ∀ (n : ℕ) (A : Finset (Fin n)), (odd A).IndepNbhds

end Turan5
