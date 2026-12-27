import Turan5.Weighted

/-!
# Stability and the maximum number of edges (Section 4 and Appendix A of the paper for `p = 1`): statements

The paper takes limits of sequences of 5-graphs. Here the same inequalities are used with an explicit error `η`, see `Near`.
-/

namespace Turan5

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The probability that five random vertices are an edge of exactly one of `G` and `O(A, V \ A)`; a 5-tuple with repeated
entries and one or three entries outside of `A` is counted as a difference. -/
def FiveGraph.loss (G : FiveGraph V) (μ : V → ℝ) (A : Finset V) : ℝ :=
  ∑ x : Fin 5 → V, (∏ i, μ (x i)) *
    if (univ.filter fun i => x i ∉ A).card = 1 ∨ (univ.filter fun i => x i ∉ A).card = 3 then 1 - G.ind x else G.ind x

/-- Proposition 3.16 with an error: for `a ≥ 0.655` the 5-graph is close to an odd one. -/
def NearLarge : Prop :=
  ∃ C : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : FiveGraph V) (μ : V → ℝ) (A : Finset V) (η : ℝ),
    Near G μ η → η ≤ 1 / 10 ^ 12 → G.MaxIndep μ A → 655 / 1000 ≤ wt μ A →
      G.loss μ A ≤ C * η ∧ (wt μ A - 2 / 3) ^ 2 ≤ C * η

/-- Stability for weights with almost equal link probabilities. -/
def NearStability : Prop :=
  ∃ C : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : FiveGraph V) (μ : V → ℝ) (η : ℝ),
    Near G μ η → η ≤ 1 / 10 ^ 12 → ∃ A : Finset V, G.loss μ A ≤ C * η ∧ (wt μ A - 2 / 3) ^ 2 ≤ C * η

/-- Theorem 4.1. -/
def Stability : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G : FiveGraph (Fin n), G.IndepNbhds →
    (40 / 81 - δ) * (n : ℝ) ^ 5 ≤ 120 * G.edges.card →
      ∃ A : Finset (Fin n), |(A.card : ℝ) / n - 2 / 3| ≤ ε ∧ (dist G (odd A) : ℝ) ≤ ε * (n : ℝ) ^ 5

/-- Theorem 4.3 (the local comparison for `p = 1`). -/
def LocalComparison : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G : FiveGraph (Fin n), G.IndepNbhds →
    ∀ A : Finset (Fin n), |(A.card : ℝ) / n - 2 / 3| ≤ ε → (dist G (odd A) : ℝ) ≤ ε * (n : ℝ) ^ 5 →
      ∃ A' : Finset (Fin n), ((symmDiff A A').card : ℝ) ≤ C * (dist G (odd A) / (n : ℝ) ^ 4) ∧
        c * dist G (odd A') ≤ ((odd A').edges.card : ℝ) - G.edges.card

/-- Lemma 4.8: the optimal split. -/
def OptimalSplit : Prop :=
  ∀ n ≥ 45, ∀ m ≤ n, exOdd n m = exOddMax n ↔ m = (2 * n + 4) / 3

/-- The largest number of edges of a 5-graph on `n` vertices with independent neighbourhoods. -/
noncomputable def exMax (n : ℕ) : ℕ := by
  classical
  exact ((univ : Finset (Finset (Finset (Fin n)))).filter fun E =>
    ∃ G : FiveGraph (Fin n), G.edges = E ∧ G.IndepNbhds).sup card

/-- Theorem 1.1, second part: the Turán density is `40 / 81`. -/
def DensityLimit : Prop :=
  Filter.Tendsto (fun n : ℕ => (exMax n : ℝ) / n.choose 5) Filter.atTop (nhds (40 / 81))

/-- The three ranges of `a` together. -/
theorem nearStability_of (h1 : StepSmall) (h2 : StepMiddle) (h3 : NearLarge) : NearStability := by
  obtain ⟨C, hC⟩ := h3
  refine ⟨C, fun V _ _ G μ η hN hη => ?_⟩
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image
    ((univ : Finset (Finset V)).filter fun I => G.Indep I) (wt μ)
    ⟨∅, by
      simp only [mem_filter, mem_univ, true_and]
      intro e he h
      have := G.card_eq_five e he
      rw [Finset.subset_empty.1 h] at this
      simp at this⟩
  have hM : G.MaxIndep μ A := ⟨(mem_filter.1 hA).2, fun I hI => hmax I (mem_filter.2 ⟨mem_univ _, hI⟩)⟩
  rcases le_total (wt μ A) (655 / 1000) with h | h
  · exact (h2 V G μ A η hN hη hM h (h1 V G μ A η hN hη hM).le).elim
  · exact ⟨A, hC V G μ A η hN hη hM h⟩

end Turan5
