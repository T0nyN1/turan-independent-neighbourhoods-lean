import Turan5.Defs

/-!
# Weighted 5-graphs and the steps of the proof of the density bound (Section 3 of the paper)

Every `Step…` is a proposition; the file `Turan5/Density.lean` derives `DensityBound` from them.
-/

namespace Turan5

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `1` if the five entries of `x` are distinct and form an edge, otherwise `0`. -/
def FiveGraph.ind (G : FiveGraph V) (x : Fin 5 → V) : ℝ :=
  if univ.image x ∈ G.edges then 1 else 0

/-- The probability `J₁(μ)` that five random vertices form an edge. -/
def FiveGraph.J (G : FiveGraph V) (μ : V → ℝ) : ℝ :=
  ∑ x : Fin 5 → V, (∏ i, μ (x i)) * G.ind x

/-- The link probability `ℓ(v)`: `v` and four random vertices form an edge. -/
def FiveGraph.link (G : FiveGraph V) (μ : V → ℝ) (v : V) : ℝ :=
  ∑ t : Fin 4 → V, (∏ i, μ (t i)) * G.ind (Fin.cons v t)

/-- A set of vertices that contains no edge. -/
def FiveGraph.Indep (G : FiveGraph V) (I : Finset V) : Prop := ∀ e ∈ G.edges, ¬ e ⊆ I

instance (G : FiveGraph V) : DecidablePred G.Indep := fun I =>
  inferInstanceAs (Decidable (∀ e ∈ G.edges, ¬ e ⊆ I))

/-- The weight of a set of vertices. -/
def wt (μ : V → ℝ) (I : Finset V) : ℝ := ∑ v ∈ I, μ v

/-- Positive weights with sum `1`. -/
structure IsWeight (μ : V → ℝ) : Prop where
  pos : ∀ v, 0 < μ v
  sum_one : ∑ v, μ v = 1

/-- The assumptions (3.22) of the paper: a counterexample with stationary weights. -/
structure Counterexample (G : FiveGraph V) (μ : V → ℝ) : Prop where
  nbhds : G.IndepNbhds
  weight : IsWeight μ
  stationary : ∀ v, G.link μ v = G.J μ
  large : 40 / 81 ≤ G.J μ

/-- The same assumptions with an error `η`: all link probabilities are close to `J₁(μ)`, and `J₁(μ)` is almost `40 / 81`.
With `η = 0` this is `Counterexample`; small positive `η` are used for the stability theorem. -/
structure Near (G : FiveGraph V) (μ : V → ℝ) (η : ℝ) : Prop where
  nbhds : G.IndepNbhds
  weight : IsWeight μ
  link : ∀ v, |G.link μ v - G.J μ| ≤ η
  large : 40 / 81 - η ≤ G.J μ

theorem Counterexample.near {G : FiveGraph V} {μ : V → ℝ} (h : Counterexample G μ) : Near G μ 0 :=
  ⟨h.nbhds, h.weight, fun v => by rw [h.stationary v]; simp, by linarith [h.large]⟩

/-- `A` is an independent set of maximum weight. -/
def FiveGraph.MaxIndep (G : FiveGraph V) (μ : V → ℝ) (A : Finset V) : Prop :=
  G.Indep A ∧ ∀ I, G.Indep I → wt μ I ≤ wt μ A

/-- Proposition 3.1: the weighted form of the density bound. -/
def WeightedBound : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : FiveGraph V), G.IndepNbhds →
    ∀ μ : V → ℝ, (∀ v, 0 ≤ μ v) → ∑ v, μ v = 1 → G.J μ < 40 / 81

/-- (3.1): uniform weights. -/
def StepUniform : Prop := WeightedBound → DensityBound

/-- Lemma 3.2 for `p = 1`: if the weighted bound fails, there is a counterexample with stationary weights. -/
def StepStationary : Prop :=
  (∀ (V : Type) [Fintype V] [DecidableEq V] (G : FiveGraph V) (μ : V → ℝ), ¬ Counterexample G μ) →
    WeightedBound

/-- Lemma 3.12. -/
def StepSmall : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : FiveGraph V) (μ : V → ℝ) (A : Finset V) (η : ℝ),
    Near G μ η → η ≤ 1 / 10 ^ 12 → G.MaxIndep μ A → 52 / 100 < wt μ A

/-- Lemmas 3.5, 3.13, 3.14 and 3.15: the range `0.52 ≤ a ≤ 0.655`. -/
def StepMiddle : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : FiveGraph V) (μ : V → ℝ) (A : Finset V) (η : ℝ),
    Near G μ η → η ≤ 1 / 10 ^ 12 → G.MaxIndep μ A → wt μ A ≤ 655 / 1000 → 52 / 100 ≤ wt μ A → False

/-- Proposition 3.16 (exact version). -/
def StepLarge : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : FiveGraph V) (μ : V → ℝ) (A : Finset V),
    Counterexample G μ → G.MaxIndep μ A → 655 / 1000 ≤ wt μ A → False

/-- The steps together give Theorem 1.1. -/
theorem density_of_steps (hu : StepUniform) (hs : StepStationary) (h1 : StepSmall) (h2 : StepMiddle)
    (h3 : StepLarge) : DensityBound := by
  refine hu (hs fun V _ _ G μ hc => ?_)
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
  · exact h2 V G μ A 0 hc.near (by norm_num) hM h (h1 V G μ A 0 hc.near (by norm_num) hM).le
  · exact h3 V G μ A hc hM h

end Turan5
