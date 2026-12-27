import Turan5.Uniform
import Turan5.Proj
import Turan5.Kernel
import Turan5.Small
import Turan5.Pair
import Turan5.Boxes
import Turan5.Large
import Turan5.Covered

/-! # The Turán density (Section 3 of the paper): all steps together -/

namespace Turan5

open Finset

/-- The steps together give Proposition 3.1. -/
theorem weighted_of_steps (hs : StepStationary) (h1 : StepSmall) (h2 : StepMiddle) (h3 : StepLarge) : WeightedBound := by
  refine hs fun V _ _ G μ hc => ?_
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

theorem testSound' : TestSound := testSound convexBound

/-- Section 3.4 to 3.11: the range `0.52 ≤ a ≤ 0.655`. -/
theorem stepMiddle : StepMiddle :=
  intoRoot pairExists (highSound twoProjections testSound' leftWitness) (lowSound twoProjections testSound')
    highCovered lowCovered

/-- Proposition 3.1. -/
theorem weightedBound : WeightedBound := weighted_of_steps stepStationary stepSmall stepMiddle stepLarge

/-- Theorem 1.1, first part. -/
theorem densityBound : DensityBound := stepUniform weightedBound

end Turan5
