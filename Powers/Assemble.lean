import Powers.Tail
import Powers.Hinge
import Powers.Stable.Glue

/-!
# `RangeFour` from the two remaining regions

`Low` is `1 ≤ p ≤ 8/5`, `High` is `8/5 ≤ p ≤ 49/20`; the exponents `p ≥ 49/20` follow from `p = 12/5`.
-/

namespace Powers

/-- the region of part Low -/
def LowSet : Set (ℝ × ℝ) := {q | 1 ≤ q.1 ∧ q.1 ≤ 8 / 5 ∧ 1 / 2 ≤ q.2 ∧ q.2 ≤ 722 / 1000}

/-- the region of part High -/
def HighSet : Set (ℝ × ℝ) := {q | 8 / 5 ≤ q.1 ∧ q.1 ≤ 49 / 20 ∧ 1 / 2 ≤ q.2 ∧ q.2 ≤ 722 / 1000}

theorem rangeFour_of_parts (hL : RangeOn LowSet) (hH : RangeOn HighSet) : RangeFour := by
  have h1 := tail_of_rangeOn hinge (hH.mono (Q' := {q | q.1 = 12 / 5 ∧ 1 / 2 ≤ q.2 ∧ q.2 ≤ 722 / 1000}) fun q hq => by
    obtain ⟨h, h2, h3⟩ := hq
    exact ⟨by rw [h]; norm_num, by rw [h]; norm_num, h2, h3⟩)
  refine rangeFour_of ((hL.union hH).union h1) fun p a hp hp2 ha ha2 => ?_
  rcases le_total p (8 / 5) with h | h
  · exact Or.inl (Or.inl ⟨hp, h, ha, ha2⟩)
  · rcases le_total p (49 / 20) with h' | h'
    · exact Or.inl (Or.inr ⟨h, h', ha, ha2⟩)
    · exact Or.inr ⟨h', hp2, ha, ha2⟩

end Powers
