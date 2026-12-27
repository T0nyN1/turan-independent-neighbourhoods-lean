import PowersFive.High.Band105
import PowersFive.High.Band106
import PowersFive.High.Band107
import PowersFive.High.Band108
import PowersFive.High.Band109
import PowersFive.High.Down110

/-!
# The band around `2 / 3` and the maximiser: `.05 ≤ p - 1 < .101`

The strips `BandNNN` in the form that `PowersFive/Join.lean` needs.
-/

namespace PowersFive.High

open PowersFive.Low

/-- The band for `.05 ≤ p - 1 < .07`. -/
theorem band50 : RangeOn (cset (101 / 100) 50 70 664 680) := by
  refine (Band105.band.union Band106.band).mono fun q hq => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := hq
  push_cast at h2 h3 h4 h5
  rcases le_total q.1 (106 / 100) with g | g
  · exact Or.inl ⟨by push_cast; linarith, by push_cast; linarith, by push_cast; linarith, by push_cast; linarith⟩
  · exact Or.inr ⟨by push_cast; linarith, by push_cast; linarith, by push_cast; linarith, by push_cast; linarith⟩

/-- The band for `.07 ≤ p - 1 < .101`; above `p = 1.10` it is part of `strip110`. -/
theorem band70 : RangeOn (cset (101 / 100) 70 101 664 683) := by
  refine ((Band107.band.union Band108.band).union (Band109.band.union strip110)).mono fun q hq => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := hq
  push_cast at h2 h3 h4 h5
  rcases le_total q.1 (108 / 100) with g | g
  · exact Or.inl (Or.inl ⟨by push_cast; linarith, by push_cast; linarith, by push_cast; linarith, by push_cast; linarith⟩)
  rcases le_total q.1 (109 / 100) with g' | g'
  · exact Or.inl (Or.inr ⟨by push_cast; linarith, by push_cast; linarith, by push_cast; linarith, by push_cast; linarith⟩)
  rcases le_total q.1 (110 / 100) with g'' | g''
  · exact Or.inr (Or.inl ⟨by push_cast; linarith, by push_cast; linarith, by push_cast; linarith, by push_cast; linarith⟩)
  · exact Or.inr (Or.inr ⟨g'', by linarith, by linarith, by linarith⟩)

end PowersFive.High
