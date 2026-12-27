import PowersFive.High.Main
import PowersFive.High.Strip156
import PowersFive.High.Strip154
import PowersFive.High.Strip152
import PowersFive.High.Strip150
import PowersFive.High.Strip148
import PowersFive.High.Strip146
import PowersFive.High.Strip144
import PowersFive.High.Strip142
import PowersFive.High.Strip140

/-!
# The strips below `p = 1.58`

`strip140`: the range `7 / 5 ≤ p ≤ 511 / 100` in one theorem.
-/

namespace PowersFive

namespace High

theorem all140 : RangeOn (pStrip 140 511) :=
  joinP (joinP (joinP (joinP (joinP (joinP (joinP (joinP (joinP Strip140.strip Strip142.strip) Strip144.strip) Strip146.strip) Strip148.strip) Strip150.strip) Strip152.strip)
    Strip154.strip) Strip156.strip) all

end High

/-- The range `7 / 5 ≤ p ≤ 511 / 100`. -/
theorem strip140 : RangeOn (Strip (7 / 5) (511 / 100)) := by
  refine High.all140.mono fun q hq => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hq
  exact ⟨by push_cast; linarith, by push_cast; linarith, h3, h4⟩

end PowersFive
