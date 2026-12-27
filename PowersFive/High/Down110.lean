import PowersFive.High.Down125
import PowersFive.High.Strip110
import PowersFive.High.Strip111
import PowersFive.High.Strip112
import PowersFive.High.Strip113
import PowersFive.High.Strip114
import PowersFive.High.Strip115
import PowersFive.High.Strip116
import PowersFive.High.Strip117
import PowersFive.High.Strip118
import PowersFive.High.Strip119
import PowersFive.High.Strip120
import PowersFive.High.Strip122
import PowersFive.High.Strip123
import PowersFive.High.Strip124

/-!
# The strips from `p = 1.10` on
-/

namespace PowersFive

namespace High

theorem all110 : RangeOn (pStrip 110 511) :=
  joinP (joinP (joinP 
    (joinP (joinP (joinP (joinP (joinP (joinP 
    (joinP (joinP (joinP (joinP (joinP Strip110.strip Strip111.strip) Strip112.strip) Strip113.strip) Strip114.strip) Strip115.strip) Strip116.strip) Strip117.strip) Strip118.strip) Strip119.strip) Strip120.strip) Strip122.strip) Strip123.strip) Strip124.strip)
    all125

end High

/-- The range `110 / 100 ≤ p ≤ 511 / 100`. -/
theorem strip110 : RangeOn (Strip (110 / 100) (511 / 100)) := by
  refine High.all110.mono fun q hq => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hq
  exact ⟨by push_cast; linarith, by push_cast; linarith, h3, h4⟩

end PowersFive
