import PowersFive.High.Down
import PowersFive.High.Strip125
import PowersFive.High.Strip127
import PowersFive.High.Strip129
import PowersFive.High.Strip130
import PowersFive.High.Strip132
import PowersFive.High.Strip134
import PowersFive.High.Strip135
import PowersFive.High.Strip137
import PowersFive.High.Strip139

/-!
# The strips from `p = 1.25` on
-/

namespace PowersFive

namespace High

theorem all125 : RangeOn (pStrip 125 511) :=
  joinP (joinP (joinP (joinP 
    (joinP (joinP (joinP (joinP (joinP Strip125.strip Strip127.strip) Strip129.strip) Strip130.strip) Strip132.strip) Strip134.strip) Strip135.strip) Strip137.strip) Strip139.strip)
    all140

end High

/-- The range `125 / 100 ≤ p ≤ 511 / 100`. -/
theorem strip125 : RangeOn (Strip (125 / 100) (511 / 100)) := by
  refine High.all125.mono fun q hq => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hq
  exact ⟨by push_cast; linarith, by push_cast; linarith, h3, h4⟩

end PowersFive
