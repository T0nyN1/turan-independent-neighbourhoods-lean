import PowersFive.Assemble
import PowersFive.High.Strip158
import PowersFive.High.Strip161
import PowersFive.High.Strip164
import PowersFive.High.Strip167
import PowersFive.High.Strip170
import PowersFive.High.Strip175
import PowersFive.High.Strip180
import PowersFive.High.Strip187
import PowersFive.High.Strip195
import PowersFive.High.Strip205
import PowersFive.High.Strip218
import PowersFive.High.Strip232
import PowersFive.High.Strip250
import PowersFive.High.Strip270
import PowersFive.High.Strip300
import PowersFive.High.Strip340
import PowersFive.High.Strip390
import PowersFive.High.Strip450

/-!
# Part High: `79/50 ≤ p ≤ 511/100`

Each strip is proved in its own file by certificates; here they are joined.
-/

namespace PowersFive.High

theorem all : RangeOn (pStrip 158 511) :=
  (joinP (joinP (joinP (joinP (joinP (joinP (joinP (joinP (joinP (joinP (joinP (joinP (joinP (joinP (joinP (joinP (joinP Strip158.strip
    Strip161.strip)
    Strip164.strip)
    Strip167.strip)
    Strip170.strip)
    Strip175.strip)
    Strip180.strip)
    Strip187.strip)
    Strip195.strip)
    Strip205.strip)
    Strip218.strip)
    Strip232.strip)
    Strip250.strip)
    Strip270.strip)
    Strip300.strip)
    Strip340.strip)
    Strip390.strip)
    Strip450.strip)

end PowersFive.High

namespace PowersFive

/-- Part High. -/
theorem highStrip : HighStrip := by
  refine High.all.mono fun q hq => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hq
  exact ⟨by push_cast; linarith, by push_cast; linarith, h3, h4⟩

end PowersFive
