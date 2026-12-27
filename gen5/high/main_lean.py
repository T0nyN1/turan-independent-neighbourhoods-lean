# writes PowersFive/High/Main.lean from the list of strips with a Lean file
import os, sys
from paths import OUT
L = [158, 161, 164, 167, 170, 175, 180, 187, 195, 205, 218, 232, 250, 270, 300, 340, 390, 450, 511]
acc = 'Strip158.strip'
for P in L[1:-1]: acc = '(joinP %s\n    Strip%d.strip)' % (acc, P)
open(OUT + 'Main.lean', 'w').write('import PowersFive.Assemble\n' + ''.join('import PowersFive.High.Strip%d\n' % P for P in L[:-1]) + '''
/-!
# Part High: `79/50 ≤ p ≤ 511/100`

Each strip is proved in its own file by certificates; here they are joined.
-/

namespace PowersFive.High

theorem all : RangeOn (pStrip 158 511) :=
  %s

end PowersFive.High

namespace PowersFive

/-- Part High. -/
theorem highStrip : HighStrip := by
  refine High.all.mono fun q hq => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hq
  exact ⟨by push_cast; linarith, by push_cast; linarith, h3, h4⟩

end PowersFive
''' % acc)
