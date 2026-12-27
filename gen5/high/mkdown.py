# writes PowersFive/High/Down<P>.lean: the strips from P on joined with an earlier theorem.  usage: mkdown.py P old_module old_theorem strips...
import sys
from paths import OUT
P, mod, thm, S = int(sys.argv[1]), sys.argv[2], sys.argv[3], sys.argv[4:]; acc = 'Strip%s.strip' % S[0]
for i, x in enumerate(S[1:], 1): acc = '(joinP %s%s Strip%s.strip)' % ('' if i % 6 else '\n    ', acc, x)
open(OUT + 'Down%d.lean' % P, 'w').write('import %s\n%s\n/-!\n# The strips from `p = %.2f` on\n-/\n\nnamespace PowersFive\n\nnamespace High\n\ntheorem all%d : RangeOn (pStrip %d 511) :=\n  joinP %s\n    %s\n\nend High\n\n/-- The range `%d / 100 ≤ p ≤ 511 / 100`. -/\ntheorem strip%d : RangeOn (Strip (%d / 100) (511 / 100)) := by\n  refine High.all%d.mono fun q hq => ?_\n  obtain ⟨h1, h2, h3, h4⟩ := hq\n  exact ⟨by push_cast; linarith, by push_cast; linarith, h3, h4⟩\n\nend PowersFive\n' % (mod, ''.join('import PowersFive.High.Strip%s\n' % x for x in S), P / 100, P, P, acc, thm, P, P, P, P))
