# Lean text of a cell of lowrun.py
def lean_cell(nm, c, P):
    """defs and the theorem `RangeOn (cset P q0 q1 a0 a1)`; P: a rational number > 1 as text"""
    o = ['def g%s : PowersFive.Low.Tg := %s' % (nm, c['tg'])]; th = []
    for i, s in enumerate(c['sel']):
        k, kc, d1, d0, u = s['E']; o.append('def e%s_%d : PowersFive.Low.Env := ⟨%d, %d, %d, %d, %s⟩' % (nm, i, k, kc, d1, d0, 'true' if u else 'false')); o.append('def t%s_%d : PowersFive.Low.Tr := %s' % (nm, i, s['tree']))
        o.append('theorem k%s_%d : t%s_%d.ok e%s_%d g%s.T0 g%s.T1 %d %d %d %d 0 1024 2048 %d = true := by decide +kernel' % (nm, i, nm, i, nm, i, nm, nm, c['q0'], c['q1'], c['a0'], c['a1'], s['t1']))
    b = 'cset (%s) %d %d %d %d' % (P, c['q0'], c['q1'], c['a0'], c['a1']); D = '(by decide)'
    if len(c['sel']) == 1: o.append('theorem c%s : RangeOn (%s) :=\n  range_one %s rfl rfl rfl (by decide +kernel) k%s_0 (by norm_num)' % (nm, b, D, nm))
    else: o.append('theorem c%s : RangeOn (%s) :=\n  range_two %s %s rfl rfl rfl rfl rfl (by decide +kernel) k%s_0 k%s_1 (by norm_num)' % (nm, b, D, D, nm, nm))
    return '\n\n'.join(o)
