# Type S cells between the far cells and the band, one q-interval for each strip.  usage: near.py P0 P1 [P0 P1 ...]
import sys, json, lowrun as L
from plan4 import *
def chain(q0, q1, a, end, w):
    out = []
    while a < end:
        a1 = min(end, a + w)
        while True:
            c = L.cell(q0, q1, a, a1, tmax=60, good=20, tries=5, log=lambda *x, **k: None)
            if c or a1 - a == 1: break
            w = (a1 - a) // 2; a1 = a + w
        if not c: print('near', q0, q1, 'STUCK at', a, flush=True); return
        out.append(c['leaves']); a = a1; w = w + 2 if c['leaves'] < 16 else w
    return out
v = list(map(int, sys.argv[1:]))
for P0, P1 in zip(v[::2], v[1::2]):
    q0, q1 = 10 * (P0 - 100), 10 * (P1 - 100) + 1; f = far_ends(block(P0, P1)); b = band_ends(P0, P1); m = max(b[0] - 4, f[0]); L.last[:] = []; l = (chain(q0, q1, f[0], m, 8) if m > f[0] else []); l = l is not None and chain(q0, q1, m, b[0], b[0] - m); L.last[:] = []; r = chain(q0, q1, b[1], f[1], 8) if f[1] > b[1] else []
    print('NEAR DONE' if l is not False and l is not None and r is not None else 'NEAR OPEN', P0, P1, 'left', f[0], b[0], l, 'right', b[1], f[1], r, flush=True)
