# Proposition 5.3, second program: (a) p=2, k=7..14 (exact rationals) and mu_15 ; (b) k=6,p=1.6 and k=7,p=2.2 (interval arithmetic).
import sys, itertools
from fractions import Fraction as Fr
from math import comb
sys.path.insert(0, '.')
from lib import *
import brute_kr_helper as bh
# consistency of lib.kr_classes with brute force at finite n
bh.compare()
print('--- (a) p = 2, exact rational arithmetic')
for k in range(7, 15):
    lam, nb = lam_upper(k, Fr(2), exact=True)
    row = []
    for h in (2, 3, 4, 5):
        v, r = kr_value(k, Fr(2), [Fr(1, h)]*h, exact=True)
        row.append((h, r, v))
    hp = 3 if k <= 10 else 4
    vp = [v for h, r, v in row if h == hp][0]
    assert vp > lam, k
    hb, rb, vb = max(row, key=lambda x: x[2])
    print(f'k={k:2d}  lambda<= {float(lam):.6f} ({nb} boxes)  h={hp}: {float(vp):.6f}  margin {float(vp-lam):.6f}   [best h={hb}, r={rb}: {float(vb):.6f}]')
print('--- mu_k')
def mu(k): return Fr(3, 4)*sum((-1)**i*comb(4, i)*Fr(4-i, 4)**k for i in range(0, 5))
assert all(mu(k+1) >= mu(k) for k in range(4, 400))
m15 = mu(15); print('mu_15 =', m15, ' mu_15^2 =', float(m15**2), ' >1/2:', m15**2 > Fr(1, 2))
# edge density of 4 equal parts, best r, equals at least mu_k : check exactly for k=15 via classes on k-sets
W = {}
for j in compositions(15, 4):
    if min(j) > 0:
        pr = Fr(1)
        from math import factorial
        pr = Fr(factorial(15), 4**15)
        for ji in j: pr /= factorial(ji)
        s = sum((i+1)*j[i] for i in range(4)) % 4; W[s] = W.get(s, 0)+pr
tot = sum(W.values()); bestdens = tot-min(W.values())
print('k=15: cover prob', float(tot), ' best-r edge density', float(bestdens), '>= mu_15:', bestdens >= m15, ' density^2 =', float(bestdens**2))
print('--- (b) interval arithmetic')
for k, p in ((6, Fr(16, 10)), (7, Fr(22, 10)), (7, Fr(2))):
    lam, nb = lam_upper(k, p)
    for h in (2, 3, 4, 5):
        v, r = kr_value(k, p, [Fr(1, h)]*h)
        print(f'k={k} p={float(p)}: h={h} r={r} value>= {float(v):.6f}  lambda<= {float(lam):.6f}  margin {float(v-lam):+.6f}')
