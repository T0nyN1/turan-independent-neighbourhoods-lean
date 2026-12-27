"""Theorem 3.3 (ii): every a in (0,1) satisfies (A) or (B) or (C) with margin eta, all real p in [p0,p1].
usage: adm_abc.py k p0 p1 eta dpmax"""
import sys, time
from ivlib import *
import float_explore as fe
from adm_ab import check_B, point_B
def theta_up(k, P, a, x):
    """upper bound (point interval) of theta_{k,P}(a,x); None unless b < x < a-b and a > 1/2 are certified"""
    A, X = I(a), I(x); b = 1-A; d = A-b
    if not (lt(iv.mpf(0.5), A) and lt(b, X) and lt(X, d)): return None
    t1 = (1-d**(k-2))/2 / (X**(k-2)*(1-pw((1-X)/A, P))); t2 = (k-2)*b/(2*d) / (1-pw((X+b)/A, P))
    t3 = k*(b/A)**(k-1) if k % 2 else iv.mpf(0)
    return iv.mpf(max(t1.b, t2.b, t3.b))
def check_AC(k, P, PP, astar, a0, eta, stat, maxdepth=26):
    """for all a in (0,astar], p in PP (left end P): F + kappa (U-F) <= (1-eta) F(a0), kappa = 1 being (A)"""
    A0 = I(a0); q = pw((1-A0)/A0, PP); D = iv.mpf(0)
    for j in range(k):
        if j == k-1 and j % 2 == 0: continue
        D += comb(k-1, j)*A0**(k-1-j)*(1-A0)**j*(iv.mpf(1) if j % 2 else q)
    rhs = (1-I(eta))*D
    if not le(pw(I(0.5)/A0, PP), rhs): return False             # a <= 1/2: (A), since (k-1)!U = a^p <= 2^-p
    stack = [(0.5, astar, 0)]
    while stack:
        l, h, dep = stack.pop(); L, H = I(l), I(h); bp = pw((1-L)/A0, PP); ap = pw(hull(L, H)/A0, PP)
        full = 1-L**(k-1); odd = (1-(2*L-1)**(k-1))/2           # P(j>=1), P(j odd): both fall in a
        if le(iv.mpf((H**(k-1)*bp+full*ap).b), rhs): stat['A'] += 1; continue
        x, _ = fe.best_xi(k, float(P), l)
        if x is not None and h-l < 0.05:
            th = theta_up(k, I(P), l, x)
            if th is not None:
                kap = iv.mpf(0) if th.b <= 1 else 1-1/th; kap = iv.mpf(kap.b)
                even = sum((comb(k-1, j)*H**(k-1-j)*(1-L)**j for j in range(2, k-1, 2)), iv.mpf(0))
                val = bp*(H**(k-1)+(1-kap)*even)+ap*((1-kap)*odd+kap*full)
                if le(iv.mpf(val.b), rhs): stat['C'] += 1; continue
        if dep >= maxdepth: return False
        m = (l+h)/2; stack += [(l, m, dep+1), (m, h, dep+1)]
    return True
def run(k, p0, p1, eta, dpmax):
    P, dp, slabs, t = p0, dpmax, 0, time.time(); stat = {'A': 0, 'C': 0}; dmin = dpmax
    while P < p1:
        pt = point_B(k, float(P), float(eta))
        if pt is None or not check_B(k, I(P), pt[0], pt[1], eta): print(f"  FAIL (B) point k={k} p={float(P)}"); return False
        while True:
            Q = min(P+dp, p1); mid = float((P+Q)/2)
            a0 = max((i/2000 for i in range(1001, 2000)), key=lambda a: fe.F(k, mid, a))
            if check_AC(k, P, hull(I(P), I(Q)), pt[0], a0, eta, stat): break
            dp /= 2
            if dp < Fraction(1, 2**14): print(f"  FAIL (A)/(C) k={k} at p={float(P):.6f}, eta={eta}"); return False
        slabs += 1; dmin = min(dmin, Q-P); P = Q; dp = min(2*dp, dpmax)
    print(f"CERTIFIED k={k} all real p in [{float(p0)},{float(p1)}] with eta={eta}: {slabs} slabs, boxes closed by (A) {stat['A']}, "
          f"by (C) {stat['C']}, narrowest slab {float(dmin):.6f}, {time.time()-t:.1f}s", flush=True); return True
if __name__ == "__main__": run(int(sys.argv[1]), *map(Fraction, sys.argv[2:6]))
