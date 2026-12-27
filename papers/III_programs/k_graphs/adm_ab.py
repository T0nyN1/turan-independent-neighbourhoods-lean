"""Certifies admissibility for all real p in [p0,p1].  usage: adm_ab.py k p0 p1 eta dpmax
Theorem 3.3 (ii), alternatives (A) and (B) only.  Slab certificate: on [P,P'] check (B) at the single point (a*,xi*,P), which gives (B) for all
a in [a*,1), p >= P by monotonicity; check (A) on (0,a*] x [P,P'] by adaptive interval boxes."""
import sys, time
from ivlib import *
import float_explore as fe
def check_B(k, P, a, x, eta):
    """(B) with margin eta at exact dyadic a, x and p = P (interval enclosing the exact slab end)"""
    A, X, e = I(a), I(x), I(eta); b = 1-A; d = A-b
    if not (lt(iv.mpf(0.5), A) and le(b+e, X) and le(X, d-e)): return False
    t1 = (1-d**(k-2))/2 / (X**(k-2)*(1-pw((1-X)/A, P)))
    t2 = (k-2)*b/(2*d) / (1-pw((X+b)/A, P))
    t3 = k*(b/A)**(k-1) if k % 2 else iv.mpf(0)
    return all(le(t, 1-e) for t in (t1, t2, t3))
def check_A(k, PP, astar, a0, eta, maxdepth=24, tail=False):
    """U <= (1-eta) F(a0) <= (1-eta) lambda for all a in (0,astar], p in PP; everything divided by a0^p.
    tail=True: PP is the point P; with q = 0 and astar < a0 the conclusion holds for all p >= P (monotonicity, Lemma 3.2)."""
    if tail and not (0.5 < astar < a0): return False, 0
    A0 = I(a0); r0 = (1-A0)/A0; q = iv.mpf(0) if tail else pw(r0, PP); D = iv.mpf(0)
    for j in range(k):
        if j == k-1 and j % 2 == 0: continue
        D += comb(k-1, j)*A0**(k-1-j)*(1-A0)**j*(iv.mpf(1) if j % 2 else q)
    rhs = (1-I(eta))*D
    if not le(pw(I(0.5)/A0, PP), rhs): return False, 0     # a <= 1/2: (k-1)!U = a^p <= 2^-p
    stack = [(0.5, astar, 0)]; n = 1
    while stack:
        l, h, d = stack.pop(); n += 1
        L, H = I(l), I(h)
        num = H**(k-1)*pw((1-L)/A0, PP) + (1-L**(k-1))*pw(hull(L, H)/A0, PP)
        if le(iv.mpf(num.b), rhs): continue
        if d >= maxdepth or not l < (l+h)/2 < h: return False, n
        m = (l+h)/2; stack += [(l, m, d+1), (m, h, d+1)]
    return True, n
def point_B(k, p, eta):
    """float: least a (slightly enlarged) at which (B) with margin eta holds, and its xi"""
    def xi(a):
        b = 1-a; x, _ = fe.best_xi(k, p, a)
        if x is None: return None
        x = min(max(x, b+eta*1.0001), a-b-eta*1.0001)
        ok = x >= b+eta and max(fe.th1(k,p,a,x), fe.th2(k,p,a,x), fe.th3(k,a)) <= 1-eta
        return x if ok else None
    lo, hi = 2/3, 0.999
    if xi(hi) is None: return None
    for _ in range(50):
        m = (lo+hi)/2
        if xi(m) is None: lo = m
        else: hi = m
    a = hi+1e-6; return a, xi(a)
def tail_ok(k, P, eta):
    """admissible with margin eta for ALL real p >= P"""
    pt = point_B(k, float(P), float(eta))
    if pt is None or not check_B(k, I(P), pt[0], pt[1], eta): return False
    a0 = max((i/2000 for i in range(1001, 2000)), key=lambda a: fe.F(k, float(P), a))
    ok, n = check_A(k, I(P), pt[0], a0, eta, tail=True)
    if ok: print(f"CERTIFIED TAIL k={k} all real p >= {P} = {float(P)} with eta={eta}: a*={pt[0]!r} xi*={pt[1]!r} a0={a0!r}, {n} boxes")
    return ok
def run(k, p0, p1, eta, dpmax, verbose=True):
    P = p0; slabs = boxes = 0; dp = dpmax; amin, amax, dmin = 1, 0, dpmax; t = time.time()
    while P < p1:
        pt = point_B(k, float(P), float(eta))
        if pt is None or not check_B(k, I(P), pt[0], pt[1], eta):
            print(f"  FAIL (B) point at p={float(P)}: {pt}"); return P
        while True:
            Q = min(P+dp, p1); PP = hull(I(P), I(Q)); mid = float((P+Q)/2)
            a0 = max((i/2000 for i in range(1001, 2000)), key=lambda a: fe.F(k, mid, a))
            ok, n = check_A(k, PP, pt[0], a0, eta); boxes += n
            if ok: break
            dp /= 2
            if dp < Fraction(1, 4096): print(f"  FAIL (A) at p={float(P)}, a*={pt[0]}"); return P
        slabs += 1; amin, amax, dmin = min(amin, pt[0]), max(amax, pt[0]), min(dmin, Q-P)
        if verbose and slabs % 20 == 1:
            print(f"  slab [{float(P):.5f},{float(Q):.5f}] a*={pt[0]:.6f} xi*={pt[1]:.6f} a0={a0}")
        P = Q; dp = min(2*dp, dpmax)
    print(f"CERTIFIED k={k} all real p in [{p0},{p1}] = [{float(p0)},{float(p1)}] with eta={eta}: "
          f"{slabs} slabs, {boxes} boxes, a* in [{amin:.5f},{amax:.5f}], narrowest slab {float(dmin):.5f}, {time.time()-t:.1f}s")
    return None
if __name__ == "__main__":
    k = int(sys.argv[1]); p0, p1, eta, dpm = map(Fraction, sys.argv[2:6])
    if run(k, p0, p1, eta, dpm) is None and not tail_ok(k, p1, eta): print(f"  tail p >= {p1} not certified")
