"""Proposition 5.3(ii): p = k/6 (c = 1/6), modulus 4, three small parts of weight t/k.
Part 1: all k >= K at once, intervals in u = 1/k in [0,1/K].  Part 2: single k, exact integer occupancy DP."""
import sys, time
from ivlib import *
from math import comb
C = Fraction(1, 6)
def h(y):
    """-log(1-y)/y for an interval y in [0,1); increasing, h(0) = 1"""
    def pt(v): return iv.mpf(1) if v.b <= 0 else -iv.log(1-v)/v
    return hull(iv.mpf(pt(iv.mpf(y.a)).a) if y.a > 0 else iv.mpf(1), pt(iv.mpf(y.b)))
def con_low(ua, ub, t):
    """lower bound of max_r L_r for all k with 1/k in [ua,ub]: (3/4)(1-t/k)^p P(all four parts met)"""
    u, T, c = hull(I(ua), I(ub)), I(t), I(C); assert lt(3*T*I(ub), iv.mpf(1))
    P = iv.mpf(1)
    for i in (1, 2, 3): P += (-1)**i*comb(3, i)*iv.exp(-(1-u)*i*T*h(i*T*u))
    P -= iv.mpf([0, pw(3*T*I(ub), 1/I(ub)-1).b])         # large part missed: (3t/k)^(k-1), largest at u = ub
    return iv.mpf(3)/4*iv.exp(-c*T*h(T*u))*P
def lam_up(ub, bound, X=Fraction(5,2)):
    """certify H <= bound, hence (k-1)! lambda <= bound, for all k >= 1/ub"""
    c = I(C); two = iv.exp(-c/I(ub)*iv.log(iv.mpf(2)))   # 2^-p at k = 1/ub
    if not lt(iv.exp(-c*I(X))/2+two, bound): return False
    st = [(Fraction(0), X)]; tiny = pw(I(X)*I(ub), c/I(ub)); assert X*ub < Fraction(1,2)
    while st:
        a, b = st.pop()
        v = iv.exp(-c*I(a))*(1-iv.exp(-2*I(b)*h(2*I(b)*I(ub))))/2+tiny
        if v.b < bound.a: continue
        if b-a < Fraction(1, 2**14): return False
        m = (a+b)/2; st += [(a, m), (m, b)]
    return True
def dp(k, t):
    """max_r of the limit of (k-1)! S_p/n^(k-1+p), p = k/6, as an interval; occupancy counts are exact integers"""
    t = Fraction(t); D = t.denominator*k; s = t.numerator; w = [D-3*s, s, s, s]; assert w[0] > 0
    d = {(0, 0): 1}; P = I(Fraction(k, 6))
    for _ in range(k-1):
        e = {}
        for (r, S), v in d.items():
            for i in range(4):
                key = ((r+i+1) % 4, S | 1 << i); e[key] = e.get(key, 0)+v*w[i]
        d = e
    best = None
    for r in range(4):
        z = {}
        for (q, S), v in d.items():
            g = sum(w[i] for i in range(4) if S | 1 << i == 15 and (q+i+1-r) % 4)
            if g: z[g] = z.get(g, 0)+v
        val = sum((I(Fraction(v, D**(k-1)))*pw(I(Fraction(g, D)), P) for g, v in z.items()), iv.mpf(0))
        if best is None or val.a > best[0].a: best = (val, r)
    return best
def H_below(k, bound):
    """certify max over b in [0,1/2] of H < bound, H >= (k-1)! F on [0,1]"""
    P = I(Fraction(k, 6)); st = [(0.0, 0.5, 0)]; n = 0
    while st:
        l, r, dep = st.pop(); n += 1; L, R = I(l), I(r)
        v = pw(1-L, P)*(1-(1-2*R)**(k-1))/2+pw_up(R, P)*(1+(1-2*L)**(k-1))/2
        if v.b < bound.a: continue
        if dep > 30: return False, n
        m = (l+r)/2; st += [(l, m, dep+1), (m, r, dep+1)]
    return True, n
if __name__ == "__main__":
    t = Fraction(31, 10); print("k >= 10^6: construction >= %.8f" % float(con_low(0, Fraction(1, 10**6), t).a))
    def all_from(K, lo, up):
        """con_low >= lo and lambda bound <= up for every k >= K (con_low by subdivision of [0,1/K])"""
        N = 16; ok = all(le(I(lo), con_low(Fraction(i, N*K), Fraction(i+1, N*K), t)) for i in range(N))
        return ok, lam_up(Fraction(1, K), I(up))
    con, lam = Fraction(386,1000), Fraction(374,1000)
    K1 = min(K for K in range(20, 400) if all_from(K, con, lam)[0]); K2 = min(K for K in range(20, 400) if lam_up(Fraction(1, K), I(lam)))
    print(f"CERTIFIED (unsimplified bounds: inclusion and exclusion for pi_k, the maximum over s for lambda): construction >= 0.386 for all k >= {K1}; (k-1)! lambda <= 0.374 for all k >= {K2} (t=3.1, p=k/6)")
    mid, up = Fraction(380, 1000), Fraction(378, 1000); K3 = min(K for K in range(20, 400) if all(all_from(K, mid, up)))
    print(f"CERTIFIED part 1: construction >= 0.380 > 0.378 >= (k-1)! lambda for all k >= {K3}")
    T = time.time(); low = []
    for k in range(10, K3+1):
        v, r = dp(k, t); ok, n = H_below(k, v)
        if ok: low.append(k)
        if k < 16 or k % 10 == 0: print(f"  k={k} r={r} L>={float(v.a):.8f} above lambda: {ok} ({n} boxes)", flush=True)
    print(f"CERTIFIED part 2, t=3.1: k in {low[0]}..{low[-1]}, contiguous: {low == list(range(low[0], K3+1))}, {time.time()-T:.1f}s")
