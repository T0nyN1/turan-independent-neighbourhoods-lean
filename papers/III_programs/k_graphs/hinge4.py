"""Exact verification of Lemma 6.4 (rational arithmetic only).

  python3 hinge4.py             max(P1,P2) >= 0 for 0 <= b <= 278/1000, 0 <= beta <= b and 0 <= rho <= 1; a few seconds.
  python3 hinge4.py controls    a point just outside this range (a = 0.7210, Remark 6.6), where both polynomials are negative;
                                the test must FAIL there.

Method: with beta = b x the polynomials P(b, x, rho) are expanded exactly by sympy.  On a box with centre m and
half-widths r_i we use  P >= P(m) - sum_i r_i * max|dP/dx_i|,  and max|dP/dx_i| over the box is bounded by evaluating
every monomial of the derivative at the lower/upper corner (all variables are >= 0).  A box is accepted if this bound is >= 0
for one of the polynomials; otherwise it is bisected.
Names: al, sig, bud are alpha, tau, M of the paper; x = zeta.  All numbers are fractions.Fraction; no floating point is used."""
import sys
from fractions import Fraction as Fr
import sympy as sp

b, x, r = sp.symbols('b x rho')
a = 1-b; be = b*x
al = a-(2-r)*be                      # alpha at d = (1-rho) beta
sig = al+be-b                        # sigma = alpha + beta - b
bud = a*b*(a-b)-al*be*(a-b-(1-r)*be) # Bud_1
T3 = be**2*sig/3
P1 = sp.expand(al**2*(al+2*be-2*b)+T3-r*bud)
P2 = sp.expand(al**2*sig+T3-(1+r)*bud)
V = (b, x, r)

def terms(P):
    return [(tuple(int(e) for e in mon), Fr(int(c.p), int(c.q))) for mon, c in sp.Poly(P, *V).terms()]
def ev(T, pt):
    s = Fr(0)
    for mon, c in T:
        t = c
        for e, v in zip(mon, pt): t *= v**e
        s += t
    return s
def absbound(T, lo, hi):
    """upper bound for |P| on the box [lo,hi], all coordinates >= 0"""
    up = Fr(0); dn = Fr(0)
    for mon, c in T:
        tl = c; th = c
        for e, l, h in zip(mon, lo, hi): tl *= l**e; th *= h**e
        if c > 0: up += th; dn += tl
        else: up += tl; dn += th
    return max(abs(up), abs(dn))
def prove_max_nonneg(Ps, lo, hi, maxboxes=2000000):
    """proves max_k P_k >= 0 on the box: every final box has one k with a certified bound P_k >= 0"""
    TT = [terms(P) for P in Ps]; GG = [[terms(sp.diff(P, v)) for v in V] for P in Ps]
    stack = [(tuple(lo), tuple(hi))]; done = 0
    while stack:
        l, h = stack.pop(); done += 1
        if done > maxboxes: return False, done
        m = tuple((u+v)/2 for u, v in zip(l, h)); rad = tuple((v-u)/2 for u, v in zip(l, h))
        best = None
        for T, G in zip(TT, GG):
            val = ev(T, m)
            if val < 0: continue
            slopes = [absbound(g, l, h) for g in G]
            if val-sum(s*q for s, q in zip(slopes, rad)) >= 0: best = "ok"; break
            if best is None: best = slopes
        if best == "ok": continue
        if best is None: print("  all polynomials negative at", [float(t) for t in m]); return False, done
        i = max(range(3), key=lambda i: best[i]*rad[i])
        stack.append((l, tuple(m[j] if j == i else h[j] for j in range(3))))
        stack.append((tuple(m[j] if j == i else l[j] for j in range(3)), h))
    return True, done

def run(name, Ps, b0, b1):
    ok, nb = prove_max_nonneg(Ps, (b0, Fr(0), Fr(0)), (b1, Fr(1), Fr(1)))
    print(name, "for", b0, "<= b <=", b1, ":", "PASS" if ok else "FAIL", "boxes examined", nb, "boxes in the final subdivision", (nb+1)//2)
    return ok

B1 = Fr(278, 1000)
if len(sys.argv) > 1:
    # Remark 6.6 (a = 0.7210): the statement is false there; exact values at one point, and the test on a small box around it
    for name, Ps, b0, r0 in (("max(P1,P2)", [P1, P2], Fr(279, 1000), Fr(31, 100)),):
        pt = (b0, Fr(1), r0); vals = [ev(terms(P), pt) for P in Ps]
        print(name, "control at b =", b0, "beta = b, rho =", r0, ": values", [float(t) for t in vals], "both negative:", max(vals) < 0)
        e = Fr(1, 10**4)
        ok, nb = prove_max_nonneg(Ps, (b0-e, 1-e, pt[2]-e), (b0+e, Fr(1), pt[2]+e))
        print(name, "control on a small box around it:", "PASS" if ok else "FAIL (as it must)")
else:
    print("PASS" if run("max(P1,P2) >= 0", [P1, P2], Fr(0), B1) else "FAIL")
