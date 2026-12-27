"""Proposition 5.3: the construction with l equal parts beats odd k-graphs.  L(k,l,p) > (k-1)! lambda_{k,p}.  Exact type counts, interval branch and bound for lambda."""
import sys
from itertools import product
from math import factorial
from ivlib import *
import float_explore as fe
F = Fraction
CASES = [(6,3,F(x,10)) for x in (12,13,14,15,16)] + [(7,3,F(x,10)) for x in (10,15,20,22)] \
      + [(k,3,F(2)) for k in (8,9,10)] + [(k,4,F(2)) for k in (11,12,13,14)]
def comps(n, l):
    if l == 1: yield (n,); return
    for i in range(n+1):
        for c in comps(n-i, l-1): yield (i,)+c
def coeffs(k, l, r):
    """L_r = A (1-1/l)^p + B l^-p ; A, B exact probabilities of occupancy types of a random (k-1)-tuple"""
    A = B = F(0)
    for t in comps(k-1, l):
        w = factorial(k-1)
        for x in t: w //= factorial(x)
        s = sum((i+1)*x for i, x in enumerate(t)); miss = [i+1 for i, x in enumerate(t) if x == 0]
        good = [i for i in range(1, l+1) if (not miss or miss == [i]) and (s+i-r) % l]
        if not good: continue
        if miss: assert len(good) == 1; B += F(w, l**(k-1))
        else:    assert len(good) == l-1; A += F(w, l**(k-1))
    return A, B
def lam_below(k, p, bound, maxdepth=40):
    """certify (k-1)! F_{k,p}(a) < bound (interval) for all a in [0,1]"""
    P = I(p); stack = [(0.0, 1.0, 0)]; n = 0
    while stack:
        l, h, d = stack.pop(); n += 1
        a = iv.mpf([l, h]); b = 1-a
        ga, gb = pw_up(iv.mpf(h), P), pw_up(iv.mpf(b.b), P)     # upper bounds of a^p, b^p
        s = iv.mpf(0)
        for j in range(k):
            if j == k-1 and j % 2 == 0: continue
            m = k-1-j                       # a^m b^j <= h^m (1-l)^j on the box
            top = iv.mpf(h)**m*(1-iv.mpf(l))**j
            s += comb(k-1, j)*iv.mpf(top.b)*iv.mpf((ga if j % 2 else gb).b)
        if s.b < bound.a: continue
        if d >= maxdepth: return False, n, (l, h)
        q = (l+h)/2; stack += [(l, q, d+1), (q, h, d+1)]
    return True, n, None
if __name__ == "__main__":
    allok = True
    for k, l, p in CASES:
        P = I(p); best = None
        for r in range(l):
            A, B = coeffs(k, l, r)
            v = I(A)*pw(I(F(l-1, l)), P) + I(B)*pw(I(F(1, l)), P)
            if best is None or v.a > best[0].a: best = (v, r, A, B)
        v, r, A, B = best
        ok, n, where = lam_below(k, p, v); allok &= ok
        delta = F(0)                        # certified relative margin: L > (1+delta) (k-1)! lambda
        i = int(1000*(float(v.a)/max(fe.F(k, float(p), x/5000) for x in range(5001))-1))   # float guess, then certified
        if i > 0 and lam_below(k, p, v/(1+I(F(i, 1000))))[0]: delta = F(i, 1000)
        print(f"{'CERTIFIED' if ok else 'NOT DECIDED'} k={k} l={l} p={p} r={r} A={A} B={B} L>={float(v.a):.10f} boxes={n} margin: L > {1+float(delta):.3f} (k-1)!lambda {where or ''}", flush=True)
    print("ALL CERTIFIED" if allok else "SOME NOT CERTIFIED")
