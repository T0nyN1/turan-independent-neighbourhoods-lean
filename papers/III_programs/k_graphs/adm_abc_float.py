"""Floats only: where does '(A) or (B) or (C) for all a' hold?  worst(k,p) = max over a < aB(p) of V(a)/lambda,
V = min over xi of F + kappa (U-F)  (kappa = 1, i.e. (A), when no xi exists).  Holds (eta -> 0) iff worst < 1."""
import float_explore as fe
from scipy.optimize import brentq
def V(k, p, a):
    x, t = fe.best_xi(k, p, a); kap = 1.0 if x is None else max(0.0, 1-1/t)
    return (1-kap)*fe.F(k,p,a)+kap*fe.U(k,p,a)
def worst(k, p, n=400):
    L = fe.lam(k,p)[0]; aB = fe.aB(k,p); lo = 0.5
    g = [lo+(aB-lo)*i/n for i in range(n+1)]; i = max(range(n+1), key=lambda i: V(k,p,g[i]))
    l, h = g[max(i-1,0)], g[min(i+1,n)]
    for _ in range(50):
        m1, m2 = l+(h-l)*.382, l+(h-l)*.618
        if V(k,p,m1) < V(k,p,m2): l = m1
        else: h = m2
    return V(k,p,(l+h)/2)/L, (l+h)/2, aB, fe.lam(k,p)[1]
if __name__ == "__main__":
    for k, lo, hi in ((3,None,4.2),(4,3.92,6.25),(5,5.2,9),(6,6.9,12),(7,None,14.5),(8,None,17)):
        ps = [1+.1*i for i in range(int((hi-1)/.1)+1)]; w = [worst(k,p,150)[0] for p in ps]
        first = min(i for i in range(len(ps)) if all(v < 1 for v in w[i:]))
        below = [round(p,2) for p, v in zip(ps[:first], w[:first]) if v < 1]
        root = brentq(lambda p: worst(k,p)[0]-1, ps[first-1], ps[first], xtol=1e-8)
        r3 = brentq(lambda p: worst(k,p)[0]-.999, ps[first-1], ps[first]+.1, xtol=1e-8)
        print(f"k={k} threshold eta->0: {root:.5f}; V/lambda=0.999 at p={r3:.5f}; stated {lo}; isolated OK grid points below: {below}")
        for p in ([lo] if lo else [])+[root+.05, (root+hi)/2, hi]:
            print("    p=%.4f worst=%.6f at a=%.5f aB=%.5f argmaxF=%.5f"%((p,)+worst(k,p)))
