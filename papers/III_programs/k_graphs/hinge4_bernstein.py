"""Second, independent exact proof of Lemma 6.4 (rational arithmetic only): Bernstein expansion on boxes with
de Casteljau subdivision.  Written from the statement of the lemma, without access to hinge4.py.

Names: sigma, Bud are tau, M of the paper; x = zeta.

  python3 hinge4_bernstein.py     the lemma, and a negative control just outside its range (a few seconds)
"""
import sys
from fractions import Fraction as F
from math import comb
import sympy as sp

b, x, rho, s = sp.symbols('b x rho s')
a = 1 - b
beta = b * x
alpha = a - (2 - rho) * beta
sigma = alpha + beta - b
Bud = a*b*(a-b) - alpha*beta*(a - b - (1-rho)*beta)
P1 = alpha**2*(alpha + 2*beta - 2*b) + beta**2*sigma/3 - rho*Bud
P2 = alpha**2*sigma + beta**2*sigma/3 - (1+rho)*Bud

def tensor(expr, b0, b1):
    """Bernstein coefficient tensor of expr on [b0,b1]x[0,1]x[0,1] (vars b,x,rho)."""
    e = sp.expand(expr.subs(b, b0 + (b1-b0)*s))
    p = sp.Poly(e, s, x, rho)
    deg = [p.degree(v) for v in (s, x, rho)]
    c = {}
    for (i,j,k), co in p.terms():
        c[(i,j,k)] = F(int(co.p), int(co.q))
    # power -> Bernstein, axis by axis
    T = [[[c.get((i,j,k), F(0)) for k in range(deg[2]+1)] for j in range(deg[1]+1)] for i in range(deg[0]+1)]
    def conv(vec):
        n = len(vec)-1
        return [sum(F(comb(i,k), comb(n,k))*vec[k] for k in range(i+1)) for i in range(n+1)]
    T = apply_axis(T, 0, conv); T = apply_axis(T, 1, conv); T = apply_axis(T, 2, conv)
    return T

def apply_axis(T, ax, f):
    n0, n1, n2 = len(T), len(T[0]), len(T[0][0])
    R = [[[None]*n2 for _ in range(n1)] for _ in range(n0)]
    if ax == 0:
        for j in range(n1):
            for k in range(n2):
                v = f([T[i][j][k] for i in range(n0)])
                for i in range(n0): R[i][j][k] = v[i]
    elif ax == 1:
        for i in range(n0):
            for k in range(n2):
                v = f([T[i][j][k] for j in range(n1)])
                for j in range(n1): R[i][j][k] = v[j]
    else:
        for i in range(n0):
            for j in range(n1):
                v = f([T[i][j][k] for k in range(n2)])
                for k in range(n2): R[i][j][k] = v[k]
    return R

def split(vec):
    n = len(vec); L = []; Rr = []
    w = list(vec)
    for r in range(n):
        L.append(w[0]); Rr.append(w[-1])
        w = [(w[i]+w[i+1])/2 for i in range(len(w)-1)]
    return L, Rr[::-1]

def split_axis(T, ax):
    return apply_axis(T, ax, lambda v: split(v)[0]), apply_axis(T, ax, lambda v: split(v)[1])

def tmin(T): return min(min(min(r) for r in pl) for pl in T)
def corners(T):
    out = {}
    for i in (0,-1):
        for j in (0,-1):
            for k in (0,-1):
                out[(i,j,k)] = T[i][j][k]
    return out

def certify(polys, b0, b1, maxdepth=60, name=''):
    """Show max(polys) >= 0 on the box, or find a corner where all polys < 0."""
    stack = [([tensor(p, F(b0), F(b1)) for p in polys], 0, (F(b0),F(b1),F(0),F(1),F(0),F(1)))]
    nb = 0; worst = None
    while stack:
        Ts, d, box = stack.pop()
        if any(tmin(T) >= 0 for T in Ts):
            nb += 1; continue
        cs = [corners(T) for T in Ts]
        for key in cs[0]:
            if all(c[key] < 0 for c in cs):
                lo = (box[0],box[2],box[4]); hi = (box[1],box[3],box[5])
                pt = tuple(lo[t] if key[t]==0 else hi[t] for t in range(3))
                return False, nb, pt, [float(c[key]) for c in cs]
        if d >= maxdepth:
            return None, nb, box, None
        # split widest side in normalised coordinates
        wid = [(box[1]-box[0])/(F(b1)-F(b0)), box[3]-box[2], box[5]-box[4]]
        ax = max(range(3), key=lambda t: wid[t])
        parts = [split_axis(T, ax) for T in Ts]
        m = (box[2*ax]+box[2*ax+1])/2
        bl = list(box); bl[2*ax+1] = m; br = list(box); br[2*ax] = m
        stack.append(([p[0] for p in parts], d+1, tuple(bl)))
        stack.append(([p[1] for p in parts], d+1, tuple(br)))
    return True, nb, None, None

def report(tag, res):
    ok, nb, pt, vals = res
    if ok is True: print(f'{tag}: PROVED (>=0 on the whole box), {nb} boxes')
    elif ok is False: print(f'{tag}: FALSE: at (b,x,rho)={tuple(str(q) for q in pt)} values {vals}; {nb} boxes accepted before')
    else: print(f'{tag}: UNDECIDED at depth cap, box {pt}')
    sys.stdout.flush()

if __name__ == '__main__':
    main = certify([P1,P2], 0, F(278,1000)); control = certify([P1,P2], F(278,1000), F(279,1000))
    report('b in [0,0.278]', main)
    report('  control (must be FALSE): b in [0.278,0.279]', control)
    print('PASS' if main[0] is True and control[0] is False else 'FAIL')
