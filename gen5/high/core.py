# Clean LP core (replaces poly/up/cuts/one).  Largest t such that  t <= sum pi phi(s)  and  (4+p) t u_i <= contribution of atom i.  t < L(p) => contradiction.
# Points: exact vertices of the four-atom polytopes over a convex polygon {x + y <= a, kap_i x + y <= h_i}; faces x1 = x3 = 0 (inside N(S)) and x1 = x2 = 0
# (inside A) are enumerated separately, so no zero test on rounded numbers is needed.
import numpy as np, itertools, sys, time, warnings; warnings.filterwarnings('ignore')
from math import comb, factorial
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from lp5 import F, DENS
from scipy.optimize import minimize_scalar
def L(p, k=5):
    g = np.linspace(.5, .999, 1500); i = int(np.argmax(F(p, g, k))); r = minimize_scalar(lambda a: -F(p, a, k), bounds=(g[max(i - 2, 0)], g[min(i + 2, 1499)]), method='bounded', options=dict(xatol=1e-12)); return -r.fun, r.x
def verts(u, lines):
    """vertices of {0 <= c_i <= u_i, q (c1 + c2) + c3 + c4 <= h for (q, h) in lines}: choose the free coordinates (at most 2) and solve"""
    W = [(np.array([q, q, 1., 1.]), h) for q, h in lines]; out = [np.array([u[i] * m[i] for i in range(4)]) for m in itertools.product((0, 1), repeat=4)]
    for f in range(4):
        o = [i for i in range(4) if i != f]
        for m in itertools.product((0, 1), repeat=3):
            c = np.zeros(4)
            for i, z in zip(o, m): c[i] = u[i] * z
            for w, h in W: d = c.copy(); d[f] = (h - w @ c) / w[f]; out.append(d)
    for i in (0, 1):
        for j in (2, 3):
            for m in itertools.product((0, 1), repeat=2):
                c0 = np.zeros(4); c0[1 - i] = u[1 - i] * m[0]; c0[5 - j] = u[5 - j] * m[1]
                for (w1, h1), (w2, h2) in itertools.combinations(W, 2):
                    if abs(w1[0] - w2[0]) < 1e-12: continue
                    r1 = h1 - w1 @ c0; r2 = h2 - w2 @ c0; c = c0.copy(); c[i] = (r1 - r2) / (w1[0] - w2[0]); c[j] = r1 - w1[0] * c[i]; out.append(c)
    c = np.array(out); e = 1e-9; ok = (c >= -e).all(1) & (c <= np.array(u) + e).all(1)
    for w, h in W: ok &= c @ w <= h + e
    c = np.minimum(np.maximum(c[ok], 0), u); _, i = np.unique(np.round(c, 8), axis=0, return_index=True); return c[i]
_T = {}
def types(k): return _T.setdefault(k, [t for t in itertools.product(range(k), repeat=4) if sum(t) == k - 1])
_E = {}
def edges(k): return _E.setdefault(k, [e for e in itertools.product(range(k + 1), repeat=4) if sum(e) == k and e[2] + e[3] > 0 and e[1] + e[3] > 0])
def phi(s, p, a, nodes=()):
    x = np.array([0., 1 - a] + [1 - a + t * (2 * a - 1) for t in nodes] + [a]); return np.interp(s, x, x ** p)
def value(p, a, X, Z, cuts=(), k=5, nodes=(), atoms=(0, 1), dens=False, weights=(), w1=False, power=False, full=False, extra=None, objJ=True):
    b = 1 - a; u = np.maximum(np.array([X, a - X, Z, b - Z]), 0.); lines = [(1., a)] + list(cuts); TY = types(k); FC = {}
    for face in ((1, 1, 1, 1), (0, 0, 1, 1), (0, 1, 0, 1), (0, 0, 0, 1)): FC[face] = verts(u * np.array(face), lines)
    T = []; P = []
    for i, t in enumerate(TY):
        f = np.array([1, 1, 1, 1])
        if t[2] + t[3] == 0: f = f * np.array([0, 0, 1, 1])
        if t[1] + t[3] == 0: f = f * np.array([0, 1, 0, 1])
        D = FC[tuple(int(z) for z in f)]
        if any(t[j] > 0 and u[j] <= 0 for j in range(4)): D = np.zeros((1, 4))
        T += [i] * len(D); P.append(D)
    T = np.array(T); P = np.concatenate(P); s = P.sum(1); tt = np.array(TY)[T]; idx = {t: i for i, t in enumerate(TY)}; n = len(T)
    if power: f = s ** p; g = np.where(s > 0, np.maximum(s, 1e-300) ** (p - 1), 0.)
    else: f = phi(s, p, a, nodes); g = np.full(n, a ** (p - 1))
    PI = np.array([factorial(k - 1) / np.prod([factorial(x) for x in t]) * np.prod([u[i] ** t[i] for i in range(4)]) for t in TY])[T]
    A = [np.r_[(T == i).astype(float), 0.] for i in range(len(TY))]; rhs = [1.] * len(TY)
    for e in edges(k):
        rows = []
        for j in range(4):
            if e[j]: t = list(e); t[j] -= 1; rows.append(np.where(T == idx[tuple(t)], PI * P[:, j] * k / e[j], 0.))
        for r in rows[1:]:
            d = rows[0] - r; m = np.abs(d).max()
            if m > 1e-14: A.append(np.r_[d / m, 0.]); rhs.append(0.)
    ub = []; ubr = []
    if objJ: ub.append(np.r_[-PI * f, 1.]); ubr.append(0.)
    for i in atoms:
        if u[i] > 1e-9: d = PI * (tt[:, i] * f + p * g * P[:, i]) / u[i]; m = d.max(); ub.append(np.r_[-d / m, (k - 1 + p) / m]); ubr.append(0.)
    if dens: ub.append(np.r_[PI * s, 0.]); ubr.append(DENS[k])
    if w1: weights = [(2 * b / a, 2 * b / a, 1., 1.)] + list(weights)
    for w in weights: w = np.array(w, float); ub.append(np.r_[PI * np.prod(w ** tt, axis=1) * (P @ w), 0.]); ubr.append(DENS[k] * (w @ u) ** k)
    r = linprog(np.r_[np.zeros(n), -1.], A_eq=csr_matrix(np.array(A)), b_eq=rhs, A_ub=csr_matrix(np.array(ub)), b_ub=ubr, bounds=[(0, None)] * n + [(None, None)], method='highs')
    for me in ('highs-ipm', 'highs-ds'):       # numerical failure: another algorithm; never treat a failure as a value
        if r.status: r = linprog(np.r_[np.zeros(n), -1.], A_eq=csr_matrix(np.array(A)), b_eq=rhs, A_ub=csr_matrix(np.array(ub)), b_ub=ubr, bounds=[(0, None)] * n + [(None, None)], method=me, options=dict(presolve=False))
    if r.status: raise RuntimeError('LP status %d at %s' % (r.status, (p, a, X, Z, cuts)))
    return (-r.fun, r, T, P, PI) if full else -r.fun
def lamw(a): b = 1 - a; return [(l, l, 1., 1.) for l in (2 * b / a, 1.5 * b / a, 2.5 * b / a, .5)]
