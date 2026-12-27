# Bootstrapped forbidden corners.  If the four-atom LP for a subset (X, Z) of some N(S) has value < L(p), then no neighbourhood contains
# weight X in A and Z in B.  Allowed region = union of boxes {x <= X_i, y <= Z_i, x + y <= a}.
import warnings; warnings.filterwarnings('ignore')
import sys, time, itertools
import numpy as np
from math import comb, factorial
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from lp5 import F, L, DENS
def types(k): return [t for t in itertools.product(range(k), repeat=4) if sum(t) == k - 1]
def edges(k): return [e for e in itertools.product(range(k + 1), repeat=4) if sum(e) == k and e[2] + e[3] > 0 and e[1] + e[3] > 0]
def splits(x, u1, u2):
    lo = max(0., x - u2); hi = min(u1, x); return [(lo, x - lo)] if hi - lo < 1e-11 else [(lo, x - lo), (hi, x - hi)]
def cand(u, a, boxes):
    xs = [0, u[0], u[1], u[0] + u[1]]; ys = [0, u[2], u[3], u[2] + u[3]]; pts = set()
    for X, Z in boxes:
        X = min(X, a); Z = min(Z, u[2] + u[3]); q = [(0, 0), (X, 0), (0, Z)] + ([(X, Z)] if X + Z <= a + 1e-12 else [(X, a - X), (a - Z, Z)])
        q += [(x, y) for x in xs + [X] for y in ys + [Z]] + [(x, a - x) for x in xs] + [(a - y, y) for y in ys]
        for x, y in q:
            if -1e-12 <= x <= X + 1e-12 and -1e-12 <= y <= Z + 1e-12 and x + y <= a + 1e-11: pts.add((round(max(x, 0), 12), round(max(y, 0), 12)))
    return np.array([s + t for x, y in pts for s in splits(x, u[0], u[1]) for t in splits(y, u[2], u[3])])
def lp(p, a, X, Z, boxes, k=5, dens=True, equal=True, union=True, weights=(), full=False):
    b = 1 - a; u = np.maximum(np.array([X, a - X, Z, b - Z]), 0); TY = types(k); C = cand(u, a, boxes); T = []; P = []
    for i, t in enumerate(TY):
        if any(t[j] > 0 and u[j] <= 0 for j in range(4)): ok = np.zeros(len(C), bool); ok[0] = True
        else: ok = np.ones(len(C), bool)
        if t[2] + t[3] == 0: ok &= (C[:, 0] < 1e-12) & (C[:, 1] < 1e-12)
        if t[1] + t[3] == 0: ok &= (C[:, 0] < 1e-12) & (C[:, 2] < 1e-12)
        D = np.unique(C[ok], axis=0) if ok.any() else np.zeros((1, 4)); T += [i] * len(D); P.append(D)
    T = np.array(T); P = np.concatenate(P); s = P.sum(1); sp = s ** p; s1 = np.where(s > 0, np.maximum(s, 1e-300) ** (p - 1), 0.); tt = np.array(TY)[T]
    idx = {t: i for i, t in enumerate(TY)}
    PI = np.array([factorial(k - 1) / np.prod([factorial(x) for x in t]) * np.prod([u[i] ** t[i] for i in range(4)]) for t in TY])[T]
    A = [(T == i).astype(float) for i in range(len(TY))]; rhs = [1.] * len(TY)
    for e in edges(k):
        rows = []
        for j in range(4):
            if e[j]: t = list(e); t[j] -= 1; rows.append(np.where(T == idx[tuple(t)], PI * P[:, j] * k / e[j], 0.))
        for r in rows[1:]:
            d = rows[0] - r; m = np.abs(d).max()
            if m > 1e-13: A.append(d / m); rhs.append(0.)
    if equal:
        for i in range(4):
            if u[i] > 1e-9: d = PI * (tt[:, i] * sp + p * s1 * P[:, i] - (k - 1 + p) * u[i] * sp); A.append(d / np.abs(d).max()); rhs.append(0.)
    ub = []; ubr = []
    if dens: ub.append(PI * s); ubr.append(DENS[k])
    for w in weights: w = np.array(w, float); ub.append(PI * np.prod(w ** tt, axis=1) * (P @ w)); ubr.append(DENS[k] * (w @ u) ** k)
    if union:
        jb = tt[:, 2] + tt[:, 3]; Er = [np.zeros(len(s))] + [np.where(jb == j - 1, PI * (P[:, 2] + P[:, 3]), 0.) / (comb(k - 1, j - 1) * a ** (k - j) * b ** j) for j in range(1, k + 1)]
        for i in range(1, k + 1):
            for j in range(k): ub.append(Er[i] + (k - i) * Er[j] + i * Er[j + 1]); ubr.append(float(k))
    r = linprog(-PI * sp, A_eq=csr_matrix(np.array(A)), b_eq=rhs, A_ub=csr_matrix(np.array(ub)) if ub else None, b_ub=ubr or None, method='highs')
    if r.status: return (-1., None) if full else -1.
    return (-r.fun, [(TY[i], tuple(np.round(q, 3)), round(v, 3)) for i, q, v, w in zip(T, P, r.x, PI) if v > 1e-6 and w > 1e-9]) if full else -r.fun
def lamw(a): b = 1 - a; return [(l, l, 1., 1.) for l in (2 * b / a, 1.5 * b / a, 2.5 * b / a, .5)]
def boxes_of(Xs, Zs, a, b):
    """forbidden corners (Xs[i], Zs[i]), Zs increasing, Xs decreasing -> allowed boxes"""
    o = []; zp = 0
    for X, Z in zip(Xs, Zs): o.append((a if not o else xl, Z)); xl = X
    o.append((xl, b)); return o
def boot(p, a, k=5, fr=(.02, .05, .1, .15, .2, .3, .4, .55, .7, .85, 1.), rounds=4, tol=.002, verbose=False, **kw):
    b = 1 - a; l, al = L(p, k); Zs = b * np.array(fr); Xs = np.maximum(a - Zs, 0) + 1e-9; W = lamw(a) if k == 5 else (); v = None
    def allowed(Xs):    # corner with X >= a - Z is vacuous
        return boxes_of(np.minimum.accumulate(Xs), Zs, a, b)
    for r in range(rounds):
        B = allowed(Xs); v = lp(p, a, 0., 0., B, k, weights=W, **kw) - l
        if verbose: print('  round', r, 'global V-L = %+.5f' % v, 'X*/a', np.round(np.minimum.accumulate(Xs) / a, 3), flush=True)
        if v < 0: break
        new = Xs.copy()
        for i, Z in enumerate(Zs):
            hi = min(np.minimum.accumulate(Xs)[i], a - Z)
            if hi <= 1e-6 or lp(p, a, hi, Z, B, k, weights=W, **kw) >= l: continue
            lo = 0.
            while hi - lo > tol * a:
                m = (lo + hi) / 2
                if lp(p, a, m, Z, B, k, weights=W, **kw) >= l: lo = m
                else: hi = m
            new[i] = hi
        if np.abs(np.minimum.accumulate(new) - np.minimum.accumulate(Xs)).max() < tol * a: break
        Xs = new
    return v, np.minimum.accumulate(Xs)
