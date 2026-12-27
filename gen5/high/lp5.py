# LP for k = 5 with the two parts A, B only.  Variables: a measure for each type j = |T \ A| on the points (x, y) = (|N(T) & A|, |N(T) & B|) / n.
# For fixed s = x + y every constraint is linear in y, so only the boundary of the box matters: y = 0, x = 0, y = b (and the corners).
import numpy as np
from math import comb
from scipy.optimize import linprog
K = 5
def F(p, a, k=K):
    b = 1 - a; r = 0.
    for j in range(k):
        if j % 2 or j < k - 1: r = r + comb(k - 1, j) * a ** (k - 1 - j) * b ** j * (a if j % 2 else b) ** p
    return r
def L(p, k=K):
    g = np.linspace(.5, 1, 20001); v = F(p, g, k); i = v.argmax(); return v[i], g[i]
DENS = {4: 1 / 2, 5: 40 / 81}          # bound for J_1
def columns(p, a, N, k=K):
    b = 1 - a; out = []
    t = np.linspace(0, 1, N + 1)
    for j in range(k):
        pts = [(0., b * u) for u in t]
        if j: pts += [(a * u, 0.) for u in t[1:]] + [((a - b) * u, b) for u in t[1:]]
        for x, y in pts: out.append((j, x, y))
    return out
def lp(p, a, N=60, k=K, equal=True, dens=True, full=False, extra=None):
    b = 1 - a; C = columns(p, a, N, k)
    j = np.array([c[0] for c in C]); x = np.array([c[1] for c in C]); y = np.array([c[2] for c in C]); s = x + y
    sp = s ** p; s1 = np.where(s > 0, np.maximum(s, 1e-300) ** (p - 1), 0.)
    A = [(j == i).astype(float) for i in range(k)]; rhs = [comb(k - 1, i) * a ** (k - 1 - i) * b ** i for i in range(k)]
    for i in range(1, k):                      # i E_i x = (k - i) E_{i-1} y
        A.append(np.where(j == i, i * x, 0.) - np.where(j == i - 1, (k - i) * y, 0.)); rhs.append(0.)
    if equal: A.append(j * sp + p * s1 * y - (k - 1 + p) * b * sp); rhs.append(0.)
    ub = [s] if dens else []; ubr = [DENS[k]] if dens else []
    if extra:
        for f, r in extra(j, x, y, s, a, b): ub.append(f); ubr.append(r)
    r = linprog(-sp, A_eq=np.array(A), b_eq=rhs, A_ub=np.array(ub) if ub else None, b_ub=ubr or None, method='highs')
    if r.status: return (float('nan'), None) if full else float('nan')
    return (-r.fun, (r, j, x, y)) if full else -r.fun
