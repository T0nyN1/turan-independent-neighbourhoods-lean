# tight zone: dual at S = A, then its slack against F_p(a) for all (X, Z) of the cap, divided by Z + (a - X)
from core import *
from eleaf import TA, MU, FAC, FI, IDX
def dualw(p, a, X, Z, kap, nodes=(.5,), w1=True, h=None):
    h = kap * X + Z if h is None else h; v, r, T, P, PI = value(p, a, X, Z, [(kap, h)], nodes=nodes, w1=w1, full=True); b = 1 - a; u = np.array([X, a - X, Z, b - Z]); s = P.sum(1); tt = TA[T]; f = phi(s, p, a, nodes); g = a ** (p - 1); y = r.eqlin.marginals; z = -r.ineqlin.marginals; mu = np.zeros(2); k = 1
    for i in (0, 1):
        if u[i] > 1e-9: d = PI * (tt[:, i] * f + p * g * P[:, i]) / u[i]; mu[i] = z[k] / d.max() / u[i]; k += 1
    nu = z[k] if w1 else 0.; Lam = np.zeros((35, 4)); q0 = 35
    for e in edges(5):
        rows = []; js = [j for j in range(4) if e[j]]
        for j in js: t = list(e); t[j] -= 1; i = IDX[tuple(t)]; rows.append((i, j, np.where(T == i, PI * P[:, j] * 5 / e[j], 0.)))
        for i, j, q in rows[1:]:
            m = np.abs(rows[0][2] - q).max()
            if m > 1e-14: l = -y[q0] / m; q0 += 1; Lam[rows[0][0], rows[0][1]] -= l * 5 / e[rows[0][1]]; Lam[i, j] += l * 5 / e[j]
    assert q0 == len(y); return mu, Lam, v, max(z[0], 0.), nu
def bound(p, a, X, Z, kap, D, nodes=(.5,), full=False):
    """sum pi max[(wJ + mu.t) phi + p g mu.c + Lam.c - nu w^t (w.c)] + nu (40/81)(w.u)^5 ;  contradiction if < l (wJ + (4+p) mu.u)"""
    mu, Lam, _, wJ, nu = D; b = 1 - a; u = np.maximum(np.array([X, a - X, Z, b - Z]), 0.); lines = [(1., a), (kap, kap * X + Z)]; g = a ** (p - 1); pi = MU * np.prod(u ** TA, axis=1); w = np.array([2 * b / a, 2 * b / a, 1., 1.]); wt = np.prod(w ** TA, axis=1); tot = nu * 40 / 81 * (w @ u) ** 5; M = np.zeros(35)
    for i in range(4):
        q = FI == i; C = verts(u * FAC[i], lines); s = C.sum(1); f = phi(s, p, a, nodes)
        G = (wJ + TA[q][:, :2] @ mu)[:, None] * f[None] + p * g * (C[:, :2] @ mu)[None] + (Lam[q] - nu * wt[q][:, None] * w) @ C.T; M[q] = G.max(1)
    return (tot + pi @ M, M, pi) if full else tot + pi @ M
