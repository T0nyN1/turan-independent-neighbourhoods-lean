# Scheme with pieces (PowersFive/Dual/Defs.lean, `ValidOfDom`): on [lo_j, hi_j] = [0,b], [b,1/2], [1/2,a]:  s^p/g <= line_j(s), s^(p-1)/g <= rh_j = r1, r2, 1.
# om = (2b, 2b, a, a)/ac (one gauge for the whole cell).  Points Q = (p, a, X, Z); D = (wJ, mu, nu, Lam).
from mtree import *
PR2 = None      # type E: the exponent of the common bound for 2^-p (the smaller end), as in Box.lean
def lines(p, a):
    b = 1 - a; r1 = (b / a) ** (p - 1); r2 = (.5 / a) ** ((p if PR2 is None else PR2) - 1); v0 = r1 * b; v1 = r2 / 2; m1 = (v1 - v0) / (.5 - b); m2 = (a - v1) / (a - .5); o = np.ones_like(a)
    return np.stack([r1, m1, m2], 1), np.stack([0 * a, v0 - m1 * b, a - m2 * a], 1), np.stack([r1, r2, o], 1), np.stack([0 * a, b, .5 * o], 1), np.stack([b, .5 * o, a], 1)     # slope, intercept, rh, lo, hi
def pverts(u, lo, hi, kap, h):
    """u (N,4), lo, hi, h (N,): candidates (N,144,4) and feasibility for {0<=c<=u, lo<=s<=hi, kap(c0+c1)+c2+c3<=h}"""
    N = len(u); out = [u * m for m in VJ]; w = np.array([kap, kap, 1., 1.]); one = np.ones(4)
    for f in range(4):
        o = [i for i in range(4) if i != f]
        for m in itertools.product((0, 1), repeat=3):
            c = np.zeros((N, 4))
            for i, z in zip(o, m): c[:, i] = u[:, i] * z
            for v, r in ((one, lo), (one, hi), (w, h)): d = c.copy(); d[:, f] = (r - c @ v) / v[f]; out.append(d)
    if kap < 1:
        for i in (0, 1):
            for j in (2, 3):
                for m in itertools.product((0, 1), repeat=2):
                    for sv in (lo, hi):
                        c = np.zeros((N, 4)); c[:, 1 - i] = u[:, 1 - i] * m[0]; c[:, 5 - j] = u[:, 5 - j] * m[1]; q1 = sv - c.sum(1); q2 = h - c @ w; c[:, i] = (q1 - q2) / (1 - kap); c[:, j] = q1 - c[:, i]; out.append(c)
    C = np.stack(out, 1); s = C.sum(2); e = 1e-9; ok = (C >= -e).all(2) & (C <= u[:, None] + e).all(2) & (s <= hi[:, None] + e) & (s >= lo[:, None] - e) & (C @ w <= h[:, None] + e); return np.clip(C, 0, None), ok
def geom(Q, kap, ac):
    p, a, X, Z = Q.T; b = 1 - a; u = np.maximum(np.stack([X, a - X, Z, b - Z], 1), 0); om = np.stack([2 * b, 2 * b, a, a], 1) / ac; return p, a, b, u, om, kap * X + Z, MU * np.prod(u[:, None] ** TA[None], axis=2), np.prod(om[:, None] ** TA[None], axis=2)
def Mtau(Q, kap, ac, D, gam=0.):
    wJ, mu, nu, Lam = D; p, a, b, u, om, h, pi, wt = geom(Q, kap, ac); ln = lines(p, a); N = len(Q); M = np.full((N, 35), -1e9); co = wJ + TA[:, :2] @ mu
    for f in range(4):
        q = np.where(FI == f)[0]
        for j in range(3):
            m, k, rh, lo, hi = (x[:, j] for x in ln); C, ok = pverts(u * FAC[f], lo, hi, kap, h); s = C.sum(2); base = (p * rh)[:, None] * (C[:, :, :2] @ mu); W = np.einsum('nj,nmj->nm', om, C); L0 = m[:, None] * s + k[:, None]
            for t in q:
                G = co[t] * L0 + base + C @ Lam[t] - nu * wt[:, t][:, None] * W
                if gam and IAA[t]: G = G + gam * (b[:, None] - C[:, :, 2] - C[:, :, 3])
                M[:, t] = np.maximum(M[:, t], np.where(ok, G, -1e9).max(1))
    return M, pi, u
IAA = (TA[:, 2] + TA[:, 3]) == 0
def slackP(Q, kap, ac, D, typ, gam=0.):
    M, pi, u = Mtau(Q, kap, ac, D, gam); wJ, mu, nu, _ = D; p, a = Q[:, 0], Q[:, 1]; return target(Q, typ) * (wJ + (4 + p) * (u[:, :2] @ mu)) - np.where(pi > 0, pi * M, 0).sum(1) - nu * 40 / 81 * (3 * a * (1 - a) / ac) ** 5
def mdualP(Q, typ, kap, ac, cen, gam=0., SA=None, eps=2e-3, one=False):
    """best constants for the points Q: maximise c with slack >= c (S) or >= c Z (E).  one: additional row (1,1,1,1) with multiplier o; the returned Lam is Lam - o, and o is the third value"""
    K = len(Q); p, a, b, u, om, h, pi, wt = geom(Q, kap, ac); ln = lines(p, a); T = target(Q, typ); n = 4 + NE + 35 * K + 1 + one; I = []; J = []; Vv = []; rhs = []; nr = 0
    for f in range(4):
        for j in range(3):
            m, k, rh, lo, hi = (x[:, j] for x in ln); CC, ok = pverts(u * FAC[f], lo, hi, kap, h)
            for x in range(K):
                c = CC[x][ok[x]]
                if not len(c): continue
                _, ix = np.unique(np.round(c, 9), axis=0, return_index=True); c = c[ix]; ph = m[x] * c.sum(1) + k[x]; nn = len(c)
                for q in np.where(FI == f)[0]:
                    if pi[x, q] < 1e-15: continue
                    A = np.zeros((nn, 4 + NE)); A[:, 0] = ph; A[:, 1] = TA[q, 0] * ph + p[x] * rh[x] * c[:, 0]; A[:, 2] = TA[q, 1] * ph + p[x] * rh[x] * c[:, 1]; A[:, 3] = -wt[x, q] * (c @ om[x]); A[:, 4:] = c @ LM[q]
                    i, jj = np.nonzero(A); I.append(i + nr); J.append(jj); Vv.append(A[i, jj]); I.append(np.arange(nn) + nr); J.append(np.full(nn, 4 + NE + 35 * x + q)); Vv.append(-np.ones(nn)); rhs.append(-gam * (b[x] - c[:, 2] - c[:, 3]) if IAA[q] else np.zeros(nn))
                    if one: I.append(np.arange(nn) + nr); J.append(np.full(nn, n - 2)); Vv.append(-c.sum(1))
                    nr += nn
    if SA is not None:           # S = A: every vertex except the one of the odd 5-graph has to be strictly below, G(c) + eps |c - c*| <= G(c*)
        ps, as_, bs, us, oms, hs, _, wts = geom(SA, kap, ac); ls = lines(ps, as_)
        for f in range(4):
            for q in np.where(FI == f)[0]:
                if TA[q, 1] or TA[q, 2]: continue
                for x in range(len(SA)):
                    cs = np.array([as_[x], 0, 0, 0]) if TA[q, 3] % 2 else np.array([0, 0, 0, bs[x] if TA[q, 0] else 0.]); jj = 2 if TA[q, 3] % 2 else 0; row = lambda c, j: np.concatenate([[ls[0][x, j] * c.sum() + ls[1][x, j], 0, 0, -wts[x, q] * (c @ oms[x])], c @ LM[q]])
                    for j in range(3):
                        C, ok = pverts(us[x:x + 1] * FAC[f], ls[3][x:x + 1, j], ls[4][x:x + 1, j], kap, hs[x:x + 1]); c = np.unique(np.round(C[0][ok[0]], 9), axis=0)
                        for c_ in c:
                            d = np.abs(c_ - cs).sum()
                            if d < 1e-7: continue
                            r_ = row(c_, j) - row(cs, jj); i = np.nonzero(r_)[0]; I.append(np.full(len(i), nr)); J.append(i); Vv.append(r_[i]); rhs.append(np.array([-eps * d - (gam * (bs[x] - c_[3]) if IAA[q] else 0.)])); nr += 1
    for x in range(K):
        co = {0: -T[x], 1: -T[x] * (4 + p[x]) * u[x, 0], 2: -T[x] * (4 + p[x]) * u[x, 1], 3: 40 / 81 * (3 * a[x] * b[x] / ac) ** 5, n - 1: 1. if typ == 'S' else Q[x, 3]}
        if one: co[n - 2] = 40 / 81
        for q in range(35):
            if pi[x, q] >= 1e-15: co[4 + NE + 35 * x + q] = pi[x, q]
        I.append(np.full(len(co), nr)); J.append(np.array(list(co))); Vv.append(np.array(list(co.values()))); rhs.append(np.zeros(1)); nr += 1
    A = coo_matrix((np.concatenate(Vv), (np.concatenate(I), np.concatenate(J))), shape=(nr, n)).tocsr(); pc, a_, Xc = cen; Ae = np.zeros((1, n)); Ae[0, 0] = 1; Ae[0, 1] = (4 + pc) * Xc; Ae[0, 2] = (4 + pc) * (a_ - Xc); obj = np.zeros(n); obj[-1] = -1; bd = [(0, None)] + [(0, 0 if typ == 'E' else None)] * 2 + [(0, None)] + [(-20, 20)] * NE + [(None, None)] * (35 * K) + [(0, None)] * one + [(None, 5.)]
    r = linprog(obj, A_ub=A, b_ub=np.concatenate(rhs), A_eq=csr_matrix(Ae), b_eq=[1.], bounds=bd, method='highs', options=dict(time_limit=40.))     # the solver can loop; no solution then
    if r.status: return (None, -9., 0.) if one else (None, -9.)
    x = r.x; Lam = np.einsum('ijk,k->ij', LM, x[4:4 + NE]); return ((x[0], x[1:3], x[3], Lam - x[-2]), x[-1], x[-2]) if one else ((x[0], x[1:3], x[3], Lam), x[-1])
