# Trees with multipliers from a multi-point LP.  type 'S': target L(p), slack >= c;  type 'E': target F_p(a), slack >= c Z, equality at S = A allowed;
# gain: for quadruples inside A,  G(c) + gam (b - y) <= M.
from tree import *
from scipy.sparse import coo_matrix
EV = []                                   # free parameters of Lam: for every edge type e and every j other than the first index
for e in edges(5):
    js = [j for j in range(4) if e[j]]
    for j in js[1:]:
        t0 = list(e); t0[js[0]] -= 1; t1 = list(e); t1[j] -= 1; EV.append((IDX[tuple(t0)], js[0], 5. / e[js[0]], IDX[tuple(t1)], j, -5. / e[j]))
NE = len(EV); LM = np.zeros((35, 4, NE))
for k, (i0, j0, c0, i1, j1, c1) in enumerate(EV): LM[i0, j0, k] += c0; LM[i1, j1, k] += c1
def FT(p, a): b = 1 - a; return (4 * a ** 3 * b + 4 * a * b ** 3) * a + (a ** 4 + 6 * a * a * b * b) * (b / a) ** (p - 1) * b
def target(P, typ): p, a = P[:, 0], P[:, 1]; return FT(p, a) if typ == 'E' else Lv(p) / a ** (p - 1)
def mdual(P, typ, kap, cen, gam=0.):
    """P: (K,4) sample points (rows with Z = 0, X = a are the S = A points, zeta = 0)"""
    K = len(P); p, a, X, Z = P.T; b = 1 - a; u = np.maximum(np.stack([X, a - X, Z, b - Z], 1), 0); h = np.maximum(kap * X + Z, np.where(Z == 0, np.maximum(kap * a, b), 0)); r1 = (b / a) ** (p - 1); r2 = (.5 / a) ** (p - 1); T = target(P, typ); w = np.stack([2 * b / a, 2 * b / a, np.ones(K), np.ones(K)], 1)
    n = 4 + NE + 35 * K + 1; I = []; J = []; Vv = []; rhs = []; nr = 0             # variables wJ, mu0, mu1, nu, y_e, M_(k,tau), c
    pi = MU * np.prod(u[:, None] ** TA[None], axis=2); wt = np.prod(w[:, None] ** TA[None], axis=2)
    for f in range(4):
        C, ok = bverts(u * FAC[f], a, kap, h)
        for k in range(K):
            c = C[k][ok[k]]; _, ix = np.unique(np.round(c, 9), axis=0, return_index=True); c = c[ix]; s = c.sum(1); m = len(c); ph = bphi(s, p[k], a[k], r1[k], r2[k])
            for q in np.where(FI == f)[0]:
                if pi[k, q] < 1e-15: continue
                M = np.zeros((m, 4 + NE)); M[:, 0] = ph; M[:, 1] = TA[q, 0] * ph + p[k] * c[:, 0]; M[:, 2] = TA[q, 1] * ph + p[k] * c[:, 1]; M[:, 3] = -wt[k, q] * (c @ w[k]); M[:, 4:] = c @ LM[q]
                i, j = np.nonzero(M); I.append(i + nr); J.append(j); Vv.append(M[i, j]); I.append(np.arange(m) + nr); J.append(np.full(m, 4 + NE + 35 * k + q)); Vv.append(-np.ones(m)); rhs.append(-gam * (b[k] - c[:, 2] - c[:, 3]) if TA[q, 2] + TA[q, 3] == 0 else np.zeros(m)); nr += m
    for k in range(K):
        z = 1. if typ == 'S' else (Z[k] if Z[k] > 0 else 0.)
        co = {0: -T[k], 1: -T[k] * (4 + p[k]) * u[k, 0], 2: -T[k] * (4 + p[k]) * u[k, 1], 3: 40 / 81 * (3 * b[k]) ** 5, n - 1: z}
        for q in range(35):
            if pi[k, q] >= 1e-15: co[4 + NE + 35 * k + q] = pi[k, q]
        I.append(np.full(len(co), nr)); J.append(np.array(list(co))); Vv.append(np.array(list(co.values()))); rhs.append(np.zeros(1)); nr += 1
    A = coo_matrix((np.concatenate(Vv), (np.concatenate(I), np.concatenate(J))), shape=(nr, n)).tocsr(); pc, ac, Xc = cen; Ae = np.zeros((1, n)); Ae[0, 0] = 1; Ae[0, 1] = (4 + pc) * Xc; Ae[0, 2] = (4 + pc) * (ac - Xc)
    obj = np.zeros(n); obj[-1] = -1; bd = [(0, None)] * 4 + [(-20, 20)] * NE + [(None, None)] * (35 * K) + [(None, 5.)]
    r = linprog(obj, A_ub=A, b_ub=np.concatenate(rhs), A_eq=csr_matrix(Ae), b_eq=[1.], bounds=bd, method='highs')
    if r.status: return None, -9.
    x = r.x; return (x[0], x[1:3], x[3], np.einsum('ijk,k->ij', LM, x[4:4 + NE])), x[-1]
def slackG(P, kap, D, typ, gam=0.):
    """slack for the test; the gain is tested by replacing Lam on the types inside A (y-coefficient - gam) and paying gam b"""
    wJ, mu, nu, Lam = D
    if gam:
        Lam = Lam.copy(); q = TA[:, 2] + TA[:, 3] == 0; Lam[np.ix_(q, (2, 3))] -= gam       # G + gam (b - y) <= M
        a = P[:, 1]; return slackB(P, kap, (wJ, mu, nu, Lam), target(P, typ)) - gam * (1 - a) * a ** 4
    return slackB(P, kap, D, target(P, typ))
class Cell2(Cell):
    def __init__(s, r, kap, typ, dlo=.0, dhi=.008): s.r = r; s.kap = kap; s.typ = typ; s.dlo = dlo; s.dhi = dhi
    def dom(s, Q):
        p, a, X, Z = Q.T; b = 1 - a; al = alp(p); ok = (X >= 0) & (X + Z <= a + 1e-12) & (Z <= b + 1e-12) & (s.kap * X + Z >= np.maximum(s.kap * a, b) - 1e-12)
        
        if s.kap >= 1: return (Z == 0) & (X == a)                 # kap = 1: only S = A
        return ok & (Z > 0) if s.typ == 'E' else ok & ((a <= al - s.dlo) | (a >= al + s.dhi))
def sample(cell, lo, hi, rng, n):
    if cell.kap >= 1: P = lo + (hi - lo) * rng.random((n, 4)); P[:8] = lo + (hi - lo) * np.array(list(itertools.product((0, 1), repeat=4)))[::2]; P[:, 2] = P[:, 1]; P[:, 3] = 0; return P
    P = np.concatenate([lo + (hi - lo) * np.array(list(itertools.product((0, 1), repeat=4))), lo + (hi - lo) * rng.random((4 * n, 4))]); k = cell.kap
    # a part of the points on the boundary of the cap (kap X + Z = lo), on s = a and on Z = b
    Q = lo + (hi - lo) * rng.random((3 * n, 4)); Q[:n, 2] = (np.maximum(k * Q[:n, 1], 1 - Q[:n, 1]) - Q[:n, 3]) / k; Q[n:2 * n, 2] = Q[n:2 * n, 1] - Q[n:2 * n, 3]; Q[2 * n:, 3] = np.minimum(1 - Q[2 * n:, 1], hi[3]); P = np.concatenate([P, Q]); P = P[((P >= lo - 1e-12) & (P <= hi + 1e-12)).all(1)]; return P[cell.dom(P)]
def grow2(cell, rng, thr=.25, ns=80, K=7, maxn=1500, tmax=160, gam=.01):
    p0, p1, a0, a1 = cell.r; stack = [(np.array([p0, a0, 0., 0.]), np.array([p1, a1, a1, 1 - a0]), 0)]; leaves = []; bad = []; t0 = time.time(); nodes = 0; typ = cell.typ; gam = gam if typ == 'E' else 0.
    while stack:
        lo, hi, dep = stack.pop(); nodes += 1
        if nodes > maxn or time.time() - t0 > tmax: bad.append(('limit', len(stack) + 1)); break
        P = sample(cell, lo, hi, rng, ns)
        if len(P) < 3:
            P = lo + (hi - lo) * rng.random((20000, 4)); P = P[cell.dom(P)]
            if not len(P): continue
        c = np.median(P, axis=0); c = c if cell.dom(c[None])[0] else P[np.argmin((((P - c) / (hi - lo + 1e-12)) ** 2).sum(1))]
        zc = np.maximum(P[:, 3], 1e-9) if typ == 'E' else np.ones(len(P)); D = None; pts = [c]; U = (P - lo) / (hi - lo + 1e-12); d = ((U - (c - lo) / (hi - lo + 1e-12)) ** 2).sum(1)
        for _ in range(K - 1): i = int(np.argmax(d)); pts.append(P[i]); d = np.minimum(d, ((U - U[i]) ** 2).sum(1))
        w = -9; val = -9
        for rep in range(4):
            Q = np.array(pts)
            if typ == 'E' and lo[3] < 1e-9: Q = np.concatenate([Q, [[pp, aa, aa, 0.] for pp in (lo[0], hi[0]) for aa in (lo[1], min(hi[1], alp(pp) + cell.dhi))]])
            D, val = mdual(Q, typ, cell.kap, c[:3], gam)
            if D is None or val <= 0: break
            sl = slackG(P, cell.kap, D, typ, gam) / zc; w = sl.min()
            if w > thr * val: break
            pts += [P[i] for i in np.argsort(sl)[:2]]              # cutting plane
        if D is not None and val > 0 and w > thr * val:
            R = P[np.argsort(sl)[:6]]; st = (hi - lo) * .2
            for _ in range(8):
                N = np.clip(np.concatenate([R + st * rng.normal(size=R.shape) for _ in range(12)] + [R]), lo, hi); N = N[cell.dom(N)]
                if len(N): v = slackG(N, cell.kap, D, typ, gam) / (np.maximum(N[:, 3], 1e-9) if typ == 'E' else 1.); R = N[np.argsort(v)[:6]]; w = min(w, v.min())
                st = st * .7
            if w > .3 * thr * val: leaves.append((lo.tolist(), hi.tolist(), dep, float(val), float(w), [float(D[0]), D[1].tolist(), float(D[2]), D[3].tolist()])); continue
        if (hi - lo).max() < 4e-3: bad.append((c.tolist(), float(val))); continue
        wd = (hi - lo) / np.array([.8, .25, .7, .4]); i = int(np.argmax(wd))
        if D is not None and val > 0:
            Y = (P - P.mean(0)) / (hi - lo); co = np.linalg.lstsq(np.c_[Y, Y ** 2, np.ones(len(Y))], np.clip(sl, -5, 5), rcond=None)[0] if len(P) > 12 else np.r_[wd, wd * 0, 0]; sc = np.abs(co[:4]) + np.abs(co[4:8]) * .5; j = int(np.argmax(sc)); i = j if wd[j] > .05 * wd.max() else i
        m = (lo[i] + hi[i]) / 2; h1 = hi.copy(); h1[i] = m; l1 = lo.copy(); l1[i] = m; stack += [(lo, h1, dep + 1), (l1, hi, dep + 1)]
    return leaves, bad, nodes
