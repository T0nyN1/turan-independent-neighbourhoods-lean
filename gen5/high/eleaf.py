# option (e): number of leaves in (p, a, X, Z).  Multipliers = LP dual at one point of the box, slack evaluated at points of (box n domain).
# leaves counted by E[1/vol(leaf(z))] over uniform z in the root box (domain points only).
from cap1 import *
TY = types(5); IDX = {t: i for i, t in enumerate(TY)}; TA = np.array(TY); MU = np.array([24 / np.prod([factorial(x) for x in t]) for t in TY])
FAC = np.array([[1, 1, 1, 1], [0, 0, 1, 1], [0, 1, 0, 1], [0, 0, 0, 1]])
FI = np.array([(1 if t[2] + t[3] == 0 else 0) + (2 if t[1] + t[3] == 0 else 0) for t in TY])
def dual(p, a, X, Z, kap):
    """(mu0, mu1, Lam[35,4], t*) with  sum pi max[(1+mu.t) phi + p g mu.c + Lam.c] <= t (1 + (4+p) mu.u) at the optimum"""
    h = max(kap * X + Z, 0); v, r, T, P, PI = value(p, a, X, Z, [(kap, h)], full=True); b = 1 - a; u = np.array([X, a - X, Z, b - Z]); s = P.sum(1); tt = TA[T]
    f = np.where(s <= b, b ** (p - 1) * s, b ** p + (a ** p - b ** p) / (a - b) * (s - b)); g = a ** (p - 1); y = r.eqlin.marginals; z = -r.ineqlin.marginals; sJ = z[0]; mu = np.zeros(2); k = 1
    for i in (0, 1):
        if u[i] > 1e-9: d = PI * (tt[:, i] * f + p * g * P[:, i]) / u[i]; mu[i] = z[k] / d.max() / u[i]; k += 1
    Lam = np.zeros((35, 4)); k = 35
    for e in edges(5):
        rows = []; js = [j for j in range(4) if e[j]]
        for j in js: t = list(e); t[j] -= 1; i = IDX[tuple(t)]; rows.append((i, j, np.where(T == i, PI * P[:, j] * 5 / e[j], 0.)))
        for i, j, q in rows[1:]:
            m = np.abs(rows[0][2] - q).max()
            if m > 1e-14: l = -y[k] / m; k += 1; Lam[rows[0][0], rows[0][1]] -= l * 5 / e[rows[0][1]]; Lam[i, j] += l * 5 / e[j]
    assert k == len(y); return mu, Lam, v, max(sJ, 0.)
def slack(p, a, X, Z, kap, D, l=None, sgn=1.):
    mu, Lam, _, wJ = D; b = 1 - a; u = np.maximum(np.array([X, a - X, Z, b - Z]), 0.); lines = [(1., a), (kap, kap * X + Z)]; g = a ** (p - 1); tot = 0.; pi = MU * np.prod(u ** TA, axis=1)
    for i in range(4):
        q = FI == i; C = verts(u * FAC[i], lines); s = C.sum(1); f = np.where(s <= b, b ** (p - 1) * s, b ** p + (a ** p - b ** p) / (a - b) * (s - b))
        G = (wJ + TA[q][:, :2] @ mu)[:, None] * f[None] + p * g * (C[:, :2] @ mu)[None] + Lam[q] @ C.T; tot += pi[q] @ G.max(1)
    l = L(p)[0] if l is None else l; return l * (wJ + (4 + p) * (mu @ u[:2])) - tot       # > 0: contradiction
LC = {}
def LL(p):
    p = round(p, 9)
    if p not in LC: LC[p] = L(p)[0]
    return LC[p]
def kapof(p, a): return None
def leaf(z, root, inside, kapf, maxd=44, ns=70, thr=0.15, rng=np.random.default_rng(0), mind=1e-5):
    lo = np.array(root[0], float); hi = np.array(root[1], float); vol = 1.; dep = 0
    while dep < maxd:
        c = (lo + hi) / 2; pts = [q for q in (lo + (hi - lo) * np.array(m) for m in itertools.product((0, 1), repeat=4)) if inside(q)] + [z]
        for _ in range(ns):
            q = lo + (hi - lo) * rng.random(4)
            if inside(q): pts.append(q)
        c = c if inside(c) else np.mean(pts, axis=0); c = c if inside(c) else z; kap = kapf(*((lo[:2] + hi[:2]) / 2))
        try: D = dual(*c, kap)
        except Exception: D = None
        if D is not None:
            m0 = LL(c[0]) - D[2]
            if m0 > 0:
                sc = 1.; w = min(slack(*q, kap, D, LL(q[0])) / (D[3] + (4 + q[0]) * (D[0] @ [q[2], q[1] - q[2]])) for q in pts)
                if w > thr * m0 and w > mind:
                    q = lo + (hi - lo) * rng.random((400, 4)); sh = max(np.mean([inside(x) for x in q]), 1 / 400); return vol * sh, dep, m0, D
            elif np.abs(hi - lo).max() < 1e-3: return None, dep, m0, D
        # halve the coordinate whose change matters most (one-sided test), relative widths
        best = None; wd = (hi - lo) / np.array([1.3, .32, .7, .4])
        if D is not None and D[2] < LL(c[0]):
            sc = []
            for i in range(4):
                v = 9
                for sg in (0, 1):
                    q = c.copy(); q[i] = (lo, hi)[sg][i]
                    if inside(q): v = min(v, slack(*q, kap, D, LL(q[0])))
                sc.append(v if v < 9 else -wd[i] * 1e-3)
            i = int(np.argmin(sc))
        else: i = int(np.argmax(wd))
        m = (lo[i] + hi[i]) / 2
        if z[i] < m: hi[i] = m
        else: lo[i] = m
        vol /= 2; dep += 1
    return None, dep, None, None
