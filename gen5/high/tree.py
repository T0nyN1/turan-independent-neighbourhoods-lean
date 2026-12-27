# Complete trees for scheme (e*): cells in (p,a) with constant kap, leaves in (p,a,X,Z) with constant multipliers (wJ, mu0, mu1, nu, Lam), tested at many points.
import json
from tz import *
VJ = [np.array(m, float) for m in itertools.product((0, 1), repeat=4)]
def bverts(u, a, kap, h):
    """u: (N,4), a, h: (N,) -> candidates (N, M, 4), feasible (N, M)"""
    N = len(u); out = [u * m for m in VJ]; ks = (1., kap); hs = (a, h); W = [np.array([q, q, 1., 1.]) for q in ks]
    for f in range(4):
        o = [i for i in range(4) if i != f]
        for m in itertools.product((0, 1), repeat=3):
            c = np.zeros((N, 4))
            for i, z in zip(o, m): c[:, i] = u[:, i] * z
            for w, hh in zip(W, hs): d = c.copy(); d[:, f] = (hh - c @ w) / w[f]; out.append(d)
    for i in (0, 1):
        for j in (2, 3):
            for m in itertools.product((0, 1), repeat=2):
                c = np.zeros((N, 4)); c[:, 1 - i] = u[:, 1 - i] * m[0]; c[:, 5 - j] = u[:, 5 - j] * m[1]; r1 = a - c @ W[0]; r2 = h - c @ W[1]; c[:, i] = (r1 - r2) / (1 - kap) if kap < 1 else 0.; c[:, j] = r1 - c[:, i]; out.append(c)
    C = np.stack(out, 1); e = 1e-9; ok = (C >= -e).all(2) & (C <= u[:, None] + e).all(2) & (C @ W[0] <= a[:, None] + e) & (C @ W[1] <= h[:, None] + e); return np.clip(C, 0, None), ok
def bphi(s, p, a, r1, r2):      # values divided by a^(p-1); r1 = (b/a)^(p-1), r2 = (1/(2a))^(p-1)
    b = 1 - a; v0 = r1 * b; v1 = r2 / 2; return np.where(s <= b, r1 * s, np.where(s <= .5, v0 + (v1 - v0) * (s - b) / (.5 - b + 1e-300), v1 + (a - v1) * (s - .5) / (a - .5 + 1e-300)))
def slackB(Q, kap, D, l, A=False):
    """Q: (N,4) points (p,a,X,Z); D multipliers in units of a^(p-1); l: target / a^(p-1); returns the slack l (wJ + (4+p) mu.u) - sum"""
    wJ, mu, nu, Lam = D; p, a, X, Z = Q.T; b = 1 - a; u = np.stack([X, a - X, Z, b - Z], 1); u = np.maximum(u, 0); N = len(Q); r1 = (b / a) ** (p - 1); r2 = (.5 / a) ** (p - 1); h = kap * X + Z if not A else np.maximum(kap * a, b)
    pi = MU * np.prod(u[:, None] ** TA[None], axis=2); w = np.stack([2 * b / a, 2 * b / a, np.ones(N), np.ones(N)], 1); wt = np.prod(w[:, None] ** TA[None], axis=2); tot = nu * 40 / 81 * (3 * b) ** 5
    for i in range(4):
        q = np.where(FI == i)[0]; C, ok = bverts(u * FAC[i], a, kap, h); s = C.sum(2); f = bphi(s, p[:, None], a[:, None], r1[:, None], r2[:, None])
        G = (wJ + TA[q][:, :2] @ mu)[None, :, None] * f[:, None] + (p[:, None] * (C[:, :, :2] @ mu))[:, None] + np.einsum('qj,nmj->nqm', Lam[q], C) - nu * wt[:, q][:, :, None] * np.einsum('nj,nmj->nm', w, C)[:, None]
        G = np.where(ok[:, None], G, -1e9); tot = tot + (pi[:, q] * G.max(2)).sum(1)
    return l * (wJ + (4 + p) * (u[:, :2] @ mu)) - tot
def norm(D, p, a, X=None):       # dual of tz (absolute units) -> units of a^(p-1), scaled so that wJ + (4+p) mu.u = 1 at the centre
    mu, Lam, v, wJ, nu = D; g = a ** (p - 1); c = 1. if X is None else wJ + (4 + p) * (mu[0] * X + mu[1] * (a - X)); return wJ / c, mu / c, nu / g / c, Lam / g / c
LG = np.linspace(1.0, 5.2, 4201); LV = np.array([L(x)[0] for x in LG]); AV = np.array([L(x)[1] for x in LG])
def Lv(p): return np.interp(p, LG, LV)
def alp(p): return np.interp(p, LG, AV)
class Cell:
    def __init__(s, p0, p1, a0, a1, kap, dlo=.012, dhi=.004): s.r = (p0, p1, a0, a1); s.kap = kap; s.dlo = dlo; s.dhi = dhi
    def dom(s, Q):
        p, a, X, Z = Q.T; b = 1 - a; al = alp(p); return (X >= 1e-4) & (X + Z <= a + 1e-12) & (Z <= b + 1e-12) & (s.kap * X + Z >= np.maximum(s.kap * a, b) - 1e-12) & ((a <= al - s.dlo) | (a >= al + s.dhi))
def grow(cell, rng, thr=.2, ns=90, maxn=4000, tmax=150, verbose=False):
    p0, p1, a0, a1 = cell.r; stack = [(np.array([p0, a0, 0., 0.]), np.array([p1, a1, a1, 1 - a0]), 0)]; leaves = []; bad = []; t0 = time.time(); nodes = 0
    while stack:
        lo, hi, dep = stack.pop(); nodes += 1
        if nodes > maxn or time.time() - t0 > tmax: bad.append(('limit', len(stack) + 1)); break
        P = np.concatenate([lo + (hi - lo) * np.array(list(itertools.product((0, 1), repeat=4))), lo + (hi - lo) * rng.random((ns * 4, 4))]); P = P[cell.dom(P)]
        if not len(P):
            P = lo + (hi - lo) * rng.random((6000, 4)); P = P[cell.dom(P)]
            if not len(P): continue
        P = P[:ns + 16]; c = np.median(P, axis=0); c = c if cell.dom(c[None])[0] else P[np.argmin((((P - c) / (hi - lo + 1e-12)) ** 2).sum(1))]
        try: D0 = dualw(*c, cell.kap); D = norm(D0, c[0], c[1], c[2]); m0 = float(Lv(c[0]) - D0[2]) / c[1] ** (c[0] - 1)
        except Exception as ex: D = None; m0 = 0
        if D is not None and m0 > 0:
            sl = slackB(P, cell.kap, D, Lv(P[:, 0]) / P[:, 1] ** (P[:, 0] - 1))
            if sl.min() > thr * m0:
                R = P[np.argsort(sl)[:6]]; w = sl.min(); st = (hi - lo) * .2         # adversarial search inside the leaf
                for _ in range(8):
                    N = np.clip(np.concatenate([R + st * rng.normal(size=R.shape) for _ in range(12)] + [R]), lo, hi); N = N[cell.dom(N)]
                    if len(N): v = slackB(N, cell.kap, D, Lv(N[:, 0]) / N[:, 1] ** (N[:, 0] - 1)); R = N[np.argsort(v)[:6]]; w = min(w, v.min())
                    st = st * .7
                if w > .5 * thr * m0: leaves.append((lo.tolist(), hi.tolist(), dep, m0, float(w), [D[0], D[1].tolist(), D[2], D[3].tolist()])); continue
        elif (hi - lo).max() < 2e-3: bad.append((c.tolist(), m0)); continue
        wd = (hi - lo) / np.array([1.2, .3, .7, .4])
        if D is not None:
            sl = slackB(P, cell.kap, D, Lv(P[:, 0]) / P[:, 1] ** (P[:, 0] - 1)); Z = (P - P.mean(0)) / (hi - lo); co = np.linalg.lstsq(np.c_[Z, Z ** 2, np.ones(len(Z))], sl, rcond=None)[0] if len(P) > 12 else np.r_[wd, wd * 0, 0]
            sc = np.abs(co[:4]) + np.abs(co[4:8]) * .5; i = int(np.argmax(sc if sc.max() > 0 else wd))
            if wd[i] < .02 * wd.max(): i = int(np.argmax(wd))
        else: i = int(np.argmax(wd))
        m = (lo[i] + hi[i]) / 2; h1 = hi.copy(); h1[i] = m; l1 = lo.copy(); l1[i] = m; stack += [(lo, h1, dep + 1), (l1, hi, dep + 1)]
    return leaves, bad, nodes
def pick(p, a, ts=(.12, .15, .2, .26, .32, .38)):
    """t with the best worst margin at the centre (coarse scan)"""
    b = 1 - a; r = b / a; l = float(Lv(p)); best = (9,)
    for t in ts:
        kap = r + (1 - r) * t; lo = max(kap * a, b); w = value(p, a, a, 0., [(kap, lo)], nodes=(.5,), w1=True) - l
        for Z in (b, .93 * b, .7 * b, .3 * b, .05 * b):
            x0 = max((lo - Z) / kap, 0)
            for th in ((.02, .15, .3, .45, .6, .8, 1.) if Z > .9 * b else (0., .5, 1.)):
                X = max(x0 + th * (a - Z - x0), 1e-4); w = max(w, value(p, a, X, Z, [(kap, max(kap * X + Z, lo))], nodes=(.5,), w1=True) - l)
                if w > best[0]: break
        if w < best[0]: best = (w, t, kap)
    return best
