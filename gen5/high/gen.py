# Generator: cells in (p,a), one slope, separate constants (type S or E) on parts of ze, acceptance by the Bernstein tree with ROUNDED constants.
from bern import *
from marg import box2Q
import json, math
GAM = .01      # gain of type E, relative to the normalisation of the constants
XG = [np.linspace(0, 1, n + 1) for n in (10, 5, 5)]
def bmat(n, x): return np.array([[comb(n, i) * t ** i * (1 - t) ** (n - i) for i in range(n + 1)] for t in x])
V10, V5, V6a, V1a, V1z = bmat(10, XG[0]), bmat(5, XG[1]), bmat(6, XG[0]), bmat(1, XG[0]), bmat(1, XG[1]); I10, I5 = np.linalg.inv(V10), np.linalg.inv(V5)
def fbox(e, lo, hi, choice=None):
    """same as bern.box, evaluated at a grid and converted back (fast)"""
    a0, z0, t0 = lo; a1, z1, t1 = hi; kap = e['kap']; g, kc = gpoly(e, a0, a1); A, X, AX, Z, BZ = U3(a0, a1, z0, z1, t0, t1); us = (X, AX, Z, BZ); h = kap * X + Z; B = 1 - A; HF = np.full((2, 2, 2), .5); HI = (B, HF, A); LO = (0 * A, B, HF); ls, lh = cand(g, kap); K = np.array([kap, kap, 1., 1.])[:, None]
    if e['typ'] == 'E': i, j = PAIR.T; ls = (ls[i] + ls[j]) / 2; lh = (lh[i] + lh[j]) / 2
    if choice is None:
        y = np.maximum(lh, 0); P = np.maximum(g[None] - ls[:, :, :, None] - K * y[:, :, :, None], 0) * FC[None, :, None, :, None]; m1 = lambda f: (f / B5).mean(-1); w0 = 1e4 if z0 <= 0 and e['typ'] == 'E' else 0.; mu_ = lambda u: u.mean() + w0 * u[:, 0].mean(); sc = sum(m1(P[:, :, :, i]) * mu_(us[i]) for i in range(4)) + m1(y) * mu_(h)
        for j in range(3): sc[:, :, j] += m1(np.maximum(ls[:, :, j], 0)) * mu_(HI[j]) - m1(np.maximum(-ls[:, :, j], 0)) * mu_(LO[j])
        choice = np.argmin(sc, 0)
    I, J = np.ogrid[:35, :3]; ls = ls[choice, I, J]; y = np.maximum(lh[choice, I, J], 0); x = np.maximum(ls, 0); x_ = np.maximum(-ls, 0); P = np.maximum(g - ls[:, :, None] - K * y[:, :, None], 0) * FC[:, None, :, None]
    def m3(f, u): r = np.zeros(f.shape[:-1] + (7, 2, 2)); r[..., :6, :, :] += f[..., None, None] * u[0]; r[..., 1:, :, :] += f[..., None, None] * u[1]; return r
    M = m3(y, h) + sum(m3(P[:, :, i], us[i]) for i in range(4)) + m3(kc, np.ones((2, 2, 2)))
    for j in range(3): M[:, j] += m3(x[:, j], HI[j]) - m3(x_[:, j], LO[j])
    M = (M / bn(6)[:, None, None]).max(1)
    if e['gam']: M[IA] += e['gam'] * (el(aff(1 - a0, 1 - a1), 6) / bn(6))[:, None, None]
    ev = lambda f, Q: np.einsum('xi,yj,zk,...ijk->...xyz', Q, V1z, V1z, f, optimize=True); Mv = ev(M, V6a); uv = np.stack([ev(u, V1a) for u in us]); wJ, mu, nu, _ = e['D']; pi = MU[:, None, None, None] * np.prod(uv[None] ** TA[:, :, None, None, None], axis=1); tot = (pi * Mv).sum(0); av = V1a @ np.array([a0, a1]); bv = 1 - av
    T = (4 * av ** 3 * bv + 4 * av * bv ** 3) * av + (av ** 4 + 6 * av ** 2 * bv ** 2) * bv * (V1a @ e['r1']) if e['typ'] == 'E' else V1a @ e['l']; den = wJ + (4 + e['p']) * (mu[0] * uv[0] + mu[1] * uv[1]); S = T[:, None, None] * den - tot - (nu * 40 / 81 * (3 * av * bv / e['ac']) ** 5)[:, None, None] - e['mar'] * (uv[2] if e['typ'] == 'E' else 1.)
    S = np.einsum('ix,jy,kz,xyz->ijk', I10, I5, I5, S, optimize=True); return S.min(), choice, S
def edata(typ, p0, p1, kap, ac, D, a0, a1, mar):
    """data of the two ends, affine on [a0,a1], as they have to be certified (chords = upper bounds, tangents = lower bounds; corrections computed on a grid)"""
    P = np.linspace(p0, p1, 9); s = (P - p0) / (p1 - p0); am = (a0 + a1) / 2; A = np.linspace(a0, a1, 9); f1 = lambda p, a: ((1 - a) / a) ** (p - 1); f2 = lambda p, a: (.5 / a) ** (p - 1); eps = 2e-6; out = []; lin = lambda v0, v1: v0 + (v1 - v0) * (A - a0) / (a1 - a0)
    if typ == 'S':
        fl = lambda p, a: Lv(p) / a ** (p - 1); L0 = [None, None]
        for i, p in enumerate((p0, p1)): d = (fl(p, am + 1e-5) - fl(p, am - 1e-5)) / 2e-5; L0[i] = np.array([fl(p, am) + d * (x - am) for x in (a0, a1)])
        err = max(max((1 - t) * lin(*L0[0])[k] + t * lin(*L0[1])[k] + t * (1 - t) * (p1 - p0) * max(lin(*L0[1])[k] - lin(*L0[0])[k], 0) / (4 + p) - fl(p, A[k]) for k in range(9)) for p, t in zip(P, s)); err = max(err, 0) + eps
        R = [(np.array([f1(p, a0), f1(p, a1)]) + eps, np.array([f2(p, a0), f2(p, a1)]) + eps) for p in (p0, p1)]
    else:
        up = np.array([f1(p0, a0), f1(p0, a1)]) + eps; d = (f1(p1, am + 1e-5) - f1(p1, am - 1e-5)) / 2e-5; dn = np.array([f1(p1, am) + d * (x - am) for x in (a0, a1)]) - eps; r0 = np.array([f2(p0, a0), f2(p0, a1)]); r1_ = np.array([f2(p1, a0), f2(p1, a1)]); de = 0.
        for p in P: t = (lin(*up) - f1(p, A)) / (lin(*up) - lin(*dn)); de = max(de, (f2(p, A) - (1 - t) * lin(*r0) - t * lin(*r1_)).max())
        R = [(up, r0 + de + eps), (dn, r1_ + de + eps)]; L0 = [np.zeros(2)] * 2; err = 0.
    for i, p in enumerate((p0, p1)):
        r1, r2 = R[i]; b = lambda a: 1 - a; s1 = lambda k, a: (r2[k] / 2 - r1[k] * b(a)) / (a - .5); s2 = lambda k, a: (a - r2[k] / 2) / (a - .5)
        # slopes affine in a with line_1(1/2) >= r2/2 and line_2(1/2) >= r2/2 on [a0,a1]: chords, corrected
        m1 = np.array([s1(0, a0), s1(1, a1)]); m2 = np.array([s2(0, a0), s2(1, a1)]); h = A - .5; q1 = lin(*r1) * (1 - A) + lin(*m1) * h - lin(*r2) / 2; q2 = A - lin(*m2) * h - lin(*r2) / 2; m1 = m1 + max(-(q1 / h).min(), 0) + 1e-9; m2 = m2 - max(-(q2 / h).min(), 0) - 1e-9
        out.append(dict(p=p, kap=kap, D=D, ac=ac, gam=.01 if typ == 'E' else 0., typ=typ, mar=mar, r1=r1, r2=r2, m1=m1, m2=m2, l=L0[i] - err))
    return out
def tree(typ, c, D, part, mar, maxn=120):
    """boxes that certify the part; returns list of (end, lo, hi) or None"""
    p0, p1, a0, a1 = c['cell']; kap = c['kap']; ac = c['ac']; z0, z1 = part; res = []; WD = np.array([.03, .35, .5 * (1 / kap - 1)]); cache = {}
    tol = -1e-11
    for end in (0, 1):
        st = [(np.array([a0, z0, 1.]), np.array([a1, z1, 1 / kap]))]
        while st:
            lo, hi = st.pop(); k = (lo[0], hi[0]); cache.setdefault(k, None); cache[k] = cache[k] or edata(typ, p0, p1, kap, ac, D, lo[0], hi[0], mar); e = cache[k][end]; v, ch, S = fbox(e, lo, hi)
            if v >= tol: res.append((end, lo.tolist(), hi.tolist())); continue
            if len(res) + len(st) > maxn or (hi - lo)[0] < 2e-4: return None
            best = None
            for i in range(3):
                m = (lo[i] + hi[i]) / 2; h1 = hi.copy(); h1[i] = m; l1 = lo.copy(); l1[i] = m; q = 0
                for l_, h_ in ((lo, h1), (l1, hi)): kk = (l_[0], h_[0]); cache.setdefault(kk, None); cache[kk] = cache[kk] or edata(typ, p0, p1, kap, ac, D, l_[0], h_[0], mar); q += min(fbox(cache[kk][end], l_, h_)[0], 0)
                q -= 1e-9 * (hi - lo)[i] / WD[i] * -1
                if best is None or q > best[0]: best = (q, i, h1, l1)
            st += [(lo, best[2]), (best[3], hi)]
    return res
def rnd(D):
    """rational constants: wJ, mu, nu multiples of 1e-5; Lam from y_e = 12 k 1e-5, so that Lam is a multiple of 1e-5 and the edge identities hold exactly"""
    wJ, mu, nu, Lam = D; y = np.linalg.lstsq(LM.reshape(140, NE), Lam.reshape(140), rcond=None)[0]; k = np.round(y / 12e-5).astype(int); L_ = np.einsum('ijk,k->ij', LM, k * 12e-5); return (round(wJ, 5), np.round(mu, 5), math.ceil(nu * 1e5) / 1e5, L_), k.tolist()
def solve(typ, c, part, rng, rounds=9, minv=6e-4, one=False):
    p0, p1, a0, a1 = c['cell']; kap = c['kap']; ac = c['ac']; z0, z1 = part; g = GAM if typ == 'E' else 0.; zm = max(z0, .01) if typ == 'E' else z0; f = lambda y: np.concatenate([box2Q(p, a, kap, y[:, 0], 1 + (1 / kap - 1) * y[:, 1]) for p in (p0, p1) for a in (a0, a1)]); y = np.array([(z, x) for z in (zm, z1) for x in (0., .5, 1.)] + [((zm + z1) / 2, .5)]); Q = f(y); n = 9; T = np.array([(max(zm / 10 if typ == 'E' else z0, z0 + (z1 - z0) * (u * u if z0 == 0 else u)), x) for u in np.linspace(0, 1, n) for x in np.linspace(0, 1, 9)]); T = f(T); cen = ((p0 + p1) / 2, ac, .8 * ac)
    SA = np.array([[p, a, a, 0.] for p in (p0, (p0 + p1) / 2, p1) for a in (a0, (a0 + a1) / 2, a1)]) if typ == 'E' and z0 == 0 else None
    for r in range(rounds):
        o_ = 0.
        if one and typ == 'S': D, v, o_ = mdualP(Q, typ, kap, ac, cen, g, SA, one=True)
        else: D, v = mdualP(Q, typ, kap, ac, cen, g, SA)
        if D is None or v < (minv if typ == 'S' else .02): return None
        s = slackP(T, kap, ac, D, typ, g) / (T[:, 3] if typ == 'E' else 1.) - 40 / 81 * o_
        if s.min() > .5 * v: return D, v, float(s.min()), o_
        o = np.argsort(s); Q = np.concatenate([Q, T[o[[0, 2, 7]]]])
    return (D, v, float(s.min()), o_) if s.min() > .15 * v else None
def cell(p0, p1, a0, a1, t, rng, order, parts=((0., .5), (.5, 1.)), maxn=120):
    r = (1 - a0) / a0; kap = math.ceil((r + (1 - r) * t) * 1000) / 1000; c = dict(cell=(p0, p1, a0, a1), kap=kap, ac=round((a0 + a1) / 2, 4), parts=[])
    for part, ty in zip(parts, order):
        ok = None
        for typ in ty:
            q = solve(typ, c, part, rng)
            if q is None: continue
            D, v, w = q[:3]; D, k = rnd(D); mar = max(1e-5, .02 * w) if typ == 'S' else 0.; b = tree(typ, c, D, part, mar, maxn)
            if b is not None: ok = dict(typ=typ, part=part, D=[D[0], D[1].tolist(), D[2]], y=k, v=v, slack=w, mar=mar, boxes=b); break
        if ok is None: return None, part
        c['parts'].append(ok)
    return c, None
