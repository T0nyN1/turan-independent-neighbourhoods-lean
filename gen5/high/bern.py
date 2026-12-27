# Certificate of one box in Bernstein form (floating point version of the exact format), for the scheme with pieces (`ValidOfDom`).
# Box: a in [a0,a1], ze in [z0,z1], th in [t0,t1].  "end" e: p, r1, r2, m1, m2, l = values at a0 and a1 of functions affine in a; kap, ac, D = (wJ, mu, nu, Lam), gam, typ, mar.
# om = (2b, 2b, a, a)/ac.  Pieces: slopes r1, m1, m2; intercepts 0, (r1-m1) b, (1-m2) a; rh = r1, r2, 1; hi = b, 1/2, a; lo = 0, b, 1/2.
# For each (tau, j) a choice of one of 13 pairs (x - x', y), linear in g; x, x', y, z_i = COEFFICIENTWISE positive parts;  M_tau = COEFFICIENTWISE maximum over j.
# Condition: all Bernstein coefficients (degrees 10, 5, 5) of  target den - sum pi M - nu 40/81 (3ab/ac)^5 - margin  are >= 0.
from piece import *
from math import comb
from scipy.signal import convolve
bn = lambda n: np.array([comb(n, i) for i in range(n + 1)], float)
B5 = bn(5); IA = IAA; FC = np.asarray(FAC)[FI].astype(float)
def aff(x0, x1): return np.array([x0, x1], float)              # scaled Bernstein coefficients (coefficient * binomial), degree 1
def pm(*f):
    r = np.array([1.])
    for g in f: r = np.convolve(r, g)
    return r
def el(f, n): return np.convolve(f, bn(n - len(f) + 1))       # degree elevation (scaled)
def gpoly(e, a0, a1):
    a = aff(a0, a1); b = aff(1 - a0, 1 - a1); ac = e['ac']; wJ, mu, nu, Lam = e['D']; p = e['p']; r, r2, m1, m2 = e['r1'], e['r2'], e['m1'], e['m2']; o = (2 * b / ac, a / ac); co = wJ + TA[:, :2] @ mu; one = aff(1, 1)
    m = np.stack([el(q, 5) for q in (r, m1, m2)]); k = np.stack([np.zeros(6), el(pm(r - m1, b), 5), el(pm(one - m2, a), 5)]); rh = np.stack([el(q, 5) for q in (e.get('q1', r), e.get('q2', r2), one)])
    w = np.stack([np.stack([pm(*([o[0]] * (t[0] + t[1]) + [o[1]] * (t[2] + t[3]) + [o[i // 2]])) for i in range(4)]) for t in TA])
    g = co[:, None, None, None] * m[None, :, None, :] + (Lam[:, None, :, None] * B5 - nu * w[:, None]); g[:, :, 0] += p * mu[0] * rh; g[:, :, 1] += p * mu[1] * rh
    if e['gam']: g[IA, :, 2:] -= e['gam'] * B5
    return g, co[:, None, None] * k[None]
def cand(g, kap):
    """(x - x', y) for the 13 vertices: (13,35,3,6)"""
    z = np.zeros(g.shape[:2] + (6,)); K = (kap, kap, 1., 1.); la = [z] + [z] * 4 + [g[:, :, i] for i in range(4)]; lh = [z] + [g[:, :, i] / K[i] for i in range(4)] + [z] * 4
    for i in (0, 1):
        for j in (2, 3): h = (g[:, :, j] - g[:, :, i]) / (1 - kap); lh.append(h); la.append(g[:, :, j] - h)
    return np.stack(la), np.stack(lh)
def U3(a0, a1, z0, z1, t0, t1):
    a = np.array([a0, a1])[:, None, None] * np.ones((2, 2, 2)); b = 1 - a; z = np.array([z0, z1])[None, :, None]; t = np.array([t0, t1])[None, None, :]; return a, a - t * z * b, t * z * b, z * b, (1 - z) * b
PAIR = np.array([(i, j) for i in range(13) for j in range(i, 13)])
def box(e, lo, hi, choice=None, want=False, pairs=False):
    a0, z0, t0 = lo; a1, z1, t1 = hi; kap = e['kap']; g, kc = gpoly(e, a0, a1); A, X, AX, Z, BZ = U3(a0, a1, z0, z1, t0, t1); us = (X, AX, Z, BZ); h = kap * X + Z; B = 1 - A; HF = np.full((2, 2, 2), .5); HI = (B, HF, A); LO = (0 * A, B, HF); ls, lh = cand(g, kap); K = np.array([kap, kap, 1., 1.])[:, None]
    def fin(ls, lh): lh = np.maximum(lh, 0); return np.maximum(ls, 0), np.maximum(-ls, 0), lh, np.maximum(g[None] - ls[:, :, :, None] - K * lh[:, :, :, None], 0) * FC[None, :, None, :, None]
    if pairs: i, j = PAIR.T; ls = (ls[i] + ls[j]) / 2; lh = (lh[i] + lh[j]) / 2
    x, x_, y, P = fin(ls, lh); m1 = lambda f: (f / B5).mean(-1); w0 = 6. if z0 <= 0 and e['typ'] == 'E' else 0.; mu_ = lambda u: u.mean() + w0 * u[:, 0].mean()
    if choice is None:
        sc = sum(m1(P[:, :, :, i]) * mu_(us[i]) for i in range(4)) + m1(y) * mu_(h)
        for j in range(3): sc[:, :, j] += m1(x[:, :, j]) * mu_(HI[j]) - m1(x_[:, :, j]) * mu_(LO[j])
        choice = np.argmin(sc, 0)
    I, J = np.ogrid[:35, :3]; x = x[choice, I, J]; x_ = x_[choice, I, J]; y = y[choice, I, J]; P = P[choice, I, J]
    def m3(f, u): r = np.zeros(f.shape[:-1] + (7, 2, 2)); r[..., :6, :, :] += f[..., None, None] * u[0]; r[..., 1:, :, :] += f[..., None, None] * u[1]; return r       # degree 5 in a times degree (1,1,1)
    M = m3(y, h) + sum(m3(P[:, :, i], us[i]) for i in range(4)) + m3(kc, np.ones((2, 2, 2)))
    for j in range(3): M[:, j] += m3(x[:, j], HI[j]) - m3(x_[:, j], LO[j])
    M = (M / bn(6)[:, None, None]).max(1) * bn(6)[:, None, None]
    if e['gam']: M[IA] += e['gam'] * el(aff(1 - a0, 1 - a1), 6)[:, None, None]
    pw = [[np.ones((1, 1, 1))] for _ in range(4)]
    for i in range(4):
        for _ in range(4): pw[i].append(convolve(pw[i][-1], us[i], method='direct'))
    tot = np.zeros((11, 6, 6))
    for q, t in enumerate(TA):
        f = np.ones((1, 1, 1))
        for i in range(4):
            if t[i]: f = convolve(f, pw[i][t[i]], method='direct')
        tot += MU[q] * convolve(f, M[q], method='direct')
    wJ, mu, nu, _ = e['D']; up = lambda f: convolve(f, np.einsum('i,j,k->ijk', bn(11 - f.shape[0]), bn(6 - f.shape[1]), bn(6 - f.shape[2])), method='direct')
    a = aff(a0, a1); b = aff(1 - a0, 1 - a1); ab = pm(a, b) * 3 / e['ac']; W = nu * 40 / 81 * pm(ab, ab, ab, ab, ab); den = wJ * np.ones((2, 2, 2)) + (4 + e['p']) * (mu[0] * X + mu[1] * AX)
    T = (el(pm(4 * pm(a, a, a, b) + 4 * pm(a, b, b, b), a), 6) + el(pm(pm(a, a, a, a) + 6 * pm(a, a, b, b), b, e['r1']), 6) if e['typ'] == 'E' else e['l'])[:, None, None]
    mg = e['mar'] * (Z if e['typ'] == 'E' else np.ones((2, 2, 2))); S = up(convolve(T, den, method='direct')) - tot - up(W[:, None, None]) - up(mg); S = S / np.einsum('i,j,k->ijk', bn(10), bn(5), bn(5)); return (S.min(), choice, S) if want else (S.min(), choice)
def pfun(p): return (lambda a: ((1 - a) / a) ** (p - 1)), (lambda a: (.5 / a) ** (p - 1))
def ends(typ, p, kap, ac, D, a0, a1, r1=None, r2=None, l=None):
    """affine data on [a0,a1] for the exact functions (chords): used for tests"""
    f1, f2 = pfun(p); r1 = r1 or f1; r2 = r2 or f2; s1 = lambda a: (r2(a) / 2 - r1(a) * (1 - a)) / (a - .5); s2 = lambda a: (a - r2(a) / 2) / (a - .5); fl = l or (lambda a: float(Lv(p)) / a ** (p - 1)); return dict(p=p, kap=kap, D=D, ac=ac, gam=.01 if typ == 'E' else 0., typ=typ, mar=0., r1=aff(r1(a0), r1(a1)), r2=aff(r2(a0), r2(a1)), m1=aff(s1(a0), s1(a1)), m2=aff(s2(a0), s2(a1)), l=aff(fl(a0), fl(a1)))
