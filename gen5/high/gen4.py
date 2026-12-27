# Cells with TWO slopes (PowersFive/High/Two.lean).  First selection: slope k/1000, positions with a - X >= d/10^6, format of Row.lean.  Second selection: slope k2/1000 and the half
# plane k/1000 x + y <= hc = k/1000 a + (1 - k/1000) d/10^6, with ONE multiplier W[n] per type, absorbed in Lam and M.  All constants are multiplied by SC (certificates are homogeneous),
# so that the unit 10^-5, the slack 10^-5 and the gain 1/100 are relatively finer by the factor SC.
import inspect, piece, gen, gen2
from gen2 import *
SC = 8
src = inspect.getsource(piece.mdualP)
def rep(s, a, b): assert s.count(a) == 1, (a, s.count(a)); return s.replace(a, b)
src = rep(src, 'def mdualP(Q, typ, kap, ac, cen, gam=0., SA=None, eps=2e-3, one=False):', 'def mdualW(Q, typ, kap, ac, cen, gam, SA, H, one=True, eps=2e-3):')
src = rep(src, 'n = 4 + NE + 35 * K + 1 + one;', 'NW = 4 + NE + 35 * K; n = NW + 35 + 1 + one; kc, hc = H[0], H[0] * a + (1 - H[0]) * H[1]; va = np.array([kc, kc, 1., 1.]);')
src = rep(src, '                    if one: I.append(np.arange(nn) + nr)', '                    if kc: I.append(np.arange(nn) + nr); J.append(np.full(nn, NW + q)); Vv.append(-(c @ va - hc[x]))\n                    if one: I.append(np.arange(nn) + nr)')
src = rep(src, 'i = np.nonzero(r_)[0]; I.append(np.full(len(i), nr)); J.append(i); Vv.append(r_[i]);', 'i = np.nonzero(r_)[0]; I.append(np.full(len(i) + 1, nr)); J.append(np.append(i, NW + q)); Vv.append(np.append(r_[i], -((c_ - cs) @ va)));')
src = rep(src, '[(0, None)] * one + [(None, 5.)]', '[(0, None if kc else 0)] * 35 + [(0, None if typ == "S" else 0)] * one + [(None, 5.)]')
src = src[:src.index('    if r.status')] + '''    if r.status: return None, -9., 0., None
    x = r.x; W = x[NW:NW + 35]; Lam = np.einsum('ijk,k->ij', LM, x[4:4 + NE]); return (x[0], x[1:3], x[3], Lam - x[-2] - W[:, None] * va), x[-1], x[-2], W
'''
exec(compile(src, 'mdualW', 'exec'), piece.__dict__); mdualW = piece.mdualW
def slackW(Q, kap, ac, D, typ, gam, H, o, W):
    a = Q[:, 1]; return slackP(Q, kap, ac, D, typ, gam) - 40 / 81 * o - (geom(Q, kap, ac)[6] @ W) * (H[0] * a + (1 - H[0]) * H[1])
MEM = {}; EPS = 2e-3
def solve4(typ, c, part, minv, H, keep, rounds=14, key=None, ef=1.):
    """best constants for a part of the positions; H = (kc, d) in units 1 (kc = 0: no half plane); keep: filter for the positions.  Starts with few positions (those that were binding for `key` before) and adds violated ones"""
    p0, p1, a0, a1 = c['cell']; kap = c['kap']; ac = c['ac']; z0, z1 = part; g = .01 / SC if typ == 'E' else 0.
    f = lambda y: np.concatenate([box2Q(p, a, kap, y[:, 0], 1 + (1 / kap - 1) * y[:, 1]) for p in (p0, p1) for a in (a0, a1)]); w1 = z1 - z0; e0 = typ == 'E' and z0 == 0
    T = f(np.array([(z0 + w1 * max(u, .02 if e0 else 0), x) for u in np.linspace(0, 1, 11) for x in np.linspace(0, 1, 13)])); ix = np.where(keep(T))[0]; T = T[ix]; cen = ((p0 + p1) / 2, ac, .8 * ac); n = len(T)
    if not n: return 'empty'
    use = [i for i in range(n) if ix[i] in MEM.get(key, ())][:12]; use += [i for i in np.linspace(0, n - 1, min(n, 7 if use else 11)).astype(int) if i not in use]
    SA = np.array([[p, a, a, 0.] for p in (p0, (p0 + p1) / 2, p1) for a in (a0, (a0 + a1) / 2, a1)]) if e0 else None; best = None
    piece.PR2 = p0 if typ == 'E' and not gen2.NEWE else None
    for r in range(rounds):
        D, v, o, W = mdualW(T[use], typ, kap, ac, cen, g, SA, H, eps=min(2e-3, ef * EPS * (p0 - 1)))
        if D is None or v < (minv if typ == 'S' else .02 * (p0 - 1)): return None
        s = slackW(T, kap, ac, D, typ, g, H, o, W) / (T[:, 3] if typ == 'E' else 1.)
        if best is None or s.min() > best[2]: best = (D, v, float(s.min()), o, W)
        if s.min() > .7 * v: break
        q = np.argsort(s); new = []
        for i in q[:200]:             # violated positions, not too close to each other
            if i in use or s[i] > .7 * v or len(new) == 5: break
            if all(abs(T[i] - T[l]) @ np.array([1 / (p1 - p0), 1 / (a1 - a0), 5 / a0, 5 / w1 / (1 - a0)]) > .7 for l in new): new.append(i)
        if not new: break
        use += new
    D, v, m, o, W = best
    if m < .25 * v: return None
    MEM[key] = {ix[i] for i in use if s[i] < 2 * max(m, 0) + 1e-6}; return best
def con4(D, ac, o, W, kc):
    """integer constants times SC; Lam from multiples of 12 (exact edge identities), minus o, minus the half plane (rounded down)"""
    wJ, mu, nu, L_ = D; va = np.array([kc, kc, 1000., 1000.]) / 1000; oi = math.ceil(SC * o * 1e5 - 1e-6); Wi = np.array([math.ceil(SC * w * 1e5 - 1e-6) for w in W]); F_ = SC * (L_ + o + W[:, None] * va)
    y = np.linalg.lstsq(LM.reshape(140, NE), F_.reshape(140), rcond=None)[0]; ky = np.round(y / 12e-5).astype(int); Lam = np.rint(np.einsum('ijk,k->ij', LM, ky * 12.)).astype(int) - oi - np.stack([Wi * kc // 1000] * 2 + [Wi] * 2, 1); nn = math.ceil(SC * nu / ac ** 5 * 1e5)
    con = (int(round(SC * wJ * 1e5)), int(round(SC * mu[0] * 1e5)), int(round(SC * mu[1] * 1e5)), nn, [[int(x) for x in Lam[IDX[t]]] for t in X.TYS], int(oi)); return con, (con[0] / 1e5, np.array(con[1:3]) / 1e5, nn / 1e5 * ac ** 5, Lam / 1e5), [int(Wi[IDX[t]]) for t in X.TYS], Wi / 1e5
fs = inspect.getsource(gen.fbox); fs = rep(fs, 'def fbox(', 'def fboxW('); fs = rep(fs, "    ev = lambda f, Q:", "    if e['W'] is not None: M += e['W'][:, None, None, None] * (el(aff(*e['hc']), 6) / bn(6))[None, :, None, None]\n    ev = lambda f, Q:")
exec(compile(fs, 'fboxW', 'exec'), gen.__dict__); fboxW = gen.fboxW
def addW(Mt, W, kc, d, k, a):
    """exact: M_n + W_n hc, scale D 10^41 k 2^20"""
    D = 2000 * k * (1000 - k); h = X.sc(10 ** 27 * D * k * 2 ** 20, X.el([kc * x + (1000 - kc) * d for x in a], 6)); return [[[[Mt[n][i][s][r] + W[n] * h[i] for r in (0, 1)] for s in (0, 1)] for i in range(7)] for n in range(35)]
def skip(kc, d, k, bx): A0, A1, z0, z1, v0, v1 = bx; return 1024 * 1024 * k * (1000 - kc) * d < z0 * (10 ** 6 - A1) * max(1024 * k * (1000 - kc) - kc * v1 * (1000 - k), 0)
def skipF(d, k, bx): A0, A1, z0, z1, v0, v1 = bx; return z1 * (1024 * k + v1 * (1000 - k)) * (10 ** 6 - A0) < 1024 * 1024 * k * d
def exact_leaf(ty, con, k, a, L_, cods, z, v, H, W):
    b = [MM - x for x in a]
    for e in (0, 1):
        en = L_['E'][e]; Mt = X.mstage(con, ty, k, a, b, en, (L_['E'][0]['r1'], L_['E'][0]['r2']), cods[e], z, v)
        if H: Mt = addW(Mt, W, H[0], H[1], k, a)
        if min(X.final(con, ty, k, a, b, en, Mt, z, v).ravel()) < 0: return False
    return True
def con_ok(con, ty, W, kc):
    """all conditions of `conO` / `conW` in Lean"""
    L = {t: con[4][i] for i, t in enumerate(map(tuple, X.TYS))}; w = {t: W[i] for i, t in enumerate(map(tuple, X.TYS))}
    for e in [(i, j, m, 5 - i - j - m) for i in range(6) for j in range(6 - i) for m in range(6 - i - j)]:
        if e[2] + e[3] and e[1] + e[3]:
            if sum(e[i] * (1000 * L[u][i] + w[u] * (kc if i < 2 else 1000)) for i in range(4) if e[i] for u in [tuple(e[j] - (i == j) for j in range(4))]) + 5000 * con[5] < 0: return False
    return all(0 <= x <= 2 ** 20 for x in (*con[:3], con[5])) and 0 <= con[3] <= 2 ** 24 and all(abs(x) <= 2 ** 24 for r in con[4] for x in r) and all(0 <= x <= 2 ** 24 for x in W) and (ty == 'S' or (con[0] >= 10 ** 5 and con[1] == con[2] == 0))
class Tree4:
    """box tree of one part"""
    def __init__(s, ty, con, D, k, ac, P0, P1, c, H, W, Wf, maxn, far=0): s.__dict__.update(ty=ty, con=con, D=D, k=k, ac=ac, P0=P0, P1=P1, c=c, H=H, W=W, Wf=Wf, maxn=maxn, far=far, n=0, m=0, memo={})
    def leaf(s, bx):
        if bx not in s.memo: s.memo[bx] = s._leaf(bx)
        return s.memo[bx]
    def _leaf(s, bx):
        A0, A1, z0, z1, v0, v1 = bx; k = s.k
        if (s.H and skip(*s.H, k, bx)) or (s.far and skipF(s.far, k, bx)): return 0., dict(box=bx, skip=1)
        L_ = ld(s.ty, s.P0, s.P1, s.c, A0, A1); th = lambda v: 1 + v / 1024 * (1000 - k) / k; lo, hi = (A0 / 1e6, z0 / 1024, th(v0)), (A1 / 1e6, z1 / 1024, th(v1)); tot = 0; cods = []
        if not nat(L_): return -1e-2 * (A1 - A0) / 1e4, None
        for e in (0, 1):
            E = fend(s.ty, L_, e, k / 1000, s.ac, s.D, 1e-5 + 40 / 81 * s.con[5] / 1e5); E['W'] = s.Wf if s.H else None; E['hc'] = [s.H[0] / 1000 * x / 1e6 + (1 - s.H[0] / 1000) * s.H[1] / 1e6 for x in (A0, A1)] if s.H else None
            m, ch, _ = fboxW(E, lo, hi); tot += min(m, 0); cods.append([[tuple(int(x) for x in PRS[s.ty][ch[i][j]]) for j in range(3)] for i in ORD])
        if tot < -1e-9: return tot, None
        return (0., dict(box=bx, cod=cods, data=L_)) if exact_leaf(s.ty, s.con, k, [A0, A1], L_, cods, (z0, z1), (v0, v1), s.H, s.W) else (min(tot, -1e-12), None)
    def build(s, bx):
        q, lf = s.leaf(bx)
        if lf: s.n += 'cod' in lf; return lf
        s.m += 1
        if s.n >= s.maxn or s.m > 3 * s.maxn or bx[1] - bx[0] < 200: return None
        best = None
        for i in range(3):
            m = (bx[2 * i] + bx[2 * i + 1]) // 2
            if m == bx[2 * i]: continue
            l = list(bx); l[2 * i + 1] = m; h = list(bx); h[2 * i] = m; q = s.leaf(tuple(l))[0] + s.leaf(tuple(h))[0]
            if best is None or q > best[0]: best = (q, i, m, tuple(l), tuple(h))
        x = s.build(best[3]); y = x and s.build(best[4]); return y and dict(split=best[1], at=best[2], l=x, r=y)
def lvs(t): return [t] if 'box' in t else lvs(t['l']) + lvs(t['r'])
nlv = lambda t: sum('cod' in x for x in lvs(t))
LOG = []
def parts4(c, k, P0, P1, cc, A0, A1, st, H, keep, maxn, minv, zmin, far=0):
    """parts in ze, halved when they fail; None if a part cannot be done"""
    out = []; ac = c['ac']; st = st[::-1]; tot = 0
    while st:
        z0, z1, tys = st.pop(); got = None
        for ty, ef in [(y, e) for y in tys for e in ((1., 4., .25) if y == 'E' and z0 == 0 else (1.,))]:
            q = solve4(ty, c, (z0 / 1024, min(z1, 1024) / 1024), minv, (H[0] / 1000, H[1] / 1e6) if H else (0., 0.), keep, key=(k // 100, H is None, far > 0, z0 // 30, ty), ef=ef)
            if q == 'empty': q = (( .1, np.zeros(2), 0., np.zeros((35, 4))), 0., 0., 0., np.zeros(35))
            if q is None: continue
            con, D, W, Wf = con4(q[0], ac, q[3], q[4], H[0] if H else 0)
            if not con_ok(con, ty, W, H[0] if H else 0): LOG.append(('size', z0, z1)); continue
            t = Tree4(ty, con, D, k, ac, P0, P1, cc, H, W, Wf, maxn, far); T = t.build((A0, A1, z0, z1, 0, 1025))
            if T: got = dict(ty=ty, part=(z0, z1), con=con, tree=T, v=q[1], slack=q[2], W=W); break
        if got: out.append(got); continue
        m = (z0 + min(z1, 1024)) // 2
        if m - z0 < zmin(z0): LOG.append(('near' if H else 'far', z0, z1, 'LP' if q is None else 'tree %.5f' % q[2])); return None
        st += [(m, z1, tys if len(tys) == 2 else 'S'), (z0, m, tys)]
    return out
def cellN(P0, P1, A0, A1, ts, ds, maxn=16, minv=None, last='S', dmax=None):
    """slopes ts = (t1 > t2 > ... > tn), thresholds ds = (d1 > ... > d(n-1)) in units 10^-6"""
    q = (P0 + P1) / 200 - 1; minv = minv or 4e-4 * q; r = (MM - A0) / A0; ks = [math.ceil((r + (1 - r) * t) * 1000) for t in ts]; ac = round((A0 + A1) / 2e6, 5); cc = int(round(float(alp((P0 + P1) / 200)) * 1e4)) * 100; c = dict(cell=(P0 / 100, P1 / 100, A0 / 1e6, A1 / 1e6), ac=ac); sel = [None] * len(ks)
    if any(x <= y for x, y in zip(ks, ks[1:])) or min(ks) >= 1000: return None
    for n in range(len(ks))[::-1]:       # the hardest selection first
        k, f = ks[n], (list(ds) + [0])[n]; H = (ks[n - 1], ds[n - 1]) if n else None; ty = last if n == len(ks) - 1 else 'S'
        def keep(Q):
            a = Q[:, 1]; m = a - Q[:, 2] >= f / 1e6 - 1e-9
            if H: m &= H[0] / 1000 * Q[:, 2] + Q[:, 3] <= H[0] / 1000 * a + (1 - H[0] / 1000) * H[1] / 1e6 + 1e-9
            return m
        zs = max(1024 * 1024 * k * f - 1, 0) // ((1024 * k + 1025 * (1000 - k)) * (10 ** 6 - A0)); za = max(min(4 * zs, 300) if n == 0 else H[1] * 1024 // (10 ** 6 - A1) + 2, zs + 4)
        st = ([(0, zs, 'S')] if zs else []) + [(zs, za, ty), (za, 512, 'S'), (512, 1025, 'S')]
        if len(ks) == 1: st = [(0, 512, last), (512, 1025, last[::-1])]
        sel[n] = parts4(dict(c, kap=k / 1000), k, P0, P1, cc, A0, A1, st, H, keep, maxn, minv, lambda z: 48 if len(ks) == 1 else (4 if z < za else 32) if n else 8, f)
        if sel[n] is None: LOG[-1] = (n + 1,) + LOG[-1][1:]; return None
    return dict(P0=P0, P1=P1, A0=A0, A1=A1, c=cc, ks=ks, ds=list(ds), sel=sel)
def show(c): return ' | '.join(' '.join('%s[%d]%.5f:%d' % (q['ty'], q['part'][0], q['slack'], nlv(q['tree'])) for q in s if nlv(q['tree'])) for s in c['sel'])
total = lambda c: sum(nlv(q['tree']) for s in c['sel'] for q in s)
