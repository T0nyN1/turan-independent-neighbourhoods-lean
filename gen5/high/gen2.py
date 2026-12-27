# Final generator: leaves with integer data, accepted by the EXACT check (exact.py) at both ends.  The format is the one of PowersFive/High/Box.lean and Cell.lean.
from gen import *
import exact as X
MM = X.M
def cdiv(a, b): return -((-a) // b)
def iroot_up(Xn, Yn, f):          # smallest K (up to +1) with (Xn/Yn)^(f/100) <= K/10^6
    K = int(1e6 * (Xn / Yn) ** (f / 100)) - 1
    while Xn ** f * MM ** 100 > K ** 100 * Yn ** f: K += 1
    return K
def iroot_dn(Xn, Yn, r):
    K = int(1e6 * (Xn / Yn) ** (r / 100)) + 2
    while K ** 100 * Yn ** r > Xn ** r * MM ** 100: K -= 1
    return K
def pwr(l, n): return X.prod(*([l] * n))
def upper1(P, am, a, b):          # R >= ((1-a)/a)^(P/100-1) on the interval
    n, f = divmod(P - 100, 100); K = iroot_up(MM - am, am, f); g = lambda A: ((MM - A) / A) ** n * K * (1 - f / 100 + f / 100 * ((MM - A) / A) / ((MM - am) / am)); R = [math.ceil(g(A)) + 1 for A in a]
    while True:
        q = X.sub(X.sc(100 * (MM - am), X.mul(R, pwr(a, n + 1))), X.mul(X.sc(K, X.mul(pwr(b, n), X.add(X.sc((100 - f) * (MM - am), a), X.sc(f * am, b)))), [1, 1]))
        if min(q) >= 0: return R, K
        R = [x + 1 for x in R]
def upper2(P, am, a):             # R >= (1/(2a))^(P/100-1)
    n, f = divmod(P - 100, 100); K = iroot_up(MM, 2 * am, f); g = lambda A: (MM / 2 / A) ** n * K * (1 - f / 100 + f / 100 * am / A); R = [math.ceil(g(A)) + 1 for A in a]
    while True:
        q = X.sub(X.sc(100 * 2 ** n, X.mul(R, pwr(a, n + 1))), X.sc(K * MM ** n, X.el(X.add(X.sc(100 - f, a), [f * am] * 2), n + 2)))
        if min(q) >= 0: return R, K
        R = [x + 1 for x in R]
def lower1(P, am, a, b):          # R <= ((1-a)/a)^(P/100-1)
    r = P - 100; K = iroot_dn(MM - am, am, r); R = [math.floor(K * (1 + r / 100 - r / 100 * ((MM - am) / am) * (a[i] / b[i]))) - 1 for i in (0, 1)]
    while True:
        q = X.sub(X.mul(X.sc(K, X.sub(X.sc((100 + r) * am, b), X.sc(r * (MM - am), a))), [1, 1]), X.sc(100 * am, X.mul(R, b)))
        if min(q) >= 0: return R, K
        R = [x - 1 for x in R]
def target_ok(P0, P1, c, am, a, T0, T1, w):
    r0, r1 = P0 - 100, P1 - 100; r2 = r1 + 5; d = MM - c; p1, p2, q1, q2 = w; C1 = (4 * c ** 3 * d + 4 * c * d ** 3) * c; C2 = (c ** 4 + 6 * c * c * d * d) * d; e = cdiv(max(T1[0] - T0[0], T1[1] - T0[1], 0) * (P1 - P0), 4 * (400 + P0)); H = X.sub(X.sc(C1 * p1 + C2 * q1, [r2 - r0, 5]), X.sc(C1 * p2 + C2 * q2, [r1 - r0, 0])); out = []
    for lam, r in ((0, r0), (1, r1)): pass
    # coefficients in (lam; a), degree (2, 1), homogeneous
    f = [[(100 + r) * am - r * A for A in a] for r in (r0, r1)]; L_ = [[T0[i] + e for i in (0, 1)], [T1[i] + e for i in (0, 1)]]; res = []
    for i in (0, 1):
        q = X.sub(X.mul(H, [f[0][i], f[1][i]]), X.sc(am * 5 * 10 ** 32, X.mul([L_[0][i], L_[1][i]], [1, 1]))); res += q
    return min(res) >= 0 and min(min(x) for x in f) >= 0
def target(P0, P1, c, am, a):
    r1 = P1 - 100; d = MM - c; w = (iroot_dn(c, am, r1), iroot_up(c, am, r1 + 5), iroot_dn(d, am, r1), iroot_up(d, am, r1 + 5)); v = []
    for P in (P0, P1): r = P / 100 - 1; c_ = c / 1e6; F_ = (4 * c_ ** 3 * (1 - c_) + 4 * c_ * (1 - c_) ** 3) * c_ ** (r + 1) + (c_ ** 4 + 6 * c_ ** 2 * (1 - c_) ** 2) * (1 - c_) ** (r + 1); v.append([1e6 * F_ / (am / 1e6) ** r * (1 - r * (A - am) / am) for A in a])
    lo, hi = 0, 1
    f = lambda s: ([math.floor(x) - s for x in v[0]], [math.floor(x) - s for x in v[1]])
    while not target_ok(P0, P1, c, am, a, *f(hi), w):
        hi *= 2
        if hi > 10 ** 6: raise Exception('target')
    while hi - lo > 1: m = (lo + hi) // 2; lo, hi = (lo, m) if target_ok(P0, P1, c, am, a, *f(m), w) else (m, hi)
    return f(hi), w
NEWE = False
def leafdata(ty, P0, P1, c, A0, A1):
    a = [A0, A1]; b = [MM - x for x in a]; am = (A0 + A1) // 2; E = []; K = {}
    if ty == 'S':
        (T0, T1), K['T'] = target(P0, P1, c, am, a)
        for e, (P, T) in enumerate(((P0, T0), (P1, T1))): r1, K['1%d' % e] = upper1(P, am, a, b); r2, K['2%d' % e] = upper2(P, am, a); E.append(dict(p=P, r1=r1, r2=r2, T=T))
    else:
        if NEWE:       # separate bounds for 2^-p at the two ends, with a common shift s (High/Sharp.lean)
            Y0, K['20'] = upper2(P0, am, a); Y1, K['21'] = upper2(P1, am, a); up, K['10'] = upper1(P0, am, a, b); dn, K['11'] = lower1(P1, am, a, b); lo, K['L'] = lower1(P0, am, a, b)
            e, g, G, m, D = max(up[i] - lo[i] for i in (0, 1)), min(up[i] - dn[i] for i in (0, 1)), max(lo[i] - dn[i] for i in (0, 1)), min(dn), max(Y0[i] - Y1[i] for i in (0, 1))
            assert e >= 0 and g > 0 and G >= 0 and D >= 0 and all(Y0[i] >= Y1[i] and lo[i] >= dn[i] for i in (0, 1)); s_ = -(-D * (4 * m * e + g * G) // (4 * g * m)); E = [dict(p=P0, r1=up, r2=[x + s_ for x in Y0], T=[0, 0]), dict(p=P1, r1=dn, r2=[x + s_ for x in Y1], T=[0, 0])]; K['sharp'] = [lo, e, g, G, m, D, s_]
        else:
            r2, K['20'] = upper2(P0, am, a); up, K['10'] = upper1(P0, am, a, b); dn, K['11'] = lower1(P1, am, a, b); E = [dict(p=P0, r1=up, r2=r2, T=[0, 0]), dict(p=P1, r1=dn, r2=r2, T=[0, 0])]
    for e in E:
        s1 = lambda i: (e['r2'][i] / 2 - e['r1'][i] * b[i] / MM) / (a[i] / MM - .5); s2 = lambda i: (a[i] - e['r2'][i] / 2) / (a[i] / MM - .5); u, w = [math.ceil(s1(i)) + 1 for i in (0, 1)], [math.floor(s2(i)) - 1 for i in (0, 1)]; s = 1
        while True:
            e['m1'], e['m2'] = [x + s for x in u], [x - s for x in w]
            if X.lines_ok(a, b, e, e['r2']): break
            s *= 2
    return dict(am=am, E=E, K=K)
_cache = {}
def ld(ty, P0, P1, c, A0, A1):
    k = (ty, P0, P1, c, A0, A1)
    if k not in _cache: _cache[k] = leafdata(*k)
    return _cache[k]
FL = 1e6
def fend(ty, ld_, e, kap, ac, D, mar=1e-5): E = ld_['E']; return dict(p=E[e]['p'] / 100, kap=kap, D=D, ac=ac, gam=.01 if ty == 'E' else 0., typ=ty, mar=mar if ty == 'S' else 0., r1=np.array(E[e]['r1']) / FL, q1=np.array(E[0]['r1']) / FL, q2=np.array(E[0]['r2']) / FL, r2=np.array(E[0]['r2']) / FL, m1=np.array(E[e]['m1']) / FL, m2=np.array(E[e]['m2']) / FL, l=np.array(E[e]['T']) / FL)
def con_of(D, ac, o=0.):
    """integer constants; D is replaced by the exactly rounded one"""
    wJ, mu, nu, L_ = D; oi = math.ceil(o * 1e5); L_ = L_ + o; y = np.linalg.lstsq(LM.reshape(140, NE), L_.reshape(140), rcond=None)[0]; ky = np.round(y / 12e-5).astype(int); Lam = np.rint(np.einsum('ijk,k->ij', LM, ky * 12.)).astype(int) - oi; nn = math.ceil(nu / ac ** 5 * 1e5); con = (int(round(wJ * 1e5)), int(round(mu[0] * 1e5)), int(round(mu[1] * 1e5)), nn, [[int(x) for x in Lam[IDX[t]]] for t in X.TYS]) + ((oi,) if oi else ()); return con, (con[0] / 1e5, np.array(con[1:3]) / 1e5, nn / 1e5 * ac ** 5, Lam / 1e5)
ORD = [IDX[t] for t in X.TYS]; PRS = {'E': PAIR, 'S': np.array([(i, i) for i in range(13)])}
def nat(L_): return all(min(e[f]) >= 0 and sum(e[f]) <= 8388608 for e in L_['E'] for f in ('r1', 'm1', 'm2', 'T', 'r2'))
def try_leaf(ty, con, D, k, ac, P0, P1, c, bx):
    A0, A1, z0, z1, v0, v1 = bx; L_ = ld(ty, P0, P1, c, A0, A1); th = lambda v: 1 + v / 1024 * (1000 - k) / k; lo, hi = (A0 / 1e6, z0 / 1024, th(v0)), (A1 / 1e6, z1 / 1024, th(v1)); tot = 0; cods = []
    if not nat(L_): return -1e-2 * (A1 - A0) / 1e4, None      # the Lean format has natural numbers only
    for e in (0, 1):
        m, ch, _ = fbox(fend(ty, L_, e, k / 1000, ac, D, 1e-5 + 40 / 81 * (con[5] if len(con) > 5 else 0) / 1e5), lo, hi); tot += min(m, 0); cods.append([[tuple(int(x) for x in PRS[ty][ch[i][j]]) for j in range(3)] for i in ORD])
    if tot < -1e-9: return tot, None
    a = [A0, A1]; b = [MM - x for x in a]
    for e in (0, 1):
        en = L_['E'][e]; Mt = X.mstage(con, ty, k, a, b, en, (L_['E'][0]['r1'], L_['E'][0]['r2']), cods[e], (z0, z1), (v0, v1)); R = X.final(con, ty, k, a, b, en, Mt, (z0, z1), (v0, v1))
        if min(R.ravel()) < 0: return min(tot, -1e-12), None
    return 0., dict(box=bx, cod=cods, data=L_)
def tree2(ty, con, D, k, ac, P0, P1, c, bx, maxn, cnt=None):
    cnt = cnt if cnt is not None else [0]; s, lf = try_leaf(ty, con, D, k, ac, P0, P1, c, bx)
    if lf: cnt[0] += 1; return lf
    if cnt[0] >= maxn or bx[1] - bx[0] < 300: return None
    best = None
    for i in range(3):
        m = (bx[2 * i] + bx[2 * i + 1]) // 2
        if m == bx[2 * i]: continue
        l = list(bx); l[2 * i + 1] = m; h = list(bx); h[2 * i] = m; q = try_leaf(ty, con, D, k, ac, P0, P1, c, tuple(l))[0] + try_leaf(ty, con, D, k, ac, P0, P1, c, tuple(h))[0]
        if best is None or q > best[0]: best = (q, i, m, tuple(l), tuple(h))
    cnt[1:] = [cnt[1] + 1] if len(cnt) > 1 else [1]
    if cnt[1] > 2 * maxn: return None
    x = tree2(ty, con, D, k, ac, P0, P1, c, best[3], maxn, cnt)
    if x is None: return None
    y = tree2(ty, con, D, k, ac, P0, P1, c, best[4], maxn, cnt)
    return None if y is None else dict(split=best[1], at=best[2], l=x, r=y)
def leaves(t): return [t] if 'cod' in t else leaves(t['l']) + leaves(t['r'])
def cell2(P0, P1, A0, A1, t, order, maxn=30, minv=1.2e-3, parts=((0, 512), (512, 1025))):
    r = (MM - A0) / A0; k = math.ceil((r + (1 - r) * t) * 1000); ac = round((A0 + A1) / 2e6, 4); cc = int(round(float(alp((P0 + P1) / 200)) * 1e4)) * 100; c = dict(cell=(P0 / 100, P1 / 100, A0 / 1e6, A1 / 1e6), kap=k / 1000, ac=ac); out = dict(P0=P0, P1=P1, A0=A0, A1=A1, k=k, c=cc, parts=[])
    for part, tys in zip(parts, order):
        got = None
        for ty in tys:
            q = solve(ty, c, (part[0] / 1024, min(part[1], 1024) / 1024), None, minv=minv)
            if q is None: continue
            con, D = con_of(q[0], ac); T = tree2(ty, con, D, k, ac, P0, P1, cc, (A0, A1, part[0], part[1], 0, 1025), maxn)
            if T: got = dict(ty=ty, part=part, con=con, tree=T, v=q[1], slack=q[2]); break
        if not got: return None
        out['parts'].append(got)
    return out
def cell3(P0, P1, A0, A1, t, order, maxn=24, minv=4e-4, one=True, zmin=128):
    """as cell2, with the row (1,1,1,1) for type S and adaptive parts in ze: a part that fails is halved"""
    r = (MM - A0) / A0; k = math.ceil((r + (1 - r) * t) * 1000); ac = round((A0 + A1) / 2e6, 4); cc = int(round(float(alp((P0 + P1) / 200)) * 1e4)) * 100; c = dict(cell=(P0 / 100, P1 / 100, A0 / 1e6, A1 / 1e6), kap=k / 1000, ac=ac); out = dict(P0=P0, P1=P1, A0=A0, A1=A1, k=k, c=cc, parts=[]); st = [(512, 1025, order[1]), (0, 512, order[0])]
    while st:
        z0, z1, tys = st.pop(); got = None
        for ty in tys:
            q = solve(ty, c, (z0 / 1024, min(z1, 1024) / 1024), None, minv=minv, one=one)
            if q is None: continue
            con, D = con_of(q[0], ac, q[3]); T = tree2(ty, con, D, k, ac, P0, P1, cc, (A0, A1, z0, z1, 0, 1025), maxn)
            if T: got = dict(ty=ty, part=(z0, z1), con=con, tree=T, v=q[1], slack=q[2]); break
        if got: out['parts'].append(got); continue
        m = (z0 + min(z1, 1024)) // 2
        if m - z0 < zmin: return None
        st += [(m, z1, 'S'), (z0, m, tys)]
    return out
