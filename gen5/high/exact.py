# EXACT integer form of the certificate of one leaf (this is what the Lean checker computes).  All polynomials are lists of coefficients of x^i x'^(N-i) (x' = 1 - x).
# Leaf box: a = A/10^6 between A0, A1;  ze = z/1024 between z0, z1;  th = 1 + (v/1024) q/k between v0, v1;  kap = k/1000, q = 1000 - k.  Ends e = 0, 1.
from math import comb
import numpy as np
M = 10 ** 6
TYS = [(i, j, k, 4 - i - j - k) for i in range(5) for j in range(5 - i) for k in range(5 - i - j)]
F4 = [1, 1, 2, 6, 24]
def mlt(t): return 24 // (F4[t[0]] * F4[t[1]] * F4[t[2]] * F4[t[3]])
def add(l, m): n = max(len(l), len(m)); return [(l[i] if i < len(l) else 0) + (m[i] if i < len(m) else 0) for i in range(n)]
def sub(l, m): return add(l, [-x for x in m])
def mul(l, m):
    r = [0] * (len(l) + len(m) - 1)
    for i, x in enumerate(l):
        for j, y in enumerate(m): r[i + j] += x * y
    return r
def sc(c, l): return [c * x for x in l]
def bino(n): return [comb(n, i) for i in range(n + 1)]
def el(l, n): return mul(l, bino(n - (len(l) - 1)))
def pos(l): return [x if x > 0 else 0 for x in l]
def prod(*f):
    r = [1]
    for g in f: r = mul(r, g)
    return r
def codes(c, g, k):
    """(xh, yh) for a code 0..12: scale D/2 for x - x', D/2000 for y;  D = 2000 k q"""
    q = 1000 - k; z = [0] * 6
    if c == 0: return z, z
    if c <= 4: return z, sc(1000 * q if c <= 2 else k * q, g[c - 1])
    if c <= 8: return sc(1000 * k * q, g[c - 5]), z
    i, j = divmod(c - 9, 2); j += 2; y = sc(1000 * k, sub(g[j], g[i])); return sub(sc(1000 * k * q, g[j]), sc(1000, y)), y
def mstage(con, ty, k, a, b, en, rh, cod, z, v):
    """list over types of the tensor M (7 x 2 x 2, nested lists), scale D 10^41 k 2^20"""
    q = 1000 - k; D = 2000 * k * q; wJ, mu0, mu1, nu, Lam = con[:5]; P, r1, m1, m2 = en['p'], en['r1'], en['m1'], en['m2']; half = [M // 2, M // 2]; one = [1, 1]; HI = (b, half, a); LO = ([0, 0], b, half); th = [1024 * k + x * q for x in v]
    ml = [sc(10 ** 24, el(x, 5)) for x in (r1, m1, m2)]; rl = [sc(10 ** 22 * P, el(x, 5)) for x in (rh[0], rh[1], [M, M])]; kl = [[0] * 7, sc(10 ** 24 * D, el(mul(sub(r1, m1), b), 6)), sc(10 ** 24 * D, el(mul(sub([M, M], m2), a), 6))]; b2 = sc(2, b); W = [(sc(nu, prod(*([b2] * t + [a] * (4 - t) + [b2]))), sc(nu, prod(*([b2] * t + [a] * (4 - t) + [a])))) for t in range(5)]; B5 = bino(5); gb = sc(10 ** 33 * D, el(b, 6)); out = []
    for n, t in enumerate(TYS):
        inA = t[2] + t[3] == 0; inN = t[1] + t[3] == 0; free = (not inA and not inN, not inA, not inN, True); co = wJ + mu0 * t[0] + mu1 * t[1]; Ms = []
        for j in range(3):
            g = []
            for i in range(4):
                c = sub(add(sc(co, ml[j]), sc(Lam[n][i] * 10 ** 30, B5)), W[t[0] + t[1]][i // 2])
                if i < 2: c = add(c, sc((mu0, mu1)[i], rl[j]))
                elif ty == 'E' and inA: c = sub(c, sc(10 ** 33, B5))
                g.append(c)
            c1, c2 = cod[n][j]; x1, y1 = codes(c1, g, k); x2, y2 = codes(c2, g, k); xs = add(x1, x2); y = pos(add(y1, y2)); xp = pos(xs); xm = pos(sc(-1, xs)); zz = [pos(sub(sub(sc(D, g[i]), xs), sc(k if i < 2 else 1000, y))) if free[i] else [0] * 6 for i in range(4)]
            A = add(add(sc(co, kl[j]), sub(mul(xp, HI[j]), mul(xm, LO[j]))), add(mul(add(sc(k, y), zz[0]), a), mul(zz[3], b)))
            if ty == 'E' and inA: A = add(A, gb)
            C = mul(sub(sub(zz[1], zz[0]), sc(k, y)), b); E = mul(sub(add(sc(1000, y), zz[2]), zz[3]), b)
            Ms.append([[[A[i] * k * 2 ** 20 + z[s] * th[r] * C[i] + z[s] * k * 1024 * E[i] for r in (0, 1)] for s in (0, 1)] for i in range(7)])
        out.append([[[max(Ms[j][i][s][r] for j in range(3)) for r in (0, 1)] for s in (0, 1)] for i in range(7)])
    return out
def oA(x): return np.array(x, dtype=object)
def conv(f, g):
    r = np.zeros(tuple(x + y - 1 for x, y in zip(f.shape, g.shape)), dtype=object)
    for i in np.ndindex(g.shape):
        if g[i] != 0: r[tuple(slice(x, x + n) for x, n in zip(i, f.shape))] += f * g[i]
    return r
def elt(f, n=(10, 5, 5)): return conv(f, oA([[[x * y * z for z in bino(n[2] - f.shape[2] + 1)] for y in bino(n[1] - f.shape[1] + 1)] for x in bino(n[0] - f.shape[0] + 1)]))
def final(con, ty, k, a, b, en, Mt, z, v):
    """all Bernstein coefficients of the final inequality (times binomials), exact"""
    q = 1000 - k; D = 2000 * k * q; wJ, mu0, mu1, nu = con[:4]; o = con[5] if len(con) > 5 else 0; th = [1024 * k + x * q for x in v]; K2 = k * 2 ** 20; Su = M * K2
    u = [oA([[[a[i] * K2 - z[s] * th[r] * b[i] for r in (0, 1)] for s in (0, 1)] for i in (0, 1)]), oA([[[z[s] * th[r] * b[i] for r in (0, 1)] for s in (0, 1)] for i in (0, 1)]), oA([[[z[s] * k * 1024 * b[i] for r in (0, 1)] for s in (0, 1)] for i in (0, 1)]), oA([[[(1024 - z[s]) * k * 1024 * b[i] for r in (0, 1)] for s in (0, 1)] for i in (0, 1)])]
    lev = {t: oA(Mt[n]) * mlt(t) for n, t in enumerate(TYS)}      # Horner: remove one factor at a time, the first positive index
    for d in (4, 3, 2, 1):
        new = {}
        for t, f in lev.items():
            i = next(i for i in range(4) if t[i]); s = tuple(x - (j == i) for j, x in enumerate(t)); g = conv(f, u[i]); new[s] = new[s] + g if s in new else g
        lev = new
    P = lev[(0, 0, 0, 0)]; S = D * k ** 5 * 2 ** 100; ab = mul(a, b); W = oA([[[x]] for x in prod(ab, ab, ab, ab, ab)]) * (40 * 243 * nu * S)
    if ty == 'S': den = oA([[[wJ * 100 * Su] * 2] * 2] * 2) + (400 + en['p']) * (mu0 * u[0] + mu1 * u[1]); T = conv(den, oA([[[x]] for x in en['T']])) * (81 * 10 ** 46 * D * k ** 4 * 2 ** 80); R = elt(T) - elt(oA([[[81 * 10 ** 60 * S]]]))
    else: a3b = prod(a, a, a, b); ab3 = prod(a, b, b, b); F = add(sc(4 * M, mul(mul(add(a3b, ab3), a), [1, 1])), mul(mul(add(prod(a, a, a, a), sc(6, mul(ab, ab))), b), en['r1'])); R = elt(oA([[[x]] for x in F]) * (81 * 10 ** 24 * wJ * S))
    if o: R = R - elt(oA([[[40 * 10 ** 60 * o * S]]]))
    return R - elt(W) - 81 * P
def lines_ok(a, b, en, r2):
    """line_1(1/2) >= r2/2 and line_2(1/2) >= r2/2, times 2 * 10^12"""
    r1, m1, m2 = en['r1'], en['m1'], en['m2']; h = [2 * x - M for x in a]; q1 = sub(add(sc(2, mul(r1, b)), mul(m1, h)), sc(M, mul(r2, [1, 1]))); q2 = sub(sub(sc(2 * M, mul(a, [1, 1])), mul(m2, h)), sc(M, mul(r2, [1, 1]))); return min(q1) >= 0 and min(q2) >= 0
