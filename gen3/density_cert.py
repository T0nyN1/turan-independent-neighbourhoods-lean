"""Exact certificate for the density theorem (edge density <= 4/9) on 6 vertices, two types.

Numerical optimum -> kernel vectors of O(A, B) with |A| = 2/3 split off -> L diag(d) L^T with L and d rounded ->
a few d corrected exactly so that the five classes of O(A, B) hold with equality.  Everything is checked with fractions.

Output density_cert.json: for each type integer columns m_k and natural weights w_k with
    D * Q[r][c] = sum_k w_k m_k[r] m_k[c],   r, c = codes (bits ijx, ijy, ixy, jxy / ijx, ikx, jkx, ilx, jlx, klx).
"""
import json, os, sys
from fractions import Fraction as F
from math import comb, factorial, gcd, lcm
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "flags_src"))
import numpy as np
from flags import graphs, all_types, products, perm_table, canon, idx
from ipm import solve
from kernel import graph_of, zero_polys
from round_cert import S, complement_basis

QL, QD = 64, 64          # L is rounded to multiples of 1/QL, d to multiples of 1/QD
N = 6
gs = [int(g) for g in graphs(N)]
types = [t for t in all_types(N) if (t.k, t.sigma) in ((2, 0), (4, 3))]
PI = [p + p.transpose(0, 2, 1) for p in products(N, np.array(gs), types)]      # over 2 * 6!
den = 2 * factorial(N)
edges = [bin(g).count("1") for g in gs]
c, Q, s, y, info = solve(np.array(edges) / 20, [p / den for p in PI])
print("bound - 4/9 = %.1e" % (c - 4 / 9))
_, T = perm_table(N)
tight = sorted({gs.index(int(canon(graph_of((1,) * i + (0,) * (N - i)), T))) for i in range(N + 1)})

cols, d = [], []        # columns as (type, integer vector on flags)
for n, (ty, q) in enumerate(zip(types, Q)):
    r = ty.m - ty.k
    V = [[S(sum(F(2, 3) ** i * F(1, 3) ** (r - i) * int(row[i]) for i in range(r + 1))) for row in v]
         for _, v in zero_polys(ty.k, ty.sigma, ty.flags, ty.m)]
    piv, E = complement_basis(V)
    free = [i for i in range(len(ty)) if i not in piv]
    L = np.linalg.cholesky(q[np.ix_(free, free)])
    for k in range(len(free)):
        l = [F(round(QL * x), QL) for x in L[:, k] / L[k, k]]
        v = [F(0)] * len(ty)
        for i, f in enumerate(free): v[f] = l[i]
        for p, row in zip(piv, E): v[p] = -sum((row[f].x * v[f] for f in free), F(0))
        m = lcm(*[x.denominator for x in v]); m = F(m, gcd(*[int(x * m) for x in v]))
        cols.append((n, [int(x * m) for x in v])); d.append(F(round(float(L[k, k] ** 2 / m ** 2) * QD * int(m ** 2) or 1), QD * int(m ** 2)))
    print("type", ty.k, ty.sigma, "flags", len(ty), "columns", len(free), "max entry", max(abs(x) for t, v in cols if t == n for x in v))

A = [[F(int(np.array(v) @ PI[n][g] @ np.array(v)), den) for n, v in cols] for g in range(len(gs))]
def slack(g): return F(4, 9) - F(edges[g], 20) - sum(a * x for a, x in zip(A[g], d))
print("residuals of the tight classes", ["%.1e" % float(slack(g)) for g in tight])
# correct a few d so that the tight classes hold with equality
W = np.array([[float(A[g][k] * d[k]) for k in range(len(d))] for g in tight]); rank = np.linalg.matrix_rank(W, tol=1e-9); ch = []
for _ in range(rank):
    n2 = (W ** 2).sum(0); k = int(np.argmax(n2)); ch.append(k); u = W[:, k] / np.sqrt(n2[k]); W = W - np.outer(u, u @ W)
M = [[A[g][k] for k in ch] + [slack(g)] for g in tight]; row = 0
for j in range(rank):
    p = max(range(row, len(M)), key=lambda r: abs(M[r][j])); M[row], M[p] = M[p], M[row]
    M[row] = [x / M[row][j] for x in M[row]]
    for r in range(len(M)):
        if r != row: M[r] = [x - M[r][j] * z for x, z in zip(M[r], M[row])]
    row += 1
assert all(M[r][-1] == 0 for r in range(rank, len(M)))
for j, k in enumerate(ch): print("  d[%d] = %.4f corrected by %.1e" % (k, d[k], M[j][-1])); d[k] += M[j][-1]
assert min(d) > 0
sl = [slack(g) for g in range(len(gs))]
assert all(sl[g] == 0 for g in tight) and all(sl[g] > 0 for g in range(len(gs)) if g not in tight)
print("rank", rank, "smallest slack of the other classes %.2e" % float(min(x for x in sl if x)))
D = lcm(*[x.denominator for x in d]); w = [int(x * D) for x in d]
print("D =", D, "bits", D.bit_length(), "max w bits", max(w).bit_length())

# columns indexed by codes instead of flags
def code_index(n):
    ty = types[n]; out = {}
    tr = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)] if n == 0 else [(0, 1, 4), (0, 2, 4), (1, 2, 4), (0, 3, 4), (1, 3, 4), (2, 3, 4)]
    for code in range(1 << len(tr)):
        m = ty.sigma | sum(1 << idx(*t) for i, t in enumerate(tr) if code >> i & 1)
        r = ty.table[m >> comb(ty.k, 3)]
        if r >= 0: out[code] = int(r)
    return out
types_out = []
for n in (0, 1):
    ix = code_index(n); size = (16, 64)[n]
    types_out.append(dict(size=size, w=[w[k] for k in range(len(w)) if cols[k][0] == n],
                          cols=[[v[ix[r]] if r in ix else 0 for r in range(size)] for t, v in cols if t == n]))
json.dump(dict(D=D, types=types_out), open(os.path.join(HERE, "density_cert.json"), "w"), separators=(",", ":"))
