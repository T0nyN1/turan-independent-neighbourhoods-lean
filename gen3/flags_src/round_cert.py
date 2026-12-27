"""Round the numerical N=6 solution to an exact certificate over Q(sqrt2).

For each type, Q = B R B^T where the columns of B span the orthogonal complement of
the zero vectors of the construction.  With B normalised to the identity on the
"free" flags, R is just the principal submatrix Q[free, free]; it is rounded to
denominator D.  Finally a few entries of one small R are corrected exactly so that the
tight graphs hold with equality.

Usage: round_cert.py D [out.json] [numerical.pkl]
The pickle may carry "use" = indices of the flag types kept (default: all seven).
"""
import json
import pickle
import sys
import time
from fractions import Fraction as Fr
from math import comb, isqrt
from pathlib import Path

import numpy as np

import flags as fl
from kernel import graph_of, zero_polys

ROOT = Path(__file__).resolve().parent.parent


class S:
    """x + y*sqrt2 with rational x, y."""
    __slots__ = ("x", "y")

    def __init__(self, x, y=0):
        self.x, self.y = Fr(x), Fr(y)

    def __add__(s, o): o = _s(o); return S(s.x + o.x, s.y + o.y)
    def __sub__(s, o): o = _s(o); return S(s.x - o.x, s.y - o.y)
    def __rsub__(s, o): return _s(o) - s
    def __neg__(s): return S(-s.x, -s.y)
    def __mul__(s, o): o = _s(o); return S(s.x * o.x + 2 * s.y * o.y, s.x * o.y + s.y * o.x)
    def __truediv__(s, o):
        o = _s(o); n = o.x * o.x - 2 * o.y * o.y
        return s * S(o.x / n, -o.y / n)
    __radd__, __rmul__ = __add__, __mul__

    def sign(s):
        """Exact sign of x + y sqrt2."""
        if s.x >= 0 and s.y >= 0:
            return int(s.x > 0 or s.y > 0)
        if s.x <= 0 and s.y <= 0:
            return -1
        big = s.x * s.x - 2 * s.y * s.y  # nonzero: sqrt2 irrational
        return (1 if big > 0 else -1) * (1 if s.x > 0 else -1)

    def zero(s): return s.x == 0 and s.y == 0
    def __float__(s): return float(s.x) + float(s.y) * 2 ** 0.5
    def js(s): return str(s.x) if s.y == 0 else [str(s.x), str(s.y)]


def _s(o): return o if isinstance(o, S) else S(o)


HALF = S(0, Fr(1, 2))       # a = sqrt2/2
COMP = S(1, Fr(-1, 2))      # 1 - a


def power(z, n):
    r = S(1)
    for _ in range(n):
        r = r * z
    return r


def complement_basis(V):
    """Row reduce V (rows, over Q(sqrt2)); return pivots, free, E with v[pivot] = -E[free]."""
    V = [list(r) for r in V]
    d = len(V[0]) if V else 0
    piv = []
    for r in range(len(V)):
        best = max(((abs(float(V[i][c])), i, c) for i in range(r, len(V)) for c in range(d) if c not in piv), default=(0, 0, 0))
        _, i, c = best
        if V[i][c].zero():
            break
        V[r], V[i] = V[i], V[r]
        p = V[r][c]
        V[r] = [x / p for x in V[r]]
        for j in range(len(V)):
            if j != r and not V[j][c].zero():
                f = V[j][c]
                V[j] = [x - f * y for x, y in zip(V[j], V[r])]
        piv.append(c)
    return piv, V[:len(piv)]


def pd(R):
    """Exact positive definiteness by LDL^T over Q(sqrt2)."""
    A = [[_s(x) for x in r] for r in R]
    n = len(A)
    for k in range(n):
        if A[k][k].sign() <= 0:
            return False
        for i in range(k + 1, n):
            if A[i][k].zero():
                continue
            f = A[i][k] / A[k][k]
            for j in range(i, n):
                A[i][j] = A[i][j] - f * A[k][j]
                A[j][i] = A[i][j]
    return True


def main(D, out, num):
    t0 = time.time()
    d = pickle.load(open(num, "rb"))
    N = 6
    gs = [int(g) for g in d["gs"]]
    types = fl.all_types(N)
    types = [types[i] for i in d.get("use", range(len(types)))]
    onum, oden = fl.objective(N, np.array(gs))
    P = fl.products(N, np.array(gs), types)
    P = [p + p.transpose(0, 2, 1) for p in P]            # denominator 2*oden
    den = 2 * oden
    blocks = []
    for ty, Q in zip(types, d["Q"]):
        zp = zero_polys(ty.k, ty.sigma, ty.flags, ty.m)
        r = ty.m - ty.k
        V = [[sum((power(HALF, i) * power(COMP, r - i) * int(row[i]) for i in range(r + 1)), S(0)) for row in v] for _, v in zp]
        piv, E = complement_basis(V) if V else ([], [])
        free = [i for i in range(len(ty)) if i not in piv]
        R = [[Fr(round(Q[i, j] * D), D) for j in free] for i in free]
        blocks.append(dict(ty=ty, piv=piv, free=free, E=E, R=R))
    print(f"setup {time.time()-t0:.1f}s; kernels", [len(b["piv"]) for b in blocks], flush=True)

    def expand(b, Rsparse):
        """dict {(i,j): S} of B R B^T for a dict R on free indices (both orders given)."""
        full = {}
        rows = {f: [(f, S(1))] + [(p, -b["E"][k][f]) for k, p in enumerate(b["piv"]) if not b["E"][k][f].zero()] for f in b["free"]}
        for (i, j), x in Rsparse.items():
            for p, u in rows[i]:
                for q, w in rows[j]:
                    full[p, q] = full.get((p, q), S(0)) + u * w * x
        return full

    def inner(full, Pg):
        tot = S(0)
        for (i, j), x in full.items():
            c = int(Pg[i, j])
            if c:
                tot = tot + x * c
        return tot * Fr(1, den)

    _, T = fl.perm_table(N)
    tight = sorted({gs.index(int(fl.canon(graph_of((1,) * i + (0,) * (N - i)), T))) for i in range(N + 1)})
    Qfull = [expand(b, {(i, j): b["R"][x][y] for x, i in enumerate(b["free"]) for y, j in enumerate(b["free"])}) for b in blocks]
    lhs = {g: sum((inner(q, p[g]) for q, p in zip(Qfull, P)), S(Fr(int(onum[g]), oden))) for g in tight}
    res = [S(Fr(1, 4)) - lhs[g] for g in tight]
    print("tight residuals", [f"{float(r):.1e}" for r in res], flush=True)

    # exact correction inside the smallest type that spans the 3 independent equations
    fix = next(i for i, b in enumerate(blocks) if b["ty"].k == 2)
    b = blocks[fix]
    cand = [(i, j) for x, i in enumerate(b["free"]) for j in b["free"][x:]]
    col = {}
    for (i, j) in cand:
        f = expand(b, {(i, j): S(1), (j, i): S(1)} if i != j else {(i, i): S(1)})
        col[i, j] = [inner(f, P[fix][g]) for g in tight]
    M = np.array([[float(x) for x in col[c]] for c in cand]).T
    rank = np.linalg.matrix_rank(M, tol=1e-9)
    chosen = []
    W = M.copy()
    for _ in range(rank):                               # greedy pivoting for conditioning
        n2 = (W ** 2).sum(0); c = int(np.argmax(n2)); chosen.append(c)
        u = W[:, c] / np.sqrt(n2[c]); W = W - np.outer(u, u @ W)
    sysm = [[col[cand[c]][r] for c in chosen] + [res[r]] for r in range(len(tight))]
    row = 0
    for c in range(rank):
        p = max(range(row, len(sysm)), key=lambda r: abs(float(sysm[r][c])))
        sysm[row], sysm[p] = sysm[p], sysm[row]
        q = sysm[row][c]; sysm[row] = [x / q for x in sysm[row]]
        for r in range(len(sysm)):
            if r != row and not sysm[r][c].zero():
                f = sysm[r][c]; sysm[r] = [x - f * y for x, y in zip(sysm[r], sysm[row])]
        row += 1
    assert all(sysm[r][-1].zero() for r in range(rank, len(sysm))), "tight equations inconsistent"
    pos = {f: x for x, f in enumerate(b["free"])}
    b["R"] = [[_s(x) for x in r] for r in b["R"]]
    for c, r in zip(chosen, range(rank)):
        i, j = cand[c]; dx = sysm[r][-1]
        b["R"][pos[i]][pos[j]] = b["R"][pos[i]][pos[j]] + dx
        if i != j:
            b["R"][pos[j]][pos[i]] = b["R"][pos[i]][pos[j]]
        print("  corrected", (i, j), f"by {float(dx):.2e}")
    Qfull[fix] = expand(b, {(i, j): b["R"][pos[i]][pos[j]] for i in b["free"] for j in b["free"]})

    worst = None
    for g in range(len(gs)):
        s = S(Fr(1, 4)) - sum((inner(q, p[g]) for q, p in zip(Qfull, P)), S(Fr(int(onum[g]), oden)))
        sg = s.sign()
        assert (sg == 0) if g in tight else sg > 0, (g, float(s))
        if g not in tight:
            worst = min(worst, float(s)) if worst is not None else float(s)
    print(f"all {len(gs)} inequalities exact; smallest non-tight slack {worst:.3e}  {time.time()-t0:.1f}s", flush=True)
    for b in blocks:
        assert pd(b["R"]), ("not PD", b["ty"].k, b["ty"].sigma)
    print(f"all R exactly positive definite  {time.time()-t0:.1f}s")
    cert = dict(
        claim="sigma(F_{3,2}) <= 1/4", bound="1/4", N=N,
        number_format='a string is a rational; a pair [x, y] means x + y*sqrt(2)',
        graph_encoding="bitmask over triples a<b<c of {0..n-1}, bit = C(a,1)+C(b,2)+C(c,3)",
        types=[dict(k=b["ty"].k, sigma=b["ty"].sigma, flag_size=b["ty"].m, flags=[int(f) for f in b["ty"].flags],
                    free=b["free"], pivots=b["piv"],
                    pivot_rows=[[(-b["E"][k][f]).js() for f in b["free"]] for k in range(len(b["piv"]))],
                    R=[[_s(x).js() for x in r] for r in b["R"]]) for b in blocks])
    Path(out).write_text(json.dumps(cert, separators=(",", ":")))
    print("wrote", out, Path(out).stat().st_size, "bytes")


if __name__ == "__main__":
    D = int(sys.argv[1])
    a = sys.argv[2:] + [None] * 2
    main(D, a[0] or str(ROOT / "results" / "certificate_N6.json"), a[1] or ROOT / "data" / "num_N6.pkl")
