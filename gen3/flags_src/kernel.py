"""Compare the numerical kernel of each Q with the zero vectors forced by the
two-part construction (A of measure a = 1/sqrt2, edges = triples with exactly 2 in A)."""
import pickle
import sys
from itertools import product
from math import comb
from pathlib import Path

import numpy as np

import flags as fl

ROOT = Path(__file__).resolve().parent.parent


def graph_of(parts):
    n = len(parts); m = 0
    for a, b, c in fl.triples(n):
        if parts[a] + parts[b] + parts[c] == 2:
            m |= 1 << fl.idx(a, b, c)
    return m


def zero_polys(k, sigma, flaglist, m):
    """For each labelling theta of the type by parts: dict flag -> {number of A among free: count}."""
    ty_perm = [tuple(range(k)) + q for q in __import__("itertools").permutations(range(k, m))]
    FT = np.array([[fl.idx(p[a], p[b], p[c]) for a, b, c in fl.triples(m)] for p in ty_perm], dtype=np.int64)
    pos = {f: i for i, f in enumerate(flaglist)}
    out = []
    for th in product((0, 1), repeat=k):
        if graph_of(th) != sigma:
            continue
        v = np.zeros((len(flaglist), m - k + 1), dtype=int)
        for ext in product((0, 1), repeat=m - k):
            v[pos[int(fl.canon(graph_of(th + ext), FT))], sum(ext)] += 1
        out.append((th, v))
    return out


if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    d = pickle.load(open(ROOT / "data" / f"num_N{N}.pkl", "rb"))
    a = 2 ** -0.5
    for (k, sig, fls), Q in zip(d["types"], d["Q"]):
        m = (N + k) // 2
        zp = zero_polys(k, sig, fls, m)
        V = np.array([v @ [a ** i * (1 - a) ** (m - k - i) for i in range(m - k + 1)] for _, v in zp]) if zp else np.zeros((0, len(fls)))
        w = np.linalg.eigvalsh(Q)
        rk = np.linalg.matrix_rank(V, tol=1e-9) if len(V) else 0
        res = max((v @ Q @ v for v in V), default=0)
        print(f"k={k} sigma={sig} dim={len(fls)} thetas={len(zp)} rank(V)={rk} max vQv={res:.1e} trace={w.sum():.3g}")
        print("   smallest eigs:", " ".join(f"{x:.1e}" for x in w[:12]), "| largest", f"{w[-1]:.2e}")
    tight = {}
    _, T = fl.perm_table(N)
    for i in range(N + 1):
        g = int(fl.canon(graph_of((1,) * i + (0,) * (N - i)), T))
        tight[g] = tight.get(g, 0) + comb(N, i) * a ** i * (1 - a) ** (N - i)
    y, s, gs = d["y"], d["s"], [int(g) for g in d["gs"]]
    print("tight graphs from construction:", len(tight), "max |y - y*| =", max(abs(y[i] - tight.get(g, 0)) for i, g in enumerate(gs)))
    o = np.argsort(s)
    print("smallest slacks (s, y*, y):")
    for i in o[:25]:
        print(f"   {s[i]:.2e}  {tight.get(gs[i], 0):.4f}  {y[i]:.1e}  edges={bin(gs[i]).count('1')}")
    print("slack counts <1e-8,<1e-6,<1e-4,<1e-3:", [(s < t).sum() for t in (1e-8, 1e-6, 1e-4, 1e-3)])
