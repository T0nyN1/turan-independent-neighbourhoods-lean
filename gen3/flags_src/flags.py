"""Flag algebra tables for F_{3,2}-free 3-graphs, all counts exact integers.

A 3-graph on {0..n-1} is a bitmask over triples in colex order:
    idx(a<b<c) = C(a,1) + C(b,2) + C(c,3)
so the low C(k,3) bits are the induced subgraph on the first k vertices.

F_{3,2} = {123,145,245,345}; a 3-graph is F_{3,2}-free (as a subgraph) iff
the neighbourhood of every pair is an independent set.
"""
from itertools import combinations, permutations
from math import comb, factorial

import numpy as np
from numba import njit


def idx(a, b, c):
    a, b, c = sorted((a, b, c))
    return a + comb(b, 2) + comb(c, 3)


def triples(n):
    return sorted(combinations(range(n), 3), key=lambda t: idx(*t))


def perm_table(n):
    """T[p, t] = bit of the old graph read into position t by permutation p."""
    perms = np.array(list(permutations(range(n))), dtype=np.int64)
    tr = triples(n)
    T = np.empty((len(perms), len(tr)), dtype=np.int64)
    for j, (a, b, c) in enumerate(tr):
        s = np.sort(perms[:, [a, b, c]], axis=1)
        T[:, j] = s[:, 0] + s[:, 1] * (s[:, 1] - 1) // 2 + s[:, 2] * (s[:, 2] - 1) * (s[:, 2] - 2) // 6
    return perms, T


@njit(cache=True)
def apply_all(mask, T):
    P, M = T.shape
    out = np.zeros(P, dtype=np.int64)
    for p in range(P):
        m = 0
        for t in range(M):
            m |= ((mask >> T[p, t]) & 1) << t
        out[p] = m
    return out


@njit(cache=True)
def canon(mask, T):
    best = np.int64(1) << 62
    P, M = T.shape
    for p in range(P):
        m = 0
        for t in range(M):
            m |= ((mask >> T[p, t]) & 1) << t
        if m < best:
            best = m
    return best


def forbidden_masks(n):
    """All labelled copies of F_{3,2} inside n vertices, as masks."""
    out = set()
    for five in combinations(range(n), 5):
        for pair in combinations(five, 2):
            r = [v for v in five if v not in pair]
            m = 1 << idx(*r)
            for v in r:
                m |= 1 << idx(v, *pair)
            out.add(m)
    return np.array(sorted(out), dtype=np.int64)


@njit(cache=True)
def is_free(mask, forb):
    for f in forb:
        if mask & f == f:
            return False
    return True


@njit(cache=True)
def extend(parents, shift, nlinks, T, forb):
    out = []
    for g in parents:
        for l in range(nlinks):
            m = g | (np.int64(l) << shift)
            if is_free(m, forb):
                out.append(m)
    return out


def graphs(n):
    """Canonical masks of all F_{3,2}-free 3-graphs on n vertices."""
    cur = np.array([0], dtype=np.int64)
    for k in range(3, n + 1):
        _, T = perm_table(k)
        cand = extend(cur, comb(k - 1, 3), 1 << comb(k - 1, 2), T, forbidden_masks(k))
        cur = np.array(sorted({int(canon(m, T)) for m in cand}), dtype=np.int64)
    return cur


@njit(cache=True)
def count_objective(gs, T, i, j):
    """# permutations p of G with triples i and j (012 and 013) both edges."""
    out = np.zeros(len(gs), dtype=np.int64)
    P = T.shape[0]
    for g in range(len(gs)):
        for p in range(P):
            out[g] += ((gs[g] >> T[p, i]) & 1) & ((gs[g] >> T[p, j]) & 1)
    return out


def objective(n, gs):
    """co_2 density of each G as (integer numerators, denominator n!)."""
    _, T = perm_table(n)
    return count_objective(gs, T, idx(0, 1, 2), idx(0, 1, 3)), factorial(n)


class Type:
    """Type sigma (labelled k-vertex graph) with flags on m = (N+k)/2 vertices."""

    def __init__(self, N, k, sigma):
        self.N, self.k, self.sigma = N, k, int(sigma)
        self.m = m = (N + k) // 2
        perms = [tuple(range(k)) + q for q in permutations(range(k, m))]
        tr = triples(m)
        self.FT = np.array([[idx(p[a], p[b], p[c]) for a, b, c in tr] for p in perms], dtype=np.int64)
        base, extra = comb(k, 3), comb(m, 3) - comb(k, 3)
        forb = forbidden_masks(m)
        flags, table = {}, np.full(1 << extra, -1, dtype=np.int64)
        for l in range(1 << extra):
            g = self.sigma | (l << base)
            if is_free(g, forb):
                c = int(canon(g, self.FT))
                table[l] = flags.setdefault(c, len(flags))
        order = sorted(flags)
        rank = {flags[c]: r for r, c in enumerate(order)}
        self.table = np.array([rank[x] if x >= 0 else -1 for x in table], dtype=np.int64)
        self.flags = order

    def __len__(self):
        return len(self.flags)


@njit(cache=True)
def pair_counts(g, T, T2, base, mlow, sigma, table, out):
    """out[i,j] += # permutations giving type sigma, first flag i, second flag j."""
    P = T.shape[0]
    for p in range(P):
        s = 0
        for t in range(base):
            s |= ((g >> T[p, t]) & 1) << t
        if s != sigma:
            continue
        a = 0
        b = 0
        for t in range(base, mlow):
            a |= ((g >> T[p, t]) & 1) << (t - base)
            b |= ((g >> T2[p, t]) & 1) << (t - base)
        out[table[a], table[b]] += 1


def products(N, gs, types):
    """For each type, list over G of integer matrices; denominator N!."""
    perms, T = perm_table(N)
    res = []
    for ty in types:
        k, m = ty.k, ty.m
        swap = list(range(k)) + list(range(m, N)) + list(range(k, m))
        p2 = perms[:, swap]
        tr = triples(m)
        T2 = np.empty((len(perms), len(tr)), dtype=np.int64)
        for j, (a, b, c) in enumerate(tr):
            s = np.sort(p2[:, [a, b, c]], axis=1)
            T2[:, j] = s[:, 0] + s[:, 1] * (s[:, 1] - 1) // 2 + s[:, 2] * (s[:, 2] - 1) * (s[:, 2] - 2) // 6
        mats = np.zeros((len(gs), len(ty), len(ty)), dtype=np.int64)
        for i, g in enumerate(gs):
            pair_counts(int(g), T, T2, comb(k, 3), comb(m, 3), ty.sigma, ty.table, mats[i])
        res.append(mats)
    return res


def all_types(N):
    out = []
    for k in range(N % 2, N - 1, 2):
        sig = graphs(k) if k >= 3 else [0]
        out += [Type(N, k, s) for s in sig]
    return out


if __name__ == "__main__":
    import sys, time
    for n in range(3, int(sys.argv[1]) + 1 if len(sys.argv) > 1 else 7):
        t = time.time()
        print(n, len(graphs(n)), f"{time.time()-t:.1f}s", flush=True)
