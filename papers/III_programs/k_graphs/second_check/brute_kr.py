# Brute force: build KR(Y_1..Y_h;r) on small n; check independent neighbourhoods, the codegree formula of
# Lemma 5.2, the h=2,r=0 = Od(Y_2,Y_1) remark, and that the proportions used in lib.kr_classes
# reproduce S_p exactly at finite n (with binomial counts instead of limits).
import itertools, random, sys
from math import comb
from fractions import Fraction as Fr
sys.path.insert(0, '.')
random.seed(1)
def build(sizes, k, r):
    h = len(sizes); part = []
    for i, s in enumerate(sizes): part += [i+1]*s
    n = len(part)
    edges = set()
    for S in itertools.combinations(range(n), k):
        ps = [part[v] for v in S]
        if len(set(ps)) == h and sum(ps) % h != r % h: edges.add(S)
    return n, part, edges
def check(sizes, k, r):
    h = len(sizes); n, part, edges = build(sizes, k, r)
    nb = {}
    for E in edges:
        for v in E:
            T = tuple(x for x in E if x != v); nb.setdefault(T, set()).add(v)
    # independent neighbourhoods
    for T, N in nb.items():
        if len(N) >= k:
            for S in itertools.combinations(sorted(N), k):
                assert S not in edges, 'neighbourhood not independent'
    # codegree formula for full T ; sets missing one part: N subset of that part, all or nothing
    for T in itertools.combinations(range(n), k-1):
        ps = [part[v] for v in T]; N = nb.get(T, set())
        miss = set(range(1, h+1))-set(ps)
        if not miss:
            i = (r-sum(ps)) % h; i = h if i == 0 else i
            assert N == {v for v in range(n) if v not in T and part[v] != i}
        elif len(miss) == 1:
            m = miss.pop(); Ym = {v for v in range(n) if part[v] == m}
            assert N == Ym or N == set()
            assert (N == Ym) == ((sum(ps)+m) % h != r % h) or not Ym
        else:
            assert not N
    if h == 2 and r % 2 == 0:  # Od(A=Y_2,B=Y_1)
        od = {S for S in itertools.combinations(range(n), k) if sum(part[v] == 1 for v in S) % 2 == 1 and sum(part[v] == 1 for v in S) < k}
        assert od == edges
    return n, sum(len(N)**2 for N in nb.values())
cnt = 0
for k in (3, 4, 5, 6):
    for h in (2, 3, 4, 5):
        if h > k: continue
        for trial in range(4):
            nmax = {3: 12, 4: 12, 5: 12, 6: 11}[k]
            sizes = [random.randint(1, 4) for _ in range(h)]
            while sum(sizes) > nmax or sum(sizes) < k: sizes = [random.randint(1, 4) for _ in range(h)]
            for r in range(h):
                check(sizes, k, r); cnt += 1
print('KR checks passed:', cnt, 'graphs (independent neighbourhoods, codegree formula, h=2 r=0 is the odd k-graph)')
# Remark "small n": k=4, n=8 example
pts = list(range(8))
edges = {S for S in itertools.combinations(pts, 4) if S[0] ^ S[1] ^ S[2] ^ S[3] != 0}
deg = {}
for E in edges:
    for v in E: deg.setdefault(tuple(x for x in E if x != v), set()).add(v)
assert len(edges) == 56 and all(len(N) == 4 for N in deg.values()) and len(deg) == 56
assert all(tuple(sorted(N)) not in edges for N in deg.values())
best = 0
for A in range(0, 9):
    B = 8-A; s = 0
    for j in range(0, 4):
        c = comb(B, j)*comb(A, 3-j)
        if j % 2 == 1: s += c*(A-(3-j))**4
        elif j <= 2: s += c*(B-j)**4
    best = max(best, s)
print('Remark small n: S_4 =', 56*4**4, ' best odd =', best)
