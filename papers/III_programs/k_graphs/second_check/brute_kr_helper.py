# finite-n analogue of lib.kr_classes compared with brute force (tests the residue bookkeeping of lib.py)
import itertools
from math import comb
from lib import compositions
def formula_S(sizes, k, r, p):
    h = len(sizes); n = sum(sizes); S = 0
    for j in compositions(k-1, h):
        c = 1
        for ji, s in zip(j, sizes): c *= comb(s, ji)
        if c == 0: continue
        zeros = [i for i in range(h) if j[i] == 0]; sig = sum((i+1)*j[i] for i in range(h))
        if not zeros:
            i = (r-sig) % h; i = h if i == 0 else i
            S += c*(n-(k-1)-(sizes[i-1]-j[i-1]))**p
        elif len(zeros) == 1:
            m = zeros[0]+1
            if (sig+m) % h != r % h: S += c*sizes[m-1]**p
    return S
def brute_S(sizes, k, r, p):
    h = len(sizes); part = []
    for i, s in enumerate(sizes): part += [i+1]*s
    n = len(part); deg = {}
    for S in itertools.combinations(range(n), k):
        ps = [part[v] for v in S]
        if len(set(ps)) == h and sum(ps) % h != r % h:
            for v in S:
                T = tuple(x for x in S if x != v); deg[T] = deg.get(T, 0)+1
    return sum(d**p for d in deg.values())
def compare():
    c = 0
    for k, sizes in ((4, [3, 3, 3]), (5, [2, 3, 4]), (5, [3, 2, 2, 3]), (6, [3, 3, 3, 2]), (6, [2, 2, 2, 2, 3]), (4, [5, 6])):
        for r in range(len(sizes)):
            for p in (1, 2, 3):
                assert formula_S(sizes, k, r, p) == brute_S(sizes, k, r, p); c += 1
    print('finite-n class formula = brute force S_p in', c, 'cases')
