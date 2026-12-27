# Independent pass over saved strips: cells end to end from 1000 loA(P0) to 1000 hiA(P1), boxes rebuilt from the tree, every leaf checked again in integers.  usage: audit.py [P0_P1 ...]
import os, sys, json, glob
from strip import LO, HI, HERE
import exact as X
import gen2 as G
def audit(fn):
    P0, P1 = map(int, os.path.basename(fn)[:-5].split('_')); C = json.load(open(fn)); a = 1000 * LO[P0 - 100]; nl = 0; worst = None
    for c in C:
        assert (c['P0'], c['P1'], c['A0']) == (P0, P1, a) and c['A1'] > a, ('gap', a, c['A0']); a = c['A1']; q = c['parts']
        assert q[0]['part'][0] == 0 and q[-1]['part'][1] == 1025 and all(x['part'][1] == y['part'][0] for x, y in zip(q, q[1:])), 'parts'
        for p in q:
            con, ty, k = p['con'], p['ty'], c['k']; o = con[5] if len(con) > 5 else 0; assert 0 <= o <= 2 ** 20 and (P0 < 158 or (o == 0 and len(q) == 2)); L = {t: con[4][i] for i, t in enumerate(map(tuple, X.TYS))}
            assert 0 < k < 1000 and all(0 <= con[i] <= 2 ** 20 for i in range(3)) and 0 <= con[3] <= 2 ** 24 and (ty == 'S' or (con[0] >= 100000 and con[1] == con[2] == 0))
            for e in [(i, j, m, 5 - i - j - m) for i in range(6) for j in range(6 - i) for m in range(6 - i - j)]:
                if e[2] + e[3] and e[1] + e[3]: assert sum(e[i] * L[tuple(e[j] - (i == j) for j in range(4))][i] for i in range(4) if e[i]) + 5 * o >= 0, 'edge'
            st = [(p['tree'], [c['A0'], c['A1'], *p['part'], 0, 1025])]
            while st:
                t, b = st.pop()
                if 'cod' not in t:
                    i, m = t['split'], t['at']; assert b[2 * i] < m < b[2 * i + 1]; l, r = list(b), list(b); l[2 * i + 1] = m; r[2 * i] = m; st += [(t['l'], l), (t['r'], r)]; continue
                nl += 1; A0, A1, z0, z1, v0, v1 = b; assert G.leafdata(ty, P0, P1, c['c'], A0, A1)['E'] == t['data']['E'], 'data'; assert G.nat(t['data']), 'sign or size'; aa = [A0, A1]; bb = [X.M - x for x in aa]; E = t['data']['E']
                for e in (0, 1):
                    Mt = X.mstage(con, ty, k, aa, bb, E[e], (E[0]['r1'], E[0]['r2']), t['cod'][e], (z0, z1), (v0, v1)); R = X.final(con, ty, k, aa, bb, E[e], Mt, (z0, z1), (v0, v1)); assert min(R.ravel()) >= 0, 'final'
    return P0, P1, len(C), nl, a, 1000 * HI[P1 - 100]
if __name__ == '__main__':
    for n in sys.argv[1:] or sorted(os.path.basename(f)[:-5] for f in glob.glob(HERE + '/cells/*.json')):
        P0, P1, nc, nl, a, end = audit(HERE + '/cells/%s.json' % n); print('%d-%d %s: %d cells, %d leaves, a from %d to %d of %d' % (P0, P1, 'COMPLETE' if a == end else 'incomplete', nc, nl, 1000 * LO[P0 - 100], a, end), flush=True)
