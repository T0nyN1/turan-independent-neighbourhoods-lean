# Independent pass over saved chain cells (Two.lean): end to end in a, parts end to end in ze, trees rebuilt, all conditions in integers.  audit_cells(C, P0, P1) -> (leaves, last a)
import exact as X, gen2 as G
from gen4 import con_ok, exact_leaf
def audit_cell(c):
    G.NEWE = c['P0'] < 108; P0, P1, A0, A1, ks, ds, S = c['P0'], c['P1'], c['A0'], c['A1'], c['ks'], c['ds'], c['sel']; nl = 0
    assert len(ks) == len(S) == len(ds) + 1 and all(0 < k < 1000 for k in ks) and 101 <= P0 < P1 <= 511 and 500000 < A0 < A1 <= 1000000
    for n, s in enumerate(S):
        k = ks[n]; f = (list(ds) + [0])[n]; H = (ks[n - 1], ds[n - 1]) if n else None; assert s[0]['part'][0] == 0 and s[-1]['part'][1] == 1025 and all(x['part'][1] == y['part'][0] for x, y in zip(s, s[1:])), 'parts'
        for p in s:
            assert con_ok(p['con'], p['ty'], p['W'], H[0] if H else 0) and (H or not any(p['W'])), 'constants'; st = [(p['tree'], [A0, A1, *p['part'], 0, 1025])]
            while st:
                t, b = st.pop(); a0, a1, z0, z1, v0, v1 = b
                if 'box' not in t:
                    i, m = t['split'], t['at']; assert b[2 * i] < m < b[2 * i + 1]; l, r = list(b), list(b); l[2 * i + 1] = m; r[2 * i] = m; st += [(t['l'], l), (t['r'], r)]; continue
                if 'skip' in t:       # no position of the box belongs to this selection
                    near = H and 1024 * 1024 * k * (1000 - H[0]) * H[1] < z0 * (10 ** 6 - a1) * max(1024 * k * (1000 - H[0]) - H[0] * v1 * (1000 - k), 0); far = z1 * (1024 * k + v1 * (1000 - k)) * (10 ** 6 - a0) < 1024 * 1024 * k * f; assert near or far, 'skip'; continue
                nl += 1; assert G.leafdata(p['ty'], P0, P1, c['c'], a0, a1)['E'] == t['data']['E'] and G.nat(t['data']), 'data'
                assert exact_leaf(p['ty'], p['con'], k, [a0, a1], t['data'], t['cod'], (z0, z1), (v0, v1), H, p['W']), 'final'
    return nl
