# Driver: all cells of one strip P0 <= 100 p <= P1, loA(P0) <= a < hiA(P1), with the exact check of gen2.py.  usage: strip.py P0 P1 [seconds]
# The state is saved after each cell in cells/<P0>_<P1>.json, so a run can be stopped and started again.
import os
for v in ('OMP_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'NUMBA_NUM_THREADS'): os.environ[v] = '1'
import re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
S = open(os.path.join(HERE, '../../PowersFive/Easy/Defs.lean')).read()
tabl = lambda n: [int(x) for x in re.search(r'def %s : List ℕ :=\s*\[(.*?)\]' % n, S, re.S).group(1).replace('\n', ' ').split(',')]
LO, HI = tabl('loN'), tabl('hiN')
def run(P0, P1, limit):
    from gen2 import cell2, leaves, alp, time, json
    t0 = time.time(); fn = os.path.join(HERE, 'cells/%d_%d.json' % (P0, P1)); out = json.load(open(fn)) if os.path.exists(fn) else []; a = out[-1]['A1'] if out else 1000 * LO[P0 - 100]; end = 1000 * HI[P1 - 100]; al0 = float(alp(P0 / 100)) * 1e6
    W = [60000, 45000, 30000, 20000, 15000, 10000, 7000, 5000, 3000, 2000]; wi = 0; tl = .3
    while a < end:
        got = None
        for i in range(max(wi - 1, 0), len(W)):
            a1 = min(a + W[i], end); order = ('ES', 'SE') if a1 > al0 - 50000 else ('S', 'S')
            for t in ([tl] + [x for x in (.3, .36, .24) if x != tl]) if P0 >= 158 or i < 6 else [.33, .3, .36, .27, .24, .39, .21, .18]:
                try: got = cell2(P0, P1, a, a1, t, order, maxn=12 if P0 >= 158 else 24, minv=1.2e-3 if P0 >= 158 else 5e-4)
                except Exception as ex: print('  error', a, a1, t, repr(ex)[:80], flush=True)
                if got: break
            if got: break
        if not got: print('%d-%d STUCK at a = %d' % (P0, P1, a), flush=True); return
        wi = i; tl = t; out.append(got); json.dump(out, open(fn, 'w')); n = [len(leaves(q['tree'])) for q in got['parts']]
        print('%d-%d a [%d, %d) t %.2f %s leaves %s total %d %.0fs' % (P0, P1, a, a1, t, ' '.join('%s %.4f' % (q['ty'], q['slack']) for q in got['parts']), n, sum(len(leaves(q['tree'])) for c in out for q in c['parts']), time.time() - t0), flush=True); a = a1
        if time.time() - t0 > limit: print('%d-%d PAUSED at a = %d of %d' % (P0, P1, a, end), flush=True); return
    print('%d-%d DONE %d cells %d leaves' % (P0, P1, len(out), sum(len(leaves(q['tree'])) for c in out for q in c['parts'])), flush=True)
def run2(P0, P1, limit):
    """P0 < 158: additional row (1,1,1,1), adaptive parts in ze"""
    from gen2 import cell3, leaves, alp, time, json
    t0 = time.time(); fn = os.path.join(HERE, 'cells/%d_%d.json' % (P0, P1)); out = json.load(open(fn)) if os.path.exists(fn) else []; a = out[-1]['A1'] if out else 1000 * LO[P0 - 100]; end = 1000 * HI[P1 - 100]; al0 = float(alp(P0 / 100)) * 1e6; nl = lambda c: sum(len(leaves(q['tree'])) for q in c['parts'])
    W = [60000, 45000, 30000, 20000, 15000, 10000, 7000, 5000, 3000, 2000, 1000]; wi = 2; tl = .36
    while a < end:
        got = None
        for i in range(max(wi - 1, 0), len(W)):
            a1 = min(a + W[i], end); order = ('ES', 'SE') if a1 > al0 - 40000 else ('S', 'S'); ts = [tl] + [x for x in (.36, .3, .24, .42, .33, .27, .2) if x != tl]
            for t in ts[:3 if i < 5 else 7]:
                try: got = cell3(P0, P1, a, a1, t, order, maxn=16)
                except Exception as ex: print('  error', a, a1, t, repr(ex)[:80], flush=True)
                if got: break
            if got: break
        if not got: print('%d-%d STUCK at a = %d' % (P0, P1, a), flush=True); return
        wi = i; tl = t; out.append(got); json.dump(out, open(fn, 'w'))
        print('%d-%d a [%d, %d) t %.2f %s total %d %.0fs' % (P0, P1, a, a1, t, ' '.join('%s[%d]%.4f:%d' % (q['ty'], q['part'][0], q['slack'], len(leaves(q['tree']))) for q in got['parts']), sum(map(nl, out)), time.time() - t0), flush=True); a = a1
        if time.time() - t0 > limit: print('%d-%d PAUSED at a = %d of %d' % (P0, P1, a, end), flush=True); return
    print('%d-%d DONE %d cells %d leaves' % (P0, P1, len(out), sum(map(nl, out))), flush=True)
if __name__ == '__main__': (run if int(sys.argv[1]) >= 158 else run2)(int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]) if len(sys.argv) > 3 else 500)
