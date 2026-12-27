# The band around alpha_p with exact equality (type E), cells in the format of PowersFive/High/Two.lean.  usage: band.py P0 P1 [P0 P1 ...] (hundredths); saved in band/<P0>_<P1>.json
import os, sys, json, time
for v in ('OMP_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'): os.environ[v] = '1'
from gen4 import *
from audit4 import audit_cell
HERE = os.path.dirname(os.path.abspath(__file__)); os.makedirs(HERE + '/band', exist_ok=True)
from plan4 import band_ends as ends
def run(P0, P1, aL=None, aU=None):
    gen2.NEWE = P0 < 108; gen2._cache.clear()
    fn = HERE + '/band/%d_%d.json' % (P0, P1); q = (P0 + P1) / 200 - 1; e = ends(P0, P1); aL, aU = 1000 * (aL or e[0]), 1000 * (aU or e[1]); out = json.load(open(fn)) if os.path.exists(fn) else []; a = out[-1]['A1'] if out else aL; w = 4000 if P0 >= 108 else 3000 if P0 > 105 else 2000; d = 12000 + int(25000 * q); good = []; T0 = time.time()
    while a < aU:
        got = None; w0 = w
        while w >= 1000 and not got:
            a1 = min(a + w, aU); a1 = aU if aU - a1 < 1000 else a1; C = [((.28, t), (e,)) for t, e in ((.05, d), (.05, d * 11 // 10), (.07, d), (.07, d * 11 // 10), (.035, d), (.1, d), (.13, d))]; C = ([((.15,), ()), ((.2,), ())] if q > .14 else []) + C; C = [((.28, .03), (d,)), ((.28, .04), (d,))] * (P0 < 109) + C; C = good[:2] + [x for x in C if x not in good[:2]]
            for ts, ds in C:
                t0 = time.time(); LOG.clear(); c = cellN(P0, P1, a, a1, ts, ds, maxn=16, last='ES' if len(ts) == 1 else 'E'); print('   try %d-%d [%d,%d)' % (P0, P1, a, a1), ts, ds, total(c) if c else 'fail %s' % LOG[-1:], '%.0fs' % (time.time() - t0), flush=True)
                if c: got = c; good = [(ts, ds)] + [x for x in good if x != (ts, ds)]; break
            if not got: w = (w // 2 + 499) // 1000 * 1000
        if not got: print('band %d-%d STUCK at %d' % (P0, P1, a), flush=True); return
        audit_cell(got); out.append(got); json.dump(out, open(fn, 'w')); print('band %d-%d [%d,%d) %d leaves: %s' % (P0, P1, a, a1, total(got), show(got)), flush=True); a = a1; w = min(w + 1000, 8000)
    print('BAND DONE %d-%d from %d to %d: %d cells, %d leaves, %.0fs' % (P0, P1, out[0]['A0'], out[-1]['A1'], len(out), sum(map(total, out)), time.time() - T0), flush=True)
if __name__ == '__main__':
    v = list(map(int, sys.argv[1:]))
    for P0, P1 in zip(v[::2], v[1::2]): run(P0, P1)
