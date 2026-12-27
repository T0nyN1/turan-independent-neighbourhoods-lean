# Type S cells in the format of PowersFive/Low/Cell.lean.  cell(q0, q1, a0, a1): boxes in thousandths; result saved in low/<q0>_<q1>_<a0>_<a1>.json with the Lean terms.
import os, sys, json, time
os.environ['OMP_NUM_THREADS'] = '1'
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE]
import lowgen as C
def attempt(q0, q1, a0, a1, ts, ds, tmax, thr=1.5e-6):
    """one or two slopes (parameters t), d in thousandths; None or the record"""
    r = (1000 - a0) / a0; ks = [int(round((r + (1 - r) * t) * 1000)) for t in ts]; tg = C.target(q0, q1); T0 = time.time(); out = []
    if min(ks) * a0 < 1000 * (1000 - a0) or max(ks) > 1000 or any(x <= y for x, y in zip(ks, ks[1:])): return None
    for i in range(len(ks))[::-1]:
        E = (ks[i], ks[i - 1] if i else 0, ds[i - 1] if i else 1000, ds[i] if i < len(ds) else 0, True); t1 = C.cd(2048000, ks[i]); b = (q0, q1, a0, a1, 0, 1024, 2048, t1)
        G = C.Grow(E, tmax=tmax - (time.time() - T0), thr=thr); G.n = 0; t = G.grow(b, tg)
        if not C.full(t): return None
        out.append(dict(E=list(E), t1=t1, leaves=G.n, tree=C.lean(t), least=min(G.val or [0])))
    return dict(q0=q0, q1=q1, a0=a0, a1=a1, ts=list(ts), ds=list(ds), tg=C.tgl(tg), sel=out[::-1], leaves=sum(o['leaves'] for o in out), time=round(time.time() - T0))
ones_ = lambda one: [((one,), ()), ((one + .05,), ()), ((one - .04,), ())]
def guess(q, a, al):
    """candidates (ts, ds), best first"""
    if a <= al: a = a - .15 * (q - .1); al = al - .15 * (q - .1)
    one = float(__import__('numpy').interp(a, (.55, .565, .58, .595, .61, .63), (.6, .43, .33, .29, .25, .16))); d = 15 + 25 * q
    if a > al: return [((x,), ()) for x in (.1, .16, .06, .22)]
    two = [((.36, .16), (d,)), ((.36, .11), (d,)), ((.3, .09), (d - 3,)), ((.42, .2), (d + 4,)), ((.3, .14), (d - 3,)), ((.45, .26), (d + 6,)), ((.3, .06), (d - 3,)), ((.36, .19), (d + 8,))]
    mid = [((.32, .26), (26,)), ((.38, .22), (34,)), ((.45, .22), (36,)), ((.45, .26), (36,)), ((.32, .22), (26,)), ((.38, .18), (30,)), ((.36, .16), (d,))]
    if .588 <= a < .614: return (mid if a < .6 else mid[1:]) + ones_(one)[:1]
    if a > al - .03: two = [((.28, .09), (d - 3,)), ((.32, .12), (d - 2,)), ((.28, .06), (d - 3,)), ((.36, .16), (d,))]
    ones = [((one,), ()), ((one + .05,), ()), ((one - .04,), ())]
    if a < .588: return two[:1] + ones_(one)[:1] + [((.28,), ()), ((.32, .26), (26,)), ((.3, .09), (d - 3,)), ((one, .3), (10,))] + ones_(one)[1:]
    return ones + two if a < .6 else two if a > .61 else two[:2] + ones + two[2:]
last = []
def cell(q0, q1, a0, a1, tmax=90, good=45, tries=8, log=print):
    fn = HERE + '/low/%d_%d_%d_%d.json' % (q0, q1, a0, a1)
    if os.path.exists(fn): return json.load(open(fn))
    q, a = (q0 + q1) / 2000, (a0 + a1) / 2000; al = float(C.leafx.LD(1 + q)[2]); best = None; g = guess(q, a, al); g = [x for x in last if (len(x[0]) == 1) == (a > al or a < .588 + .15 * (q - .1))][:2] + g; seen = []
    for ts, ds in g:
        ds = tuple(int(round(x)) for x in ds); key = (tuple(round(x, 3) for x in ts), ds)
        if key in seen: continue
        seen.append(key); t0 = time.time(); r = attempt(q0, q1, a0, a1, ts, ds, tmax if best is None else min(tmax, 1.2 * best['time'] + 5))
        log('  try', (q0, q1, a0, a1), key, r and r['leaves'], '%.0fs' % (time.time() - t0), flush=True)
        if r and (best is None or r['leaves'] < best['leaves']): best = r; last[:] = [(ts, ds)] + [x for x in last if x != (ts, ds)][:3]
        if best and best['leaves'] <= good or len(seen) >= tries: break
    if best: json.dump(best, open(fn, 'w'))
    return best
from leancell import lean_cell
if __name__ == '__main__':
    q0, q1, a0, a1 = map(int, sys.argv[1:5]); c = cell(q0, q1, a0, a1); print(c and (c['leaves'], c['ts'], c['ds'], c['time']))
