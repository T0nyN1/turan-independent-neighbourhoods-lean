# Far cells of a block: q0 q1 (thousandths, q1 inclusive end + 1), a from lo to alpha(q0) - dl and from alpha(q1) + dr to hi.  usage: lowfar.py q0 q1 [L|R]
import sys, lowrun as L; from strip import LO, HI
q0, q1 = int(sys.argv[1]), int(sys.argv[2]); side = sys.argv[3] if len(sys.argv) > 3 else 'LR'; al = lambda q: float(L.C.leafx.LD(1 + q / 1000)[2]) * 1000; dl = float(sys.argv[4]) if len(sys.argv) > 4 else 20; dr = float(sys.argv[5]) if len(sys.argv) > 5 else 12
def chain(a, end, w):
    tot = 0
    while a < end:
        a1 = min(end, a + w); a1 = end if end - a1 < 3 else a1
        while True:
            c = L.cell(q0, q1, a, a1, tmax=90 if a1 - a > 5 else 150)
            if c: break
            w = (a1 - a) // 2; a1 = a + w
            if w < 1: print('STUCK', q0, q1, a, flush=True); return
        tot += c['leaves']; print('cell', q0, q1, a, a1, 'leaves', c['leaves'], c['ts'], c['ds'], 'total', tot, flush=True); a = a1; w = min(int(w * 1.6) + 1, 40) if c['leaves'] < 20 else max(int(w * .7), 3) if c['leaves'] > 45 else w
    print('CHAIN DONE', q0, q1, 'to', end, 'leaves', tot, flush=True)
if 'L' in side: chain(int(sys.argv[6]) if len(sys.argv) > 6 else LO[q0 // 10], int(al(q0) - dl), 7 if len(sys.argv) > 6 else 10)
L.last[:] = []
if 'R' in side: chain(int(al(q1) + dr) + 1, HI[(q1 - 1 + 9) // 10], 15)
