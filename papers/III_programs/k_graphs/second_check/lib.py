# Common functions, written from the text of Section 5 only.
from fractions import Fraction as Fr
from math import comb, factorial
from mpmath import iv, mp
iv.prec = 120
mp.prec = 200
def LO(x): return mp.make_mpf(x._mpi_[0])   # exact lower end as mpf
def HI(x): return mp.make_mpf(x._mpi_[1])   # exact upper end as mpf

def to_iv(x):
    if isinstance(x, Fr): return iv.mpf(x.numerator)/iv.mpf(x.denominator)
    return iv.mpf(x)
def ipow(x, p):          # interval power, x>=0 interval, p Fraction
    if HI(x) == 0: return iv.mpf(0)
    if p.denominator == 1: return x**int(p)
    if LO(x) <= 0:   # only the upper end is used
        return iv.mpf([0, HI(iv.mpf(HI(x))**to_iv(p))])
    return x**to_iv(p)

def ub_box(k, p, a1, a2, exact):
    """rigorous upper bound of (k-1)!F_{k,p}(a)=P_o a^p+P_e b^p on [a1,a2] (Fractions, box on one side of 1/2).
    exact=True: p integer, everything in Fractions."""
    E = k-1
    c1, c2 = 2*a1-1, 2*a2-1
    if E % 2 == 0:
        clo = Fr(0) if c1*c2 <= 0 else min(abs(c1), abs(c2))**E
        chi = max(abs(c1), abs(c2))**E
    else:
        clo, chi = c1**E, c2**E
    Po = (1-clo)/2                      # >= sup P_o >= 0
    Pe = (1+chi)/2 - ((1-a2)**E if k % 2 == 1 else 0)   # >= sup P_e >= 0
    if exact:
        return Po*a2**int(p) + Pe*(1-a1)**int(p)
    r = to_iv(Po)*ipow(to_iv(a2), p) + to_iv(Pe)*ipow(to_iv(1-a1), p)
    return HI(r)

def lam_upper(k, p, eps=Fr(1, 20000), exact=False, maxboxes=400000):
    """certified upper bound for (k-1)! lambda_{k,p}: max of ub_box over a subdivision of [0,1]; boxes are
    bisected until their bound is <= (best bound-from-below guess)+eps. Returns (upper bound, #boxes)."""
    def fval(a):  # float guess only, steers the subdivision, not part of the certificate
        a = float(a); b = 1-a
        Po = (1-(a-b)**(k-1))/2; Pe = (1+(a-b)**(k-1))/2-(b**(k-1) if k % 2 else 0)
        return Po*a**float(p)+Pe*b**float(p)
    L = max(fval(i/2000) for i in range(2001))
    stack = [(Fr(0), Fr(1, 2)), (Fr(1, 2), Fr(1))]
    best = 0; n = 0
    thr = L+float(eps)
    while stack:
        a1, a2 = stack.pop()
        u = ub_box(k, p, a1, a2, exact)
        if (float(u) if exact else u) <= thr:
            if u > best: best = u
            n += 1
            if n > maxboxes: raise RuntimeError('too many boxes')
        else:
            mid = (a1+a2)/2
            stack.append((a1, mid)); stack.append((mid, a2))
    return best, n

def compositions(n, h):
    if h == 1:
        yield (n,); return
    for i in range(n+1):
        for rest in compositions(n-i, h-1):
            yield (i,)+rest

def kr_classes(k, y):
    """y = list of part proportions (Fractions, sum 1), parts numbered 1..h.
    Returns for each r in 0..h-1: (W, Z) where W[i] = limiting proportion of (k-1)-sets that are full and whose
    neighbourhood misses part i (codegree -> (1-y_i) n), Z[m] = proportion of sets missing exactly part m whose
    neighbourhood is all of Y_m (codegree -> y_m n)."""
    h = len(y); out = []
    full = {}; one = {}
    for j in compositions(k-1, h):
        pr = Fr(factorial(k-1))
        for ji, yi in zip(j, y): pr = pr*yi**ji/factorial(ji)
        zeros = [i for i in range(h) if j[i] == 0]
        sig = sum((i+1)*j[i] for i in range(h))
        if not zeros:
            full[sig % h] = full.get(sig % h, 0)+pr
        elif len(zeros) == 1:
            m = zeros[0]+1
            one[(m, (sig+m) % h)] = one.get((m, (sig+m) % h), 0)+pr
    for r in range(h):
        W = {}
        for s, pr in full.items():
            i = (r-s) % h
            i = h if i == 0 else i
            W[i] = W.get(i, 0)+pr
        Z = {}
        for (m, s), pr in one.items():
            if s != r % h: Z[m] = Z.get(m, 0)+pr
        out.append((W, Z))
    return out

def kr_value(k, p, y, exact=False):
    """lower end of lim (k-1)! S_p(KR)/n^{k-1+p}, best r. returns (value, r)."""
    best = None
    for r, (W, Z) in enumerate(kr_classes(k, y)):
        if exact:
            v = sum(w*(1-y[i-1])**int(p) for i, w in W.items())+sum(z*y[m-1]**int(p) for m, z in Z.items())
        else:
            v = iv.mpf(0)
            for i, w in W.items(): v += to_iv(w)*ipow(to_iv(1-y[i-1]), p)
            for m, z in Z.items(): v += to_iv(z)*ipow(to_iv(y[m-1]), p)
            v = LO(v)
        if best is None or v > best[0]: best = (v, r)
    return best
