#!/usr/bin/env python
"""
Independent rigorous check of Theorem 3.3 (ii):
  (k,p) is admissible with margin eta = 1/1000 for all real p >= p_k,
  p_4 = 3.89, p_5 = 5.11, p_6 = 6.62, p_7 = 8.17, p_8 = 9.73.

Usage:
  python check_adm.py            proves the five cases, prints PASS
  python check_adm.py controls   negative controls and comparison with
                                 60-digit decimal arithmetic

ARITHMETIC.  Every certified number is an interval [lo, hi] whose end points
are integers scaled by 2^-NB (dyadic rationals, exact Python integers).
+,-,*,/ and integer powers are rounded outwards with floor/ceil integer
division.  A real power x^p (0 <= x <= 1, p > 0 rational) is enclosed with
integer square roots only:  for integers e, x^(e/2^MB) = (x^(1/2^MB))^e, the
2^MB-th root is MB nested square roots (math.isqrt, rounded down or up) and
the e-th power is binary powering (rounded down or up).  Since x <= 1 the
function p -> x^p is nonincreasing, so
     x_lo^(ceil(p 2^MB)/2^MB)  <=  x^p  <=  x_hi^(floor(p 2^MB)/2^MB).
No floating point number enters a certified inequality; floats only choose
the points (a0, xi, a*) at which something is then certified.

NOTATION (all quantities multiplied by (k-1)!),  b = 1-a:
  u(a,p) = a^(k-1) min(a,b)^p + (1-a^(k-1)) a^p            = (k-1)! U_{k,p}(a)
  f(a,p) = Po(a) a^p + Pe(a) b^p                           = (k-1)! F_{k,p}(a)
  L(p)   = max_a f(a,p)                                    = (k-1)! lambda_{k,p}
  theta(a,p,xi) = max(theta1, theta2, theta3)              (eq. k:theta)

REDUCTION (each step uses only the definitions):
 (R1) u, f are nonincreasing in p (bases in [0,1], coefficients >= 0);
      L(p) >= f(a0,p) for any a0.
 (R2) [a near 1]  If (B) holds at (a*,P) with xi*, it holds with the same xi*
      for all a in [a*,1), p >= P   (each theta_i is nonincreasing in a, p and
      the constraints on xi only get weaker when a grows).
 (R3) [a <= 1/2]  u(a,p) = a^p <= 2^-p.
 (R4) [box a in [a1,a2], 1/2 <= a1, p in [P,P']]
      (A) holds on the box if  sup_box u(.,P) <= (1-eta) f(a0,P').
      (C) holds on the box if for some xi with 1-a1 < xi < 2a1-1 and
      kbar = max(0, 1-1/thetabar), thetabar >= theta(a1,P,xi):
         (1-kbar) sup_box f(.,P) + kbar sup_box u(.,P) <= (1-eta) f(a0,P').
 (R5) [tail p >= P]  for a <= a2 <= a0:  u(a,p)/a0^p and f(a,p)/a0^p are
      nonincreasing in p, and L(p) >= Po(a0) a0^p.  So if the inequalities of
      (R3),(R4) hold at p = P with right side (1-eta) Po(a0) a0^P, then (A)
      resp. (C) holds for all p >= P.
"""
import sys, math, time
from fractions import Fraction as Fr

NB = 128                    # fractional bits of the fixed point numbers
ONE = 1 << NB
MB = 32                     # exponents p are enclosed by multiples of 2^-MB
ETA = Fr(1, 1000)
PK = {4: Fr(389, 100), 5: Fr(511, 100), 6: Fr(662, 100), 7: Fr(817, 100), 8: Fr(973, 100)}
# start of the tail argument (R5); any value for which the run succeeds is fine
PTAIL = {4: Fr(8), 5: Fr(10), 6: Fr(13), 7: Fr(16), 8: Fr(19)}

# ----------------------------------------------------------------------------
# rigorous fixed point interval arithmetic
# ----------------------------------------------------------------------------
def _mdn(x, y):            # floor(x*y / 2^NB)   (Python >> is floor)
    return (x * y) >> NB
def _mup(x, y):            # ceil(x*y / 2^NB)
    return -((-(x * y)) >> NB)
def _ddn(x, y):            # floor(x / y * 2^NB), y > 0
    return (x << NB) // y
def _dup(x, y):
    return -((-(x << NB)) // y)

class I:
    """closed interval [lo, hi] * 2^-NB"""
    __slots__ = ("lo", "hi")
    def __init__(self, lo, hi):
        assert lo <= hi
        self.lo = lo; self.hi = hi
    @staticmethod
    def fr(q):
        q = Fr(q)
        return I((q.numerator << NB) // q.denominator, -((-q.numerator << NB) // q.denominator))
    @staticmethod
    def box(q1, q2):
        q1 = Fr(q1); q2 = Fr(q2)
        return I((q1.numerator << NB) // q1.denominator, -((-q2.numerator << NB) // q2.denominator))
    def __add__(s, o):
        o = _I(o); return I(s.lo + o.lo, s.hi + o.hi)
    __radd__ = __add__
    def __neg__(s): return I(-s.hi, -s.lo)
    def __sub__(s, o):
        o = _I(o); return I(s.lo - o.hi, s.hi - o.lo)
    def __rsub__(s, o): return _I(o) - s
    def __mul__(s, o):
        o = _I(o)
        c = (s.lo * o.lo, s.lo * o.hi, s.hi * o.lo, s.hi * o.hi)
        return I(min(c) >> NB, -((-max(c)) >> NB))
    __rmul__ = __mul__
    def __truediv__(s, o):
        o = _I(o)
        assert o.lo > 0, "division by an interval that is not positive"
        lo = _ddn(s.lo, o.hi) if s.lo >= 0 else _ddn(s.lo, o.lo)
        hi = _dup(s.hi, o.lo) if s.hi >= 0 else _dup(s.hi, o.hi)
        return I(lo, hi)
    def __rtruediv__(s, o): return _I(o) / s
    def ipow(s, n):
        """integer power n >= 0, any signs"""
        if n == 0: return I(ONE, ONE)
        if s.lo >= 0:
            return I(_ipw(s.lo, n, False), _ipw(s.hi, n, True))
        if s.hi <= 0:
            r = I(_ipw(-s.hi, n, False), _ipw(-s.lo, n, True))
            return r if n % 2 == 0 else -r
        if n % 2 == 0:
            return I(0, _ipw(max(-s.lo, s.hi), n, True))
        return I(-_ipw(-s.lo, n, True), _ipw(s.hi, n, True))

def _I(x):
    return x if isinstance(x, I) else I.fr(x)

def _ipw(x, n, up):
    """x^n for a fixed point x >= 0, rounded down (up=False) or up"""
    m = _mup if up else _mdn
    r = ONE
    while n:
        if n & 1: r = m(r, x)
        n >>= 1
        if n: x = m(x, x)
    return r

def _rpw(x, e, up):
    """x^(e/2^MB) for fixed point 0 <= x <= ONE and integer e > 0, rounded down/up"""
    if x == 0: return 0
    for _ in range(MB):
        t = x << NB
        s = math.isqrt(t)
        if up and s * s != t: s += 1
        x = s
    return _ipw(x, e, up)

def rpow(x, p):
    """enclosure of {t^p : t in x} for 0 <= x <= 1 and a rational p > 0"""
    assert 0 <= x.lo and x.hi <= ONE and p > 0
    p = Fr(p)
    e_dn = (p.numerator << MB) // p.denominator
    e_up = -((-p.numerator << MB) // p.denominator)
    assert e_dn > 0
    return I(_rpw(x.lo, e_up, False), _rpw(x.hi, e_dn, True))

# ----------------------------------------------------------------------------
# the functions of the paper (times (k-1)!), rigorous versions
# ----------------------------------------------------------------------------
def Po(k, A):
    return (1 - (2 * A - 1).ipow(k - 1)) * Fr(1, 2)

def Pe(k, A):
    r = (1 + (2 * A - 1).ipow(k - 1)) * Fr(1, 2)
    if k % 2 == 1: r = r - (1 - A).ipow(k - 1)
    return r

def f_iv(k, A, p, ap=None, bp=None):
    if ap is None: ap = rpow(A, p)
    if bp is None: bp = rpow(1 - A, p)
    return Po(k, A) * ap + Pe(k, A) * bp

def u_iv(k, A, p, ap=None, bp=None):
    """valid for A >= 1/2 (then min(a,b) = b)"""
    assert 2 * A.lo >= ONE
    if ap is None: ap = rpow(A, p)
    if bp is None: bp = rpow(1 - A, p)
    ak = A.ipow(k - 1)
    return ak * bp + (1 - ak) * ap

def thetas_iv(k, a, p, xi):
    """enclosures of theta1, theta2, theta3 at the point (a, p, xi);
    the caller has checked 1/2 < a < 1 and 1-a < xi < 2a-1 exactly"""
    A = I.fr(a); X = I.fr(xi); B = 1 - A
    Q = (1 - (2 * A - 1).ipow(k - 2)) * Fr(1, 2)
    t1 = Q / (X.ipow(k - 2) * (1 - rpow((1 - X) / A, p)))
    t2 = (k - 2) * B / (2 * (A - B)) / (1 - rpow((X + B) / A, p))
    t3 = k * (B / A).ipow(k - 1) if k % 2 == 1 else I(0, 0)
    return t1, t2, t3

def kappa_up(theta_hi):
    """upper bound of max(0, 1 - 1/theta) given an upper bound of theta"""
    if theta_hi <= ONE: return 0
    return (1 - 1 / I(theta_hi, theta_hi)).hi

# ----------------------------------------------------------------------------
# floating point helpers: only propose points, never decide anything
# ----------------------------------------------------------------------------
def f_fl(k, a, p):
    b = 1 - a; d = (a - b) ** (k - 1)
    pe = (1 + d) / 2 - (b ** (k - 1) if k % 2 else 0.0)
    return (1 - d) / 2 * a ** p + pe * b ** p

def u_fl(k, a, p):
    b = 1 - a
    return a ** (k - 1) * min(a, b) ** p + (1 - a ** (k - 1)) * a ** p

def th_fl(k, a, p, xi):
    b = 1 - a
    t1 = (1 - (a - b) ** (k - 2)) / 2 / (xi ** (k - 2) * (1 - ((1 - xi) / a) ** p))
    t2 = (k - 2) * b / (2 * (a - b)) / (1 - ((xi + b) / a) ** p)
    t3 = k * (b / a) ** (k - 1) if k % 2 else 0.0
    return t1, t2, t3

def best_xi(k, a, p, inset=1e-9):
    """approximately minimises theta over xi in (b, a-b): theta1 decreases and
    theta2 increases in xi, so take their crossing"""
    lo = 1 - a + inset; hi = 2 * a - 1 - inset
    if not lo < hi: return None
    g = lambda x: th_fl(k, a, p, x)[0] - th_fl(k, a, p, x)[1]
    if g(lo) <= 0: return lo
    if g(hi) >= 0: return hi
    for _ in range(60):
        m = (lo + hi) / 2
        if g(m) > 0: lo = m
        else: hi = m
    return (lo + hi) / 2

def argmax_fl(fun, lo=0.5, hi=1.0):
    n = 400
    for _ in range(6):
        xs = [lo + (hi - lo) * i / n for i in range(n + 1)]
        i = max(range(n + 1), key=lambda j: fun(xs[j]))
        lo, hi = xs[max(i - 1, 0)], xs[min(i + 1, n)]
    return (lo + hi) / 2

def rat(x, bits=40):
    return Fr(round(x * (1 << bits)), 1 << bits)

def astar_fl(k, p, eta):
    """approximate smallest a at which (B) can be certified"""
    def ok(a):
        lo = 1 - a + eta + 1e-9; hi = 2 * a - 1 - eta - 1e-9
        if not lo < hi: return False
        x = best_xi(k, a, p)
        x = min(max(x, lo), hi)
        return max(th_fl(k, a, p, x)) <= 1 - eta - 1e-9
    lo, hi = 0.667, 1 - 1e-6
    if not ok(hi): return None
    for _ in range(50):
        m = (lo + hi) / 2
        if ok(m): hi = m
        else: lo = m
    return hi + 1e-8

# ----------------------------------------------------------------------------
# certified building blocks
# ----------------------------------------------------------------------------
def certify_B(k, p, eta=ETA):
    """returns (a*, xi*) such that (B) with margin eta is CERTIFIED at (a*, p)
    with xi = xi*, or None"""
    af = astar_fl(k, p, float(eta))
    if af is None: return None
    a = rat(af); b = 1 - a
    x = best_xi(k, af, float(p))
    x = min(max(x, 1 - af + float(eta) + 1e-9), 2 * af - 1 - float(eta) - 1e-9)
    xi = rat(x)
    if not (Fr(1, 2) < a < 1 and b < xi < a - b and b + eta <= xi <= a - b - eta): return None
    t1, t2, t3 = thetas_iv(k, a, p, xi)
    if max(t1.hi, t2.hi, t3.hi) <= I.fr(1 - eta).lo:
        return a, xi
    return None

_rhs_cache = {}
def rhs_slab(k, p2, eta=ETA):
    """lower bound of (1-eta) L(p) valid for all p <= p2:  (1-eta) f(a0, p2)"""
    key = (k, p2, eta)
    if key not in _rhs_cache:
        a0 = rat(argmax_fl(lambda a: f_fl(k, a, float(p2))))
        _rhs_cache[key] = (I.fr(1 - eta) * f_iv(k, I.fr(a0), p2)).lo
    return _rhs_cache[key]

def rhs_tail(k, P, eta=ETA):
    """(a0, lower bound of (1-eta) Po(a0) a0^P)"""
    a0 = rat(argmax_fl(lambda a: (1 - (2 * a - 1) ** (k - 1)) / 2 * a ** float(P)))
    A0 = I.fr(a0)
    return a0, (I.fr(1 - eta) * Po(k, A0) * rpow(A0, P)).lo

def check_box(k, a1, a2, P, rhs):
    """a in [a1,a2] with a1 >= 1/2.  All left sides are evaluated at the
    exponent P.  Returns 'A' if sup u <= rhs, 'C' if the bound of (R4) <= rhs,
    else None."""
    A = I.box(a1, a2)
    ap = rpow(A, P); bp = rpow(1 - A, P)
    u = u_iv(k, A, P, ap, bp)
    if u.hi <= rhs: return 'A'
    if 3 * a1 <= 2: return None
    x = best_xi(k, float(a1), float(P))
    if x is None: return None
    xi = rat(x)
    if not (1 - a1 < xi < 2 * a1 - 1): return None            # exact test
    t1, t2, t3 = thetas_iv(k, a1, P, xi)
    kap = kappa_up(max(t1.hi, t2.hi, t3.hi))
    f = f_iv(k, A, P, ap, bp)
    K = I(kap, kap)
    lhs = (1 - K) * I(f.hi, f.hi) + K * I(u.hi, u.hi)
    if kap < ONE and f.hi >= 0 and lhs.hi <= rhs: return 'C'
    return None

class Stats:
    def __init__(s): s.A = 0; s.C = 0; s.minda = Fr(1); s.mindp = Fr(1000); s.boxes = 0

def cover_region(k, alo, ahi, P1, P2, st, eta=ETA, min_da=Fr(1, 1 << 44), max_boxes=10**7):
    """certify (A) or (C) at every (a,p) in [alo,ahi] x [P1,P2]; True/False"""
    stack = [(alo, ahi, P1, P2)]
    while stack:
        a1, a2, p1, p2 = stack.pop()
        st.boxes += 1
        if st.boxes > max_boxes: return False
        r = check_box(k, a1, a2, p1, rhs_slab(k, p2, eta))
        if r:
            if r == 'A': st.A += 1
            else: st.C += 1
            st.minda = min(st.minda, a2 - a1); st.mindp = min(st.mindp, p2 - p1)
            continue
        # which side to bisect: if the box closes for the single value p = p1, bisect p
        if p2 > p1 and check_box(k, a1, a2, p1, rhs_slab(k, p1, eta)):
            pm = (p1 + p2) / 2
            stack.append((a1, a2, pm, p2)); stack.append((a1, a2, p1, pm))
        else:
            if a2 - a1 < min_da: return False
            am = (a1 + a2) / 2
            stack.append((am, a2, p1, p2)); stack.append((a1, am, p1, p2))
    return True

def cover_half(k, P1, P2, eta=ETA):
    """certify 2^-p <= (1-eta) L(p) for all p in [P1,P2]  ((A) for a <= 1/2)"""
    stack = [(P1, P2)]; n = 0
    half = I.fr(Fr(1, 2))
    while stack:
        p1, p2 = stack.pop(); n += 1
        if rpow(half, p1).hi <= rhs_slab(k, p2, eta): continue
        if p2 - p1 < Fr(1, 1 << 30): return False
        pm = (p1 + p2) / 2
        stack.append((pm, p2)); stack.append((p1, pm))
    return True

def cover_tail(k, P, astar, st, eta=ETA):
    """(R5): certify (A)/(C) for all a in (0, a*] and all p >= P"""
    a0, rhs = rhs_tail(k, P, eta)
    if not astar < a0 < 1: return False, a0
    if not rpow(I.fr(Fr(1, 2)), P).hi <= rhs: return False, a0       # a <= 1/2
    stack = [(Fr(1, 2), astar)]
    while stack:
        a1, a2 = stack.pop(); st.boxes += 1
        r = check_box(k, a1, a2, P, rhs)
        if r:
            if r == 'A': st.A += 1
            else: st.C += 1
            st.minda = min(st.minda, a2 - a1)
            continue
        if a2 - a1 < Fr(1, 1 << 44): return False, a0
        am = (a1 + a2) / 2
        stack.append((am, a2)); stack.append((a1, am))
    return True, a0

def slabs(p0, p1):
    """outer slabs: widths 0.01, 0.02, 0.04, ... capped at 0.5"""
    out = []; w = Fr(1, 100); p = p0
    while p < p1:
        q = min(p + w, p1); out.append((p, q)); p = q; w = min(2 * w, Fr(1, 2))
    return out

def prove_case(k, pk=None, ptail=None, eta=ETA):
    """proves: (k,p) admissible with margin eta for all real p >= pk"""
    pk = PK[k] if pk is None else pk
    ptail = PTAIL[k] if ptail is None else ptail
    out = []; t0 = time.time(); ok = True
    st = Stats()
    for (P1, P2) in slabs(pk, ptail):
        B = certify_B(k, P1, eta)
        if B is None:
            out.append("  slab [%s,%s]: (B) not certified" % (P1, P2)); ok = False; break
        astar, xi = B
        if not cover_half(k, P1, P2, eta):
            out.append("  slab [%s,%s]: a<=1/2 not certified" % (P1, P2)); ok = False; break
        n0 = st.boxes
        if not cover_region(k, Fr(1, 2), astar, P1, P2, st, eta):
            out.append("  slab [%s,%s]: cover of [1/2,a*] FAILED" % (P1, P2)); ok = False; break
        out.append("  slab p in [%.4f,%.4f]: (B) on a>=a*=%.9f (xi*=%.9f); [1/2,a*] closed with %d boxes"
                   % (P1, P2, astar, xi, st.boxes - n0))
    if ok:
        B = certify_B(k, ptail, eta)
        if B is None:
            out.append("  tail: (B) not certified"); ok = False
        else:
            astar, xi = B; n0 = st.boxes
            r, a0 = cover_tail(k, ptail, astar, st, eta)
            out.append("  tail p >= %s: (B) on a>=a*=%.9f (xi*=%.9f); a0=%.9f; (0,a*] closed with %d boxes: %s"
                       % (ptail, astar, xi, a0, st.boxes - n0, "ok" if r else "FAILED"))
            ok = ok and r
    out.append("  k=%d, p >= %s (= %.4f), eta = %s: %s   [boxes %d: (A) %d, (C) %d; min da = 2^%.1f, min dp = 2^%.1f; %.1f s]"
               % (k, pk, pk, eta, "PROVED" if ok else "NOT PROVED", st.boxes, st.A, st.C,
                  math.log2(st.minda), math.log2(st.mindp), time.time() - t0))
    return ok, "\n".join(out)

# ----------------------------------------------------------------------------
# controls
# ----------------------------------------------------------------------------
def prove_point(k, p, eta=ETA, min_da=Fr(1, 1 << 26), max_boxes=200000):
    """is admissibility with margin eta certified at the single exponent p?"""
    B = certify_B(k, p, eta)
    if B is None: return False
    if not cover_half(k, p, p, eta): return False
    return cover_region(k, Fr(1, 2), B[0], p, p, Stats(), eta, min_da, max_boxes)

def lambda_up(k, p, tol=Fr(1, 10**7)):
    """certified upper bound of L(p) = max_{0<=a<=1} f(a,p) (branch and bound)"""
    a0 = rat(argmax_fl(lambda a: f_fl(k, a, float(p)), 0.0, 1.0))
    best = f_iv(k, I.fr(a0), p).lo
    target = (I(best, best) * I.fr(1 + tol)).hi
    stack = [(Fr(i, 64), Fr(i + 1, 64)) for i in range(64)]
    top = best
    while stack:
        a1, a2 = stack.pop()
        h = f_iv(k, I.box(a1, a2), p).hi
        if h <= target:
            top = max(top, h); continue
        am = (a1 + a2) / 2
        stack.append((a1, am)); stack.append((am, a2))
    return max(top, target)

def certify_fail(k, p, eta=ETA):
    """tries to CERTIFY that (A), (B), (C) all fail with margin eta at some a.
    For any xc in (b, a-b): theta1 is decreasing and theta2 increasing in xi, so
    theta(a,p,xi) >= thlow := max(theta3, min(theta1(xc), theta2(xc))) for ALL
    admissible xi.  Hence (B) fails if thlow > 1-eta, and with
    klow = max(0, 1-1/thlow), as u >= f,  the left sides of (A) and (C) are
    >= f + klow (u-f); they fail if this exceeds (1-eta) * (upper bound of L)."""
    pf = float(p); e = float(eta)
    lam = max(f_fl(k, 0.5 + 0.5 * i / 20000, pf) for i in range(20001))
    def defect(a):
        x = best_xi(k, a, pf)
        if x is None: return u_fl(k, a, pf) - (1 - e) * lam
        th = max(th_fl(k, a, pf, x))
        if th <= 1 - e + 1e-9: return -1.0          # (B) may hold here
        kp = max(0.0, 1 - 1 / th)
        return f_fl(k, a, pf) + kp * (u_fl(k, a, pf) - f_fl(k, a, pf)) - (1 - e) * lam
    n = 20000                                         # the defect jumps where (B) starts to hold: plain scan
    af = max((0.67 + 0.3299 * i / n for i in range(n + 1)), key=defect)
    a = rat(af); xc = rat(best_xi(k, af, pf))
    if not (3 * a > 2 and 1 - a < xc < 2 * a - 1): return None
    t1, t2, t3 = thetas_iv(k, a, p, xc)
    thlow = max(t3.lo, min(t1.lo, t2.lo))
    if thlow <= I.fr(1 - eta).hi: return None                      # (B) not excluded
    klow = 0 if thlow <= ONE else (1 - 1 / I(thlow, thlow)).lo
    A = I.fr(a); f = f_iv(k, A, p); u = u_iv(k, A, p)
    lhs_lo = min(f.lo + _mdn(klow, u.lo - f.lo), u.lo)             # lower bound of (C) and (A) left sides
    rhs_hi = (I.fr(1 - eta) * I(0, lambda_up(k, p))).hi
    if lhs_lo > rhs_hi:
        return float(a), (lhs_lo - rhs_hi) / rhs_hi
    return None

def compare_decimal(nsamples=12, seed=20261224):
    import random, decimal
    D = decimal.Decimal
    decimal.getcontext().prec = 70
    rnd = random.Random(seed)
    def dpow(x, p): return (D(p.numerator) / D(p.denominator) * x.ln()).exp()
    def dec(q): return D(q.numerator) / D(q.denominator)
    def fx(v): return D(v) / D(ONE)
    worst = D(0); allok = True; lines = []
    for i in range(nsamples):
        k = rnd.choice([4, 5, 6, 7, 8])
        a = Fr(rnd.randrange(700001, 999000), 10**6)
        p = Fr(rnd.randrange(3000, 20000), 1000)
        b = 1 - a
        xi = b + (a - b - b) * Fr(rnd.randrange(200, 800), 1000)
        da, db, dx = dec(a), dec(b), dec(xi)
        ap, bp = dpow(da, p), dpow(db, p)
        d = (da - db) ** (k - 1)
        pe = (1 + d) / 2 - (db ** (k - 1) if k % 2 else 0)
        fref = (1 - d) / 2 * ap + pe * bp
        uref = da ** (k - 1) * bp + (1 - da ** (k - 1)) * ap
        t1r = (1 - (da - db) ** (k - 2)) / 2 / (dx ** (k - 2) * (1 - dpow((1 - dx) / da, p)))
        t2r = (k - 2) * db / (2 * (da - db)) / (1 - dpow((dx + db) / da, p))
        A = I.fr(a)
        t1, t2, t3 = thetas_iv(k, a, p, xi)
        for name, iv, ref in (("a^p", rpow(A, p), ap), ("f", f_iv(k, A, p), fref), ("u", u_iv(k, A, p), uref),
                              ("theta1", t1, t1r), ("theta2", t2, t2r)):
            inside = fx(iv.lo) <= ref <= fx(iv.hi)
            w = (fx(iv.hi) - fx(iv.lo)) / ref
            worst = max(worst, w); allok = allok and inside
            if not inside: lines.append("   MISMATCH %s k=%d a=%s p=%s" % (name, k, a, p))
        lines.append("   k=%d a=%.6f p=%.3f xi=%.6f: f=%.15e u=%.15e theta1=%.12f theta2=%.12f  (all inside enclosures)"
                     % (k, a, p, xi, fref, uref, t1r, t2r))
    lines.append("   %d samples x 5 quantities: reference values inside the enclosures: %s; largest relative width %.2e"
                 % (nsamples, allok, worst))
    return allok, "\n".join(lines)

def controls():
    print("CONTROL (b): enclosures against 70-digit decimal arithmetic (decimal.ln/exp)")
    ok, txt = compare_decimal(); print(txt); sys.stdout.flush()
    print("CONTROL (a): single-exponent checks below p_k, eta = 1/1000")
    for k in sorted(PK):
        pk = PK[k]; t0 = time.time()
        last_ok = None; first_bad = None
        for j in range(0, 16):
            p = pk - Fr(j, 1000)
            if prove_point(k, p): last_ok = p
            else: first_bad = p; break
        msg = "  k=%d: check succeeds at p = %s" % (k, "none" if last_ok is None else "%.3f" % last_ok)
        if first_bad is not None:
            c = certify_fail(k, first_bad)
            msg += "; not closed at p = %.3f" % first_bad
            msg += (" where failure is CERTIFIED at a = %.6f (relative excess %.2e)" % (c[0], float(Fr(c[1]))) if c
                    else " (failure there not certified: too close to the threshold)")
        c = certify_fail(k, pk - Fr(1, 100))
        msg += "; at p = %.2f failure of (A),(B),(C) is %s" % (
            pk - Fr(1, 100), "CERTIFIED at a = %.6f (relative excess %.2e)" % (c[0], float(Fr(c[1]))) if c else "NOT certified")
        c2 = certify_fail(k, pk)
        msg += "; sanity: failure certificate at p_k itself: %s" % ("FOUND (contradiction!)" if c2 else "none, as it must be")
        print(msg + "   [%.0f s]" % (time.time() - t0)); sys.stdout.flush()

def main():
    if len(sys.argv) > 1 and sys.argv[1] == "controls":
        controls(); return
    t0 = time.time()
    print("Theorem 3.3 (ii), eta = 1/1000; fixed point %d bits, exponent grid 2^-%d" % (NB, MB))
    import multiprocessing as mp
    with mp.Pool(2) as pool:
        res = pool.map(prove_case, sorted(PK))
    allok = True
    for ok, txt in res:
        print(txt); allok = allok and ok
    print("total wall time %.1f s" % (time.time() - t0))
    print("PASS" if allok else "FAIL")
    sys.exit(0 if allok else 1)

if __name__ == "__main__":
    main()
