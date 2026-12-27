"""Certificates for part (ii) of the theorem on admissible pairs: writes Powers/Adm/Cert.lean.
Floating point numbers only propose the points; every row is checked here with the integer test of the Lean checker (Powers/Adm/Check.lean)."""
import math, os
from fractions import Fraction as Fr
S = 10**9
def iroot(n, k):
    """floor of the k-th root (the root has less than 45 bits)"""
    if n == 0: return 0
    x = int(2.0**(math.log2(n) / k))
    while x**k > n: x -= 1
    while (x+1)**k <= n: x += 1
    return x
def pw_up(D, T, X, Y):
    """least Z with (X/Y)^(T/D) <= Z/S"""
    N = X**T * S**D; q = -(-N // Y**T); z = iroot(q, D)
    if z**D < q: z += 1
    assert N <= z**D * Y**T
    return z
def th(k, a, p, x):
    b = 1 - a
    t1 = (1 - (2*a-1)**(k-2)) / 2 / (x**(k-2) * (1 - ((1-x)/a)**p))
    t2 = (k-2) * b / (2*(2*a-1)) / (1 - ((x+b)/a)**p)
    return t1, t2, (k * (b/a)**(k-1) if k % 2 else 0)
def best_xi(k, a, p, ins=2e-9):
    lo, hi = 1-a+ins, 2*a-1-ins
    if not lo < hi: return None
    d = lambda x: th(k, a, p, x)[0] - th(k, a, p, x)[1]
    if d(lo) <= 0: return lo
    if d(hi) >= 0: return hi
    for _ in range(50):
        m = (lo + hi) / 2
        if d(m) > 0: lo = m
        else: hi = m
    return (lo + hi) / 2
def f(k, a, p):
    s = (1 + (2*a-1)**(k-1)) / 2
    return (1-s) * a**p + (s - ((1-a)**(k-1) if k % 2 else 0)) * (1-a)**p
def a0opt(k, p):
    lo, hi = .6, .999
    for _ in range(6):
        g = [lo + (hi-lo)*i/200 for i in range(201)]
        i = max(range(201), key=lambda i: f(k, g[i], p)); lo, hi = g[max(0, i-1)], g[min(200, i+1)]
    return (lo + hi) / 2
def thOK(k, D, T, A, X, C, Q, G, E):
    return (S < A+X and X+S < 2*A and A < S and G <= S and E <= S and (S-X)**T * S**D <= G**D * A**T and (X+S-A)**T * S**D <= E**D * A**T
        and C*(S**(k-2) - (2*A-S)**(k-2))*S <= 2*X**(k-2)*(S-G)*Q and C*((k-2)*(S-A))*S <= 2*(2*A-S)*(S-E)*Q
        and (k % 2 == 0 or C*(k*(S-A)**(k-1)) <= Q*A**(k-1)))
def kappa(k, D, T, A):
    """smallest certified kappa at A, with the witnesses"""
    if 3*A <= 2*S: return None
    x = best_xi(k, A/S, T/D)
    if x is None: return None
    X = round(x*S); G = pw_up(D, T, S-X, A); E = pw_up(D, T, X+S-A, A)
    if not (S < A+X and X+S < 2*A and G < S and E < S): return None
    # c <= lim, c = (S-K)/S
    lim = min(Fr(2*X**(k-2)*(S-G), S*(S**(k-2) - (2*A-S)**(k-2))), Fr(2*(2*A-S)*(S-E), (k-2)*(S-A)*S))
    if k % 2: lim = min(lim, Fr(A**(k-1), k*(S-A)**(k-1)))
    C = min(S, math.floor(lim*S))
    assert C == 0 or thOK(k, D, T, A, X, C, S, G, E)
    return S-C, X, G, E
def wt(k, A, K): return (S-K)*(S**(k-1) + (2*A-S)**(k-1)) + 2*K*A**(k-1)
def end(k, D, T):
    """smallest E with (B)"""
    def ok(A):
        lo = -(-(1000*(S-A)+S)//1000); hi = (2000*A-S)//1000 - S
        x = best_xi(k, A/S, T/D)
        if x is None or lo > hi: return None
        X = min(max(round(x*S), lo), hi); G = pw_up(D, T, S-X, A); E = pw_up(D, T, X+S-A, A)
        return (A, X, G, E) if thOK(k, D, T, A, X, 1000, 999, G, E) else None
    lo, hi = 2*S//3, S-10**6
    while hi - lo > 1:
        m = (lo+hi)//2
        if ok(m): hi = m
        else: lo = m
    return ok(hi)
def segment(k, D, T, A0, D1=1, T1=0, limit=10**5):
    """rows for the exponent T/D; p <= T1/D1, or all p if T1 = 0"""
    m = k-1; R = 0
    if T1:
        R = iroot((S-A0)**T1 * S**D1 // A0**T1, D1)
        assert k % 2 == 0 and R**D1 * A0**T1 <= (S-A0)**T1 * S**D1
    M = 999*((S**m - (2*A0-S)**m)*S + (S**m + (2*A0-S)**m)*R)*S // (2000*S**k)
    if S**T * S**D > M**D * (2*A0)**T: return None
    e = end(k, D, T); A = S//2; rows = []
    if e[0] >= A0: return None
    while A < e[0]:
        kk = kappa(k, D, T, A) or (S, 0, 0, 0); K, X, G, E = kk
        be = pw_up(D, T, S-A, A0); w = wt(k, A, K); h = 2*S**k
        al = (h*M - w*be) // (h - w)                      # largest alpha
        if al <= 0: return None
        # largest A2 with A2^T S^D <= al^D A0^T
        A2 = min(e[0], iroot(al**D * A0**T // S**D, T))
        if A2 <= A: return None
        al = pw_up(D, T, A2, A0)
        assert h*al + w*be <= h*M + w*al
        if K == S: X = G = E = 0
        rows.append((A2, X, K, al, be, G, E)); A = A2
        if len(rows) > limit: return None
    return dict(k=k, D=D, T=T, A0=A0, M=M, D1=D1, T1=T1, R=R, e=e, rows=rows)
def best(k, D, T, D1=1, T1=0, ds=(0,)):
    """a0 near the maximum of f; ds = shifts to try"""
    c = a0opt(k, T/D)
    r = [segment(k, D, T, round((c + d)*10**4)*10**5, D1, T1) for d in ds]
    return min((s for s in r if s), key=lambda s: len(s['rows']))
if __name__ == "__main__":
    segs = [('s4a', best(4, 100, 389, 20, 79)), ('s4b', best(4, 20, 79, ds=(0, .001, .002))), ('s5', best(5, 100, 511)), ('s6', best(6, 50, 331)),
            ('s7', best(7, 100, 817)), ('s8', best(8, 100, 973))]
    for n, s in segs: print(n, len(s['rows']), {a: s[a] for a in s if a != 'rows'})
    out = ['import Powers.Adm.Check', '', '/-!', '# The certificates for part (ii) of Theorem 3.3', '', 'Written by `gen4/adm_cert.py`. All numbers are over `S = 10 ^ 9`; the exponent of a list is `T / D`.', '-/', '', 'namespace Powers.AdmPart', '']
    for n, s in segs:
        N = 40; rows = s['rows']; parts = [rows[i:i+N] for i in range(0, len(rows), N)]
        for i, q in enumerate(parts):
            out.append(f'def {n}_{i} : List Row := [')
            out.append(',\n'.join('  ⟨' + ', '.join(map(str, r)) + '⟩' for r in q) + ']'); out.append('')
        A = S//2; args = f"{s['k']} {s['D']} {s['T']} {S} {s['A0']} {s['M']}"
        for i, q in enumerate(parts):
            out.append(f"theorem {n}_{i}_ok : chain {args} {A} {n}_{i} {q[-1][0]} = true := by decide +kernel"); A = q[-1][0]
        out.append('')
        term = f'{n}_{len(parts)-1}_ok'
        for i in range(len(parts)-2, -1, -1): term = f'(chain_append {n}_{i}_ok {term})'
        out.append(f"theorem {n}_ok : ∃ l, chain {args} {S//2} l {A} = true := ⟨_, {term}⟩")
        out.append(f"theorem {n}_head : headOK {args} {s['D1']} {s['T1']} {s['R']} = true := by decide +kernel")
        e = s['e']; out.append(f"theorem {n}_end : endOK {s['k']} {s['D']} {s['T']} {S} {e[0]} {e[1]} {e[2]} {e[3]} = true := by decide +kernel"); out.append('')
    out.append('end Powers.AdmPart')
    p = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'Powers', 'Adm', 'Cert.lean')
    open(p, 'w').write('\n'.join(out) + '\n')
