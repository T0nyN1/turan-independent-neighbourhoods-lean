# Tables for PowersFive/Easy: p = 1 + i/100, i = 0..411.
# lo_i / 1000: K lo^(p-1) < F(p, a') ; hi_i / 1000: C (1-hi) hi^(3+p) < F(p, a'), K = 40/81, C = 3125/256 * 40/81, F(p, a') = c1 a'^p + c2 b'^p.
# Everything is checked here in exact integer arithmetic in the same form as in the Lean checker.
import sys
from fractions import Fraction as Q
from math import exp, log
R = 10 ** 6
def F(p, a): b = 1 - a; return (4*a**3*b + 4*a*b**3) * a**p + (a**4 + 6*a*a*b*b) * b**p
def alpha(p):                      # best a' in thousandths
    return max(range(600, 960), key=lambda x: F(p, x / 1000))
def root(N, M, t):                 # largest x with (x/R)^100 <= (N/M)^t
    x = int(R * (N / M) ** (t / 100)) + 2
    while x ** 100 * M ** t > N ** t * R ** 100: x -= 1
    return x
def lhsF(a, x, y): b = 1000 - a; return (4*a**3*b + 4*a*b**3) * a * x + (a**4 + 6*a*a*b*b) * b * y          # / (10^15 R): c1 a' x + c2 b' y
def lo_ok(i, l, a):                # K < c1 a' (a'/lo)^(i/100) + c2 b' (b'/lo)^(i/100)
    x, y = root(a, l, i), root(1000 - a, l, i); return 40 * 10**15 * R < 81 * lhsF(a, x, y), x, y
def hi_ok(i, h, a):                # C (1-h) h^3 h < c1 a' (a'/h)^(i/100) + c2 b' (b'/h)^(i/100)
    x, y = root(a, h, i), root(1000 - a, h, i); return a <= h and 800 <= h and (400 + i) * (1000 - h) <= 100 * h and 3125 * 40 * (1000 - h) * h**4 * R < 256 * 81 * lhsF(a, x, y), x, y
lo = [(529, 0, 0, 0)]; hi = []
for i in range(412):
    p = 1 + i / 100; a = alpha(p)
    if i:
        l = int(1000 * (F(p, a / 1000) * 81 / 40) ** (1 / (p - 1))) + 1
        while not lo_ok(i, l, a)[0]: l -= 1
        lo.append((l, a) + lo_ok(i, l, a)[1:])
    h = 960
    while h > 800 and hi_ok(i, h - 1, a)[0]: h -= 1
    assert hi_ok(i, h, a)[0]; hi.append((h, a) + hi_ok(i, h, a)[1:])
assert all(u[0] <= v[0] for u, v in zip(lo, lo[1:])) and all(u[0] <= v[0] for u, v in zip(hi, hi[1:]))
def show(L, w=24): return ',\n    '.join(', '.join(map(str, L[j:j + w])) for j in range(0, len(L), w))
if __name__ == '__main__':
    for p in (1.01, 1.02, 1.05, 1.1, 1.2, 1.4, 1.58, 2, 2.5, 3, 3.5, 4, 4.5, 5.11): i = round(100 * (p - 1)); print(p, lo[i], hi[i])
    open('lo.txt', 'w').write(show([r[0] for r in lo])); open('hi.txt', 'w').write(show([r[0] for r in hi]))
    for nm, T in (('lo', lo), ('hi', hi)): open('%s_wit.txt' % nm, 'w').write(show(['(%d, %d, %d)' % r[1:] for r in T], 7))
