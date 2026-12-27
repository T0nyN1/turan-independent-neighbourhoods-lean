"""Lemma 7.8: exact verification of the 336 polynomial inequalities for the 24 rectangles in cells.json.

All numbers are integers or fractions; only the standard library is used.  The names follow Section 7.7:
t1, t2, t3 are the variables, r = p - 1, rho = (b/a)^r, kap = kappa, H = lower bound for a^(1-p) L(p) - eta.
usage: python3 check_cells.py            (last line PASS)
       python3 check_cells.py controls   (altered data; every test must fail)
"""
import json
import os
import sys
from fractions import Fraction as Q
from math import comb, lcm

SCALE = 10 ** 8                 # powers are rounded to multiples of 1/SCALE
ETA = Q(1, 1000)
HERE = os.path.dirname(os.path.abspath(__file__))


class Poly:
    """Polynomial in t1, t2, t3: dictionary {(i, j, k): coefficient}."""

    def __init__(self, terms):
        self.terms = {m: c for m, c in terms.items() if c}

    def __add__(self, other):
        out = dict(self.terms)
        for m, c in poly(other).terms.items():
            out[m] = out.get(m, 0) + c
        return Poly(out)

    def __mul__(self, other):
        out = {}
        for (i, j, k), c in self.terms.items():
            for (l, m, n), e in poly(other).terms.items():
                key = (i + l, j + m, k + n)
                out[key] = out.get(key, 0) + c * e
        return Poly(out)

    def __neg__(self):
        return Poly({m: -c for m, c in self.terms.items()})

    def __sub__(self, other):
        return self + (-poly(other))

    def __rsub__(self, other):
        return poly(other) - self

    __radd__ = __add__
    __rmul__ = __mul__


def poly(x):
    return x if isinstance(x, Poly) else Poly({(0, 0, 0): Q(x)})


def segment(axis, u, v):
    """The affine function u + (v - u) t_axis, axis = 1, 2, 3."""
    m = [0, 0, 0]
    m[axis - 1] = 1
    return Poly({(0, 0, 0): Q(u), tuple(m): Q(v) - Q(u)})


def coefficients(p):
    """The numbers c_ijk with p = sum c_ijk t1^i (1-t1)^(d1-i) t2^j (1-t2)^(d2-j) t3^k (1-t3)^(d3-k)."""
    if not p.terms:
        return [Q(0)]
    deg = [max(m[x] for m in p.terms) for x in range(3)]
    den = lcm(*(c.denominator for c in p.terms.values()))
    cur = {m: c.numerator * (den // c.denominator) for m, c in p.terms.items()}
    for x in range(3):                                  # t^m = sum_i binom(d-m, i-m) t^i (1-t)^(d-i)
        new = {}
        for m, c in cur.items():
            for i in range(m[x], deg[x] + 1):
                key = m[:x] + (i,) + m[x + 1:]
                new[key] = new.get(key, 0) + c * comb(deg[x] - m[x], i - m[x])
        cur = new
    return [Q(cur.get((i, j, k), 0), den)
            for i in range(deg[0] + 1) for j in range(deg[1] + 1) for k in range(deg[2] + 1)]


def power_down(w, t):
    """Largest multiple of 1/SCALE that is at most w^(t/100), for a rational w > 0 and an integer t >= 0."""
    num, den = w.numerator ** t * SCALE ** 100, w.denominator ** t
    lo, hi = 0, 1
    while hi ** 100 * den <= num:
        hi *= 2
    while hi - lo > 1:                                  # lo^100 * den <= num < hi^100 * den
        mid = (lo + hi) // 2
        if mid ** 100 * den <= num:
            lo = mid
        else:
            hi = mid
    return Q(lo, SCALE)


def power_up(w, t):
    """Smallest multiple of 1/SCALE that is at least w^(t/100)."""
    low = power_down(w, t)
    return low if low ** 100 == w ** t else low + Q(1, SCALE)


def rectangle(r0, r1, a0, a1, a_hat, zeta0, zeta1):
    """The 14 polynomials of the lemma; r0, r1 in hundredths, a0, a1, a_hat in thousandths, zeta0, zeta1 in hundredths."""
    e1, e2 = r1, r1 + 5                                 # exponents r_1 and r_2 in hundredths
    R0, R1, R2 = Q(r0, 100), Q(r1, 100), Q(r1 + 5, 100)
    A0, A1, ah = Q(a0, 1000), Q(a1, 1000), Q(a_hat, 1000)
    am, rm, bh = (A0 + A1) / 2, (R0 + R1) / 2, 1 - ah
    z0f, z1f = Q(zeta0, 100), Q(zeta1, 100)
    odds = lambda a: (1 - a) / a
    if not (1 + R1 >= 2 * A1 and (r0 == 0 or 1 + R0 >= 2 * A1) and 0 <= z0f <= Q(3, 4) and 0 <= z1f <= Q(3, 4)):
        raise ValueError('assumption on the rectangle violated')
    if not (R1 * (A1 - am) <= am * (1 - am) and R1 * (A1 - am) <= am):
        raise ValueError('a tangent becomes negative')
    a, r, t2 = segment(1, A0, A1), segment(2, R0, R1), segment(2, 0, 1)
    b, c = 1 - a, 2 * a - 1

    rho0 = segment(1, power_up(odds(A0), r0), power_up(odds(A1), r0))
    rho1 = segment(1, power_up(odds(A0), r1), power_up(odds(A1), r1))
    rho_low = power_down(odds(am), r1) * (1 - R1 / (am * (1 - am)) * (a - am))
    if max(sum(rho0.terms.values()), rho0.terms[0, 0, 0], sum(rho1.terms.values()), rho1.terms[0, 0, 0]) > 1:
        raise ValueError('kappa becomes negative')
    kap = (1 - (1 - t2) * rho0 - t2 * rho1) * (1 / (4 + rm)) * (1 - (r - rm) * (1 / (4 + rm)))

    def power_bound(w):                                 # lower bound for w^r, r in [r_0, r_1]
        return 20 * ((R2 - r) * power_down(w, e1) - (R1 - r) * power_up(w, e2))

    P_odd, P_even = 3 * ah * ah * bh + bh ** 3, ah ** 3 + 3 * ah * bh * bh
    H = (1 - r * (a - am) * (1 / am)) * (P_odd * ah * power_bound(ah / am) + P_even * bh * power_bound(bh / am)) - ETA
    z0, z1 = z0f * b, z1f * b
    M0 = a - kap * (a - z0)

    def phi(X, Z, M):
        return 3 * a * b * M - 3 * X * Z * (M - (1 - kap) * (a - X) - (b - Z)) + b * b * b - Z * Z * Z

    out = {'I': [], 'II': [], 'h': [], 'III': []}
    Z = z0 + (b - z0) * segment(3, 0, 1)
    inner = c + kap * (2 * Z - a)
    phi0 = 3 * a * b * (a - kap * (a - Z)) - 3 * (a - Z) * Z * inner + b * b * b - Z * Z * Z
    phi1 = 3 * Z * inner + 6 * (1 - kap) * (a - Z) * Z - 3 * (1 - kap) * a * b
    out['I'] = [H - phi0, (1 - kap) * (H - phi0) - kap * (Z - z0) * phi1]
    for i in range(8):
        u = segment(3, Q(i, 8), Q(i + 1, 8))
        out['II'].append(H - phi(u * (a - z1), b - u * (b - z1), M0))
    v = t2
    Z = (z1 + v * (b - z1)) * segment(3, 0, 1)
    X = a - c * v - Z
    for rho in (rho0, rho_low):
        q, l1 = a - b * rho, Q(33, 100) * rho
        h_bar = (a - z1) * (q + l1 * a) - q * b
        g_bar = q * Z - (a - z1) * (l1 * (Z + c * v) + q * v)
        out['h'].append(h_bar)
        out['III'].append(3 * X * X * Z * (h_bar + 2 * g_bar) - 3 * a * a * b * g_bar + (a - z1) * q * (1 - v) * Z * Z * Z)
    return out


def smallest(polys):
    """Smallest coefficient in each of the four groups."""
    return {name: min(min(coefficients(p)) for p in group) for name, group in polys.items()}


def read_table():
    data = json.load(open(os.path.join(HERE, 'cells.json')))
    cells, grid, end = [], data['a'], 0
    if not (grid[0] <= 500 and grid[-1] >= 722 and all(x < y for x, y in zip(grid, grid[1:]))):
        raise ValueError('the intervals for a do not cover [0.5, 0.722]')
    for row in data['rows']:
        r0, r1 = row['r']
        if r0 != end or r1 <= r0 or len(row['zeta']) != len(grid) - 1:
            raise ValueError('the intervals for p do not fit together')
        end = r1
        cells += [(r0, r1, a0, a1, row['a_hat'], *z) for a0, a1, z in zip(grid, grid[1:], row['zeta'])]
    if end < 145:
        raise ValueError('the intervals for p do not cover [1, 2.45]')
    return cells


def main():
    cells, count, ok, worst = read_table(), 0, True, {}
    for cell in cells:
        polys = rectangle(*cell)
        low = smallest(polys)
        count += sum(len(g) for g in polys.values())
        good = all(x >= 0 for x in low.values())
        ok &= good
        for name, x in low.items():
            worst[name] = min(worst.get(name, x), x)
        print('p-1 in [%.2f, %.2f], a in [%.3f, %.3f]:' % (cell[0] / 100, cell[1] / 100, cell[2] / 1000, cell[3] / 1000),
              '  '.join('%s %.5f' % (n, x) for n, x in low.items()), '' if good else '  FAILED')
    print(len(cells), 'rectangles,', count, 'polynomials; smallest coefficients:', '  '.join('%s %.5f' % (n, x) for n, x in worst.items()))
    ok &= len(cells) == 24 and count == 336 and min(worst['I'], worst['II']) >= Q(17, 10000)
    print('PASS' if ok else 'FAIL')
    return ok


def controls():
    """Altered data: the verification must fail in every line."""
    tests = [('zeta_0 = 0', (45, 65, 590, 680, 690, 0, 40), 'I'), ('zeta_1 = 0', (45, 65, 590, 680, 690, 25, 0), 'II'),
             ('zeta_1 = 0.75', (125, 145, 590, 680, 780, 15, 75), 'III'), ('a_hat = 0.5', (125, 145, 500, 590, 500, 15, 10), 'I')]
    ok = True
    for name, cell, group in tests:
        low = smallest(rectangle(*cell))[group]
        ok &= low < 0
        print(name, '-> smallest coefficient in group', group, '%.5f' % low, 'FAILS, as it must' if low < 0 else 'UNEXPECTED')
    return ok


if __name__ == '__main__':
    sys.exit(0 if (controls() if sys.argv[1:] == ['controls'] else main()) else 1)
