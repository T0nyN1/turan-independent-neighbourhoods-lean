#!/usr/bin/env python3
"""Second program for Lemma 7.8, written from the text of Section 7.7.

For each of the 24 rectangles the program checks the side conditions of the
text and shows that the 14 polynomials of the lemma have an expansion

    sum c_ijk t1^i (1-t1)^(d1-i) t2^j (1-t2)^(d2-j) t3^k (1-t3)^(d3-k)

with all c_ijk >= 0, where d1, d2, d3 are the true degrees.

Method.  No polynomial is multiplied out.
 1. The formulas of the text are ordinary functions of (t1, t2, t3).  They are
    first run on objects that only carry degrees (class Deg).  This gives upper
    bounds D1, D2, D3 for the degrees.
 2. With t = s/(1+s) one has (1+s)^D f(t) = sum c_i s^i.  So the c_i are the
    coefficients of a polynomial in s.  The function is evaluated at
    s = 0, 1, ..., D in each variable, and the c_ijk are found by Newton
    interpolation, one variable after the other.
 3. The degree in t is smaller than D if and only if the polynomial in s
    vanishes at s = -1.  Then it is divided by 1+s, and D becomes D-1.  This is
    repeated until D is the true degree.  (Nonnegative coefficients for a larger
    D would be sufficient as well, since the products
    t^i (1-t)^(D-i) are nonnegative on [0,1].)
 4. The expansion is compared with the function at further rational points.

The rounded powers come from an integer 100th root that is built bit by bit and
then checked by m^100 <= N < (m+1)^100.  All decisions use integers and
fractions; floating-point numbers occur only in the printed table.

In group (III) the smallest coefficient is exactly 0, because the polynomial
vanishes for t2 = t3 = 0 (that is, v = Z = 0).  The last column of the table
gives the smallest coefficient of this group that is not 0.

Usage: python3 cells_check.py      (standard library only)
The last line is PASS, or FAIL with exit status 1.
"""
import json
import os
import random
import sys
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import lcm

# The table of the text.  a: thousandths; r = p-1 and zeta: hundredths.
A_ENDS = [500, 590, 680, 705, 722]
ROWS = [  # (r0, r1), a_hat in thousandths, (zeta0, zeta1) for the four a-intervals
    ((0, 45), 620, [(45, 45), (35, 45), (20, 70), (15, 75)]),
    ((45, 65), 690, [(35, 35), (25, 40), (20, 65), (15, 75)]),
    ((65, 85), 720, [(35, 30), (20, 30), (15, 60), (15, 70)]),
    ((85, 105), 745, [(30, 25), (15, 25), (15, 55), (15, 65)]),
    ((105, 125), 765, [(20, 19), (15, 19), (15, 50), (12, 65)]),
    ((125, 145), 780, [(15, 10), (15, 13), (12, 40), (11, 65)]),
]
ETA = Q(1, 1000)
UNIT = 10 ** 8           # powers are rounded to multiples of 1/UNIT
SAMPLES = 200            # comparison points per rectangle
GROUPS = ["(I)", "(II)", "h", "(III)"]

errors = []


def check(condition, text):
    if not condition:
        errors.append(text)
        print("ERROR:", text)


# ---------------------------------------------------------------- powers

def rounded_power(w, r):
    """Largest multiple of 1/UNIT that is <= w^r and smallest one that is >= w^r.

    w > 0 is rational and 100 r is a nonnegative integer.  If w^r is itself a
    multiple of 1/UNIT, both numbers are equal to w^r."""
    e = 100 * r
    if w <= 0 or e < 0 or e.denominator != 1:
        raise ValueError("bad power")
    e = int(e)
    num, den = UNIT ** 100 * w.numerator ** e, w.denominator ** e
    # m = floor(UNIT * w^r) is the largest m with m^100 * den <= num
    m, bit = 0, 1
    while bit ** 100 * den <= num:
        bit *= 2
    while bit:
        if (m + bit) ** 100 * den <= num:
            m += bit
        bit //= 2
    if not m ** 100 * den <= num < (m + 1) ** 100 * den:
        raise ArithmeticError("integer root is wrong")
    exact = m ** 100 * den == num
    return Q(m, UNIT), Q(m if exact else m + 1, UNIT)


def below(w, r):
    return rounded_power(w, r)[0]


def above(w, r):
    return rounded_power(w, r)[1]


# ---------------------------------------------------------------- degrees

class Deg:
    """Upper bounds for the degrees in t1, t2, t3; constants have degree 0."""

    def __init__(self, *d):
        self.d = d

    def __add__(self, other):
        e = other.d if isinstance(other, Deg) else (0, 0, 0)
        return Deg(*map(max, self.d, e))

    __radd__ = __sub__ = __rsub__ = __add__

    def __mul__(self, other):
        e = other.d if isinstance(other, Deg) else (0, 0, 0)
        return Deg(*(x + y for x, y in zip(self.d, e)))

    __rmul__ = __mul__

    def __pow__(self, n):
        return Deg(*(n * x for x in self.d))


# ---------------------------------------------------------------- formulas

class Rectangle:
    def __init__(self, r0, r1, a0, a1, a_hat, zeta0, zeta1):
        self.r0, self.r1, self.a0, self.a1 = r0, r1, a0, a1
        self.zeta0, self.zeta1 = zeta0, zeta1
        self.am, self.rm, self.r2 = (a0 + a1) / 2, (r0 + r1) / 2, r1 + Q(1, 20)
        self.name = "p in [%.2f,%.2f], a in [%.3f,%.3f]" % (1 + r0, 1 + r1, a0, a1)

        def f(a):
            return (1 - a) / a
        # rho_i has the values rho_ends[i] at a0 and a1 (rounded up)
        self.rho_ends = [(above(f(a0), r), above(f(a1), r)) for r in (r0, r1)]
        self.f_mid = below(f(self.am), r1)
        # F_{1+r}(a_hat) = sum of weight * w^r (up to the factor am^r)
        A, B = a_hat, 1 - a_hat
        self.terms = [
            ((3 * A ** 2 * B + B ** 3) * A, below(A / self.am, r1), above(A / self.am, self.r2)),
            ((A ** 3 + 3 * A * B ** 2) * B, below(B / self.am, r1), above(B / self.am, self.r2)),
        ]
        self.base = lru_cache(maxsize=None)(self.base)

    # the factors whose sign matters for the rounding; affine in a and in r
    def tangent_rho(self, a):
        return 1 - (a - self.am) * (self.r1 / (self.am * (1 - self.am)))

    def tangent_a(self, a, r):
        return 1 - r * (a - self.am) * (1 / self.am)

    def tangent_kappa(self, r):
        return 1 - (r - self.rm) * (1 / (4 + self.rm))

    def rho_affine(self, i, t1):
        return self.rho_ends[i][0] * (1 - t1) + self.rho_ends[i][1] * t1

    def base(self, t1, t2):
        """a, kappa and H for the groups (I) and (II)."""
        a = self.a0 + (self.a1 - self.a0) * t1
        r = self.r0 + (self.r1 - self.r0) * t2
        rho = (1 - t2) * self.rho_affine(0, t1) + t2 * self.rho_affine(1, t1)
        kappa = (1 - rho) * (1 / (4 + self.rm)) * self.tangent_kappa(r)
        power_sum = 0
        for weight, low1, high2 in self.terms:
            power_sum = power_sum + weight * 20 * ((self.r2 - r) * low1 - (self.r1 - r) * high2)
        return a, kappa, self.tangent_a(a, r) * power_sum - ETA

    def poly_I(self, which, t1, t2, t3):
        a, kappa, H = self.base(t1, t2)
        b = 1 - a
        c = a - b
        z0 = self.zeta0 * b
        Z = z0 + (b - z0) * t3
        s = c + kappa * (2 * Z - a)
        phi0 = 3 * a * b * (a - kappa * (a - Z)) - 3 * (a - Z) * Z * s + b ** 3 - Z ** 3
        if which == 0:
            return H - phi0
        phi1 = 3 * Z * s + 6 * (1 - kappa) * (a - Z) * Z - 3 * (1 - kappa) * a * b
        return (1 - kappa) * (H - phi0) - kappa * (Z - z0) * phi1

    def poly_II(self, i, t1, t2, t3):
        a, kappa, H = self.base(t1, t2)
        b = 1 - a
        z0, z1 = self.zeta0 * b, self.zeta1 * b
        u = (i + t3) * Q(1, 8)
        X, Z, M = u * (a - z1), b - u * (b - z1), a - kappa * (a - z0)
        phi = (3 * a * b * M - 3 * X * Z * (M - (1 - kappa) * (a - X) - (b - Z))
               + b ** 3 - Z ** 3)
        return H - phi

    def data_III(self, bound, t1):
        a = self.a0 + (self.a1 - self.a0) * t1
        b = 1 - a
        rho = self.f_mid * self.tangent_rho(a) if bound == 0 else self.rho_affine(0, t1)
        q, l1, z1 = a - b * rho, Q(33, 100) * rho, self.zeta1 * b
        return a, b, q, l1, z1, (a - z1) * (q + l1 * a) - q * b

    def poly_h(self, bound, t1, t2, t3):
        return self.data_III(bound, t1)[-1]

    def poly_III(self, bound, t1, v, t3):
        a, b, q, l1, z1, h = self.data_III(bound, t1)
        c = a - b
        Z = (z1 + v * (b - z1)) * t3
        X = a - c * v - Z
        g = q * Z - (a - z1) * (l1 * (Z + c * v) + q * v)
        return 3 * X ** 2 * Z * (h + 2 * g) - 3 * a ** 2 * b * g + (a - z1) * q * (1 - v) * Z ** 3

    def polynomials(self):
        """The 14 polynomials of the lemma: group, function, first argument."""
        return ([(0, self.poly_I, i) for i in (0, 1)]
                + [(1, self.poly_II, i) for i in range(8)]
                + [(2, self.poly_h, i) for i in (0, 1)]
                + [(3, self.poly_III, i) for i in (0, 1)])

    def side_conditions(self):
        def need(condition, text):
            check(condition, self.name + ": " + text)
        ends_a, ends_r = (self.a0, self.a1), (self.r0, self.r1)
        need(Q(1, 2) <= self.a0 < self.a1 < 1 and 0 <= self.r0 < self.r1, "order of the ends")
        need(1 + self.r1 >= 2 * self.a1, "1+r1 >= 2 a1")
        need(self.r0 == 0 or 1 + self.r0 >= 2 * self.a1, "1+r0 >= 2 a1")
        need(all(0 <= z <= Q(3, 4) for z in (self.zeta0, self.zeta1)), "0 <= zeta <= 3/4")
        need(all(x <= 1 for pair in self.rho_ends for x in pair), "rho_0, rho_1 <= 1")
        need(all(x <= y for x, y in zip(self.rho_ends[1], self.rho_ends[0])), "rho_1 <= rho_0")
        need(all(self.tangent_rho(a) >= 0 for a in ends_a), "tangent factor for rho")
        need(all(self.tangent_a(a, r) >= 0 for a in ends_a for r in ends_r),
             "tangent factor for (a/am)^(-r)")
        need(all(self.tangent_kappa(r) >= 0 for r in ends_r), "tangent factor for 1/(4+r)")


# ---------------------------------------------------------------- expansion

def interpolate(y):
    """Coefficients of the polynomial of degree < len(y) with values y at 0, 1, 2, ..."""
    y, n = list(y), len(y)
    for step in range(1, n):                     # divided differences
        for m in range(n - 1, step - 1, -1):
            y[m] = (y[m] - y[m - 1]) / step
    coeff = [y[-1]]
    for m in range(n - 2, -1, -1):               # multiply by (s - m), add y[m]
        coeff = [Q(0)] + coeff
        for i in range(len(coeff) - 1):
            coeff[i] -= m * coeff[i + 1]
        coeff[0] += y[m]
    return coeff


def lower_degree(lines):
    """Divide all polynomials in s by 1+s as long as all of them vanish at -1."""
    while len(lines[0]) > 1 and all(sum(x[::2]) == sum(x[1::2]) for x in lines):
        for x in lines:
            for i in range(1, len(x)):
                x[i] -= x[i - 1]
            x.pop()                              # the remainder, which is 0
    return lines


def expansion(func):
    """Coefficients c[i][j][k] for the true degrees of the polynomial func."""
    D = func(Deg(1, 0, 0), Deg(0, 1, 0), Deg(0, 0, 1)).d
    grid = [[Q(s, 1 + s) for s in range(d + 1)] for d in D]
    c = [[[func(x, y, z) * (1 + i) ** D[0] * (1 + j) ** D[1] * (1 + k) ** D[2]
           for k, z in enumerate(grid[2])] for j, y in enumerate(grid[1])]
         for i, x in enumerate(grid[0])]
    # transform the last variable and rotate the axes, three times
    for _ in range(3):
        n0, n1 = len(c), len(c[0])
        lines = lower_degree([interpolate(row) for plane in c for row in plane])
        c = [[[lines[i * n1 + j][k] for j in range(n1)] for i in range(n0)]
             for k in range(len(lines[0]))]
    # after three rotations the order of the axes is t1, t2, t3 again
    return c


def expansion_value(ints, den, point, N):
    """Value at (point/N) of the expansion with the coefficients ints/den."""
    d = [len(ints) - 1, len(ints[0]) - 1, len(ints[0][0]) - 1]
    w1, w2, w3 = ([u ** i * (N - u) ** (n - i) for i in range(n + 1)] for u, n in zip(point, d))
    total = sum(x * sum(y * sum(map(int.__mul__, row, w3)) for y, row in zip(w2, plane))
                for x, plane in zip(w1, ints))
    return Q(total, den * N ** sum(d))


# ---------------------------------------------------------------- main

def compare_table():
    here = os.path.dirname(os.path.abspath(__file__))
    path = os.path.join(os.path.dirname(here), "cells.json")
    if not os.path.exists(path):
        print("cells.json not found; the table in this program is used alone")
        return
    with open(path) as handle:
        data = json.load(handle)
    mine = {"a": A_ENDS, "rows": [{"r": list(r), "a_hat": h, "zeta": [list(z) for z in zs]}
                                  for r, h, zs in ROWS]}
    same = data["a"] == mine["a"] and len(data["rows"]) == len(mine["rows"]) and all(
        x[key] == y[key] for x, y in zip(data["rows"], mine["rows"]) for key in y)
    check(same, "cells.json differs from the table in this program")
    if same:
        print("cells.json agrees with the table in this program")


def check_cover():
    """The rectangles are all products of an r-interval and an a-interval."""
    rs = [r for r, _, _ in ROWS]
    check(rs[0][0] == 0 and rs[-1][1] == 145 and all(x[1] == y[0] for x, y in zip(rs, rs[1:]))
          and all(x < y for x, y in rs), "the intervals do not cover 1 <= p <= 2.45")
    check(A_ENDS[0] == 500 and A_ENDS[-1] == 722 and all(x < y for x, y in zip(A_ENDS, A_ENDS[1:])),
          "the intervals do not cover 1/2 <= a <= 0.722")
    check(all(len(z) == len(A_ENDS) - 1 for _, _, z in ROWS), "a rectangle has no zeta")


def main():
    compare_table()
    check_cover()
    rectangles = [Rectangle(Q(r0, 100), Q(r1, 100), Q(a0, 1000), Q(a1, 1000), Q(h, 1000),
                            Q(z0, 100), Q(z1, 100))
                  for (r0, r1), h, zs in ROWS
                  for a0, a1, (z0, z1) in zip(A_ENDS, A_ENDS[1:], zs)]
    rng = random.Random(1)
    N = 360                                      # sample points have coordinates u/N
    count, degrees, smallest = 0, [Counter() for _ in GROUPS], [None] * 5
    print("smallest coefficient c_ijk in each group")
    print("%-36s" % "rectangle" + "".join("%11s" % g for g in GROUPS + ["(III) > 0"]))
    for rect in rectangles:
        rect.side_conditions()
        points = [[rng.randint(0, N) for _ in range(3)] for _ in range(SAMPLES)]
        least = [None] * 5                       # the last entry: nonzero ones in (III)
        for group, method, index in rect.polynomials():
            def func(t1, t2, t3):
                return method(index, t1, t2, t3)
            label = "%s, %s no. %d" % (rect.name, GROUPS[group], index)
            c = expansion(func)
            degrees[group][len(c) - 1, len(c[0]) - 1, len(c[0][0]) - 1] += 1
            flat = [x for plane in c for row in plane for x in row]
            check(min(flat) >= 0, label + ": negative coefficient")
            den = lcm(*(x.denominator for x in flat))
            ints = [[[int(x * den) for x in row] for row in plane] for plane in c]
            check(all(func(*(Q(u, N) for u in pt)) == expansion_value(ints, den, pt, N)
                      for pt in points), label + ": expansion differs from the function")
            least[group] = min(flat + ([] if least[group] is None else [least[group]]))
            if group == 3:
                least[4] = min([x for x in flat + [least[4]] if x])
            count += 1
        print("%-36s" % rect.name + "".join("%11.6f" % float(x) for x in least))
        smallest = [x if y is None else min(x, y) for x, y in zip(least, smallest)]
    print("%-36s" % "all rectangles" + "".join("%11.6f" % float(x) for x in smallest))
    for g, d in zip(GROUPS, degrees):
        print("degrees in %s: " % g + ", ".join("%s (%d times)" % x for x in sorted(d.items())))
    check(min(smallest[:2]) >= Q(17, 10000), "a coefficient in (I) or (II) is below 0.0017")
    check(len(rectangles) == 24, "number of rectangles is not 24")
    check(count == 336, "number of polynomials is not 336")
    print("%d rectangles, %d polynomials, %d comparison points per rectangle"
          % (len(rectangles), count, SAMPLES))
    return not errors


if __name__ == "__main__":
    try:
        passed = main()
    except Exception as problem:                 # any unexpected problem is a failure
        print("ERROR: %s: %s" % (type(problem).__name__, problem))
        passed = False
    print("PASS" if passed else "FAIL")
    sys.exit(0 if passed else 1)
