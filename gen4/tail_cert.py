"""Numbers for Powers/Tail.lean: Bernstein certificates for 6 lambda(12/5) <= M, and the powers at p = 49/20."""
import sympy as S
from math import comb
R = S.Rational; a = S.symbols('a'); b = 1 - a
def root(x, T, D, up, k=6):
    n = int(float(x) ** (T / D) * 10 ** k) - 3
    while R(n + 1, 10 ** k) ** D <= x ** T: n += 1
    return R(n + 1 if up else n, 10 ** k)
x0 = R(787, 1000); M = R(24273, 100000); Po = 3 * a * a * b + b ** 3
u, v = root(x0, 2, 5, True), root(1 - x0, 2, 5, True)
P = S.Poly(S.expand(M - a ** 2 * u * (R(3, 5) + R(2, 5) * a / x0) * Po - b ** 2 * v * (R(3, 5) + R(2, 5) * b / (1 - x0)) * (1 - Po)), a)
def bern(l, h):
    m = P.degree(); t = S.symbols('t'); q = S.Poly(S.expand(P.as_expr().subs(a, l + (h - l) * t)), t); c = [q.coeff_monomial(t ** j) for j in range(m + 1)]
    return [sum(c[k] * R(comb(j, k), comb(m, k)) for k in range(j + 1)) * comb(m, j) / (h - l) ** m for j in range(m + 1)]
def term(l, h):
    m = P.degree(); out = []
    for j, c in enumerate(bern(l, h)):
        assert c >= 0
        out.append("%s * ((a - %s) ^ %d * (%s - a) ^ %d)" % (c, l, j, h, m - j))
    return " + ".join(out)
print("u v", u, v); print(term(R(1, 2), x0)); print(term(x0, R(1)))
a0 = R(791, 1000)
LA, LB, UB, Z = root(a0, 49, 20, False), root(1 - a0, 49, 20, False), root(1 - a0, 49, 20, True), root(R(722, 1000), 1, 20, True)
g1 = Po.subs(a, a0); g2 = 1 - g1
print("LA LB UB Z", LA, LB, UB, Z, "margin", float(g1 * LA + g2 * LB - M * Z), "convexity", float(g1 * LA - 15 * g2 * UB), float(a0 ** 15 * (1 - a0) - R(722, 1000) ** 16))
