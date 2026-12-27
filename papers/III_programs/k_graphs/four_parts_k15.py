"""Proposition 5.3(i), p = 2 and k >= 15: edge density with four equal parts, exact rational arithmetic."""
from fractions import Fraction as F
from math import comb
from itertools import product
def rho(k, l): return (1-F(1,l))*sum((-1)**i*comb(l,i)*(1-F(i,l))**k for i in range(l+1))
v = rho(15,4); print("rho(15,4) =", v, "=", float(v), " rho^2 =", float(v*v), " rho^2 > 1/2:", v*v > F(1,2))
u = rho(14,4); print("rho(14,4)^2 =", float(u*u), " > 1/2:", u*u > F(1,2))
for k in range(1, 8): assert rho(k,4) == F(3,4)*F(sum(len(set(w)) == 4 for w in product(range(4), repeat=k)), 4**k)
# increment identity: P_{k+1}(onto 4) - P_k(onto 4) = P_k(exactly 3 boxes hit)/4 >= 0
for k in range(1, 200):
    three = 4*sum((-1)**i*comb(3,i)*F(3-i,4)**k for i in range(4))
    assert three >= 0 and rho(k+1,4)-rho(k,4) == F(3,4)*three/4
print("surjection count checked k=1..7; increment identity checked k=1..199; monotone")
