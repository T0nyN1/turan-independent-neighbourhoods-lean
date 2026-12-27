"""Certified failure of '(A) or (B) or (C)' at a single p, for a given eta (0 means: for every eta > 0).
At the point a take xi0 with th0 = min(theta_1(xi0), theta_2(xi0)) > 1.  theta_1 falls and theta_2 grows in xi, so
theta >= th0 for every xi: (B) fails, kappa >= 1-1/th0, and F + kappa(U-F) >= V0 := F + (1-1/th0)(U-F).  U >= V0 too.
If V0 > (1-eta) lambda, all three fail."""
from small_exponents import lam_below
from adm_abc_float import worst
from ivlib import *
import float_explore as fe
def test(k, p, eta):
    P = I(p); a = worst(k, float(p))[1]; x = fe.best_xi(k, float(p), a)[0]; A, X = I(a), I(x); b = 1-A; d = A-b
    assert lt(b, X) and lt(X, d) and a > .5
    t1 = (1-d**(k-2))/2/(X**(k-2)*(1-pw((1-X)/A, P))); t2 = (k-2)*b/(2*d)/(1-pw((X+b)/A, P))
    th0 = iv.mpf(min(t1.a, t2.a)); F = F1(k, P, A, b); U = A**(k-1)*pw(b, P)+(1-A**(k-1))*pw(A, P)
    V0 = F+(1-1/th0)*(U-F); ok = th0.a > 1 and U.a >= F.b and lam_below(k, p, V0/(1-I(eta)))
    print(f"{'CERTIFIED FAILURE' if ok and ok[0] else 'NOT DECIDED'} k={k} p={float(p)} eta={'any > 0' if not eta else eta}: a={a!r} xi0={x!r} "
          f"theta>={float(th0.a):.5f} V0/lambda~{float(V0.a)/fe.lam(k,float(p))[0]:.6f} boxes={ok[1] if ok else 0}", flush=True)
F_ = Fraction
for k, p1, p0 in ((4,'3.88','3.87'),(5,'5.10','5.09'),(6,'6.61','6.59'),(7,'8.16','8.13'),(8,'9.72','9.69')):
    test(k, F_(p1), F_(1,1000)); test(k, F_(p0), F_(0))
