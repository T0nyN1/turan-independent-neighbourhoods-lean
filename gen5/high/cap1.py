# worst t* - L over the cap {kap X + Z >= lo} for ONE maximal quadruple (functional kap x + y), dense scan + pattern search; continuous objective
from core import *
def worst(p, a, kap, lo, prev=(), nz=17, nx=9, top=5, it=7, l=None, **kw):
    b = 1 - a; l = L(p)[0] if l is None else l
    def xm(z): return min([a - z] + [(h - z) / q for q, h in prev])
    def f(X, Z):
        if X < 0 or Z < 0 or Z > b or X > xm(Z) + 1e-12 or kap * X + Z < lo - 1e-12: return -9.
        return value(p, a, max(X, 1e-6), Z, list(prev) + [(kap, kap * X + Z)], **kw) - l
    P = []
    for z in np.r_[np.linspace(0, b, nz), b * .98, b * .02]:
        x0 = max((lo - z) / kap, 0.); x1 = xm(z)
        if x1 >= x0 - 1e-12: P += [(x, z) for x in np.linspace(x0, max(x1, x0), nx)]
    R = sorted([(f(x, z), x, z) for x, z in P], reverse=True)[:top]; d = .04
    for _ in range(it):
        N = list(R)
        for v, x, z in R:
            for dx, dz in ((d, 0), (-d, 0), (0, d), (0, -d), (d, -d * kap), (-d, d * kap), (d, -d), (-d, d)): N.append((f(x + dx * a, z + dz * a), x + dx * a, z + dz * a))
        R = sorted(set(N), reverse=True)[:top]; d /= 2
    return R[0]
