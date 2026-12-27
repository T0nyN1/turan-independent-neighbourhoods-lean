# Best margin of ONE set of constants for a single (p,a) and all (ze,th): type S (slack) and type E (slack / Z), as a function of a and t.
from piece import *
def box2Q(p, a, kap, ze, th): Z = ze * (1 - a); return np.stack([p + 0 * Z, a + 0 * Z, np.maximum(a - th * Z, 0), Z], 1)
def best(p, a, t, typ, rng, rounds=5):
    b = 1 - a; r = b / a; kap = r + (1 - r) * t; g = .01 if typ == 'E' else 0.; zm = .02 if typ == 'E' else 0.
    G = np.array([(z, x) for z in (zm, .4, 1.) for x in (0., .5, 1.)]); Q = box2Q(p, a, kap, G[:, 0], 1 + (1 / kap - 1) * G[:, 1]); gz = np.linspace(0, 1, 15); T = np.array([(max(z * z, 1e-3 if typ == 'E' else 0), x) for z in gz for x in np.linspace(0, 1, 9)]); T = box2Q(p, a, kap, T[:, 0], 1 + (1 / kap - 1) * T[:, 1]); w = -9; v = -9
    for _ in range(rounds):
        D, v = mdualP(Q, typ, kap, a, (p, a, .8 * a), g)
        if D is None: return -9., -9.
        s = slackP(T, kap, a, D, typ, g) / (T[:, 3] if typ == 'E' else 1.); w = max(w, s.min())
        if w > .85 * v or v < 0: break
        o = np.argsort(s); Q = np.concatenate([Q, T[o[[0, 3, 8]]]])
    return w, v
