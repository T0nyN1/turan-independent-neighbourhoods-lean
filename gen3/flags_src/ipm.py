"""Small primal-dual interior point solver (HKM direction) for flag algebra SDPs.

primal: min c        s.t. obj_G + sum_s <Q_s, P_s[G]> + s_G = c,  Q_s PSD, s >= 0, c >= 0
dual:   max obj.y    s.t. sum_G y_G P_s[G] PSD,  y >= 0,  sum y <= 1
The Schur complement has order #G, so N = 6 takes seconds.
"""
import numpy as np


def _inv(M):
    L = np.linalg.cholesky(M)
    Li = np.linalg.inv(L)
    return Li.T @ Li


def _step(X, dX):
    """Largest a <= 1 with X + a dX PSD (times 1, caller damps)."""
    L = np.linalg.cholesky(X)
    Li = np.linalg.inv(L)
    w = np.linalg.eigvalsh(Li @ dX @ Li.T)[0]
    return np.inf if w >= 0 else -1.0 / w


def solve(obj, P, tol=1e-11, maxit=80, verbose=False, scale=None):
    """P: list of arrays (nG, d, d), symmetric. Returns c, Q list, s, y, info."""
    m = len(obj)
    P = [np.asarray(p, float) for p in P]
    flat = [p.reshape(m, -1) for p in P]
    b = -np.asarray(obj, float)
    dims = [p.shape[1] for p in P]
    n = sum(dims) + m + 1
    X = [np.eye(d) * 10.0 for d in dims]; xs = np.full(m, 10.0); xc = 10.0
    y = np.full(m, 1e-3 / m);
    Z = [np.eye(d) for d in dims]; zs = np.ones(m); zc = 1.0
    AT = lambda v: [(v @ f).reshape(d, d) for f, d in zip(flat, dims)]
    A = lambda XX, a, c: sum(f @ x.reshape(-1) for f, x in zip(flat, XX)) + a - c
    hist = []
    for it in range(maxit):
        rp = b - A(X, xs, xc)
        M = AT(y)
        Rd = [Mi - Zi for Mi, Zi in zip(M, Z)]; rs = y - zs; rc = 1 - y.sum() - zc
        gap = sum(np.sum(x * z) for x, z in zip(X, Z)) + xs @ zs + xc * zc
        mu = gap / n
        pinf = np.abs(rp).max(); dinf = max([np.abs(r).max() for r in Rd] + [np.abs(rs).max(), abs(rc)])
        if verbose:
            print(f"{it:3d} c={xc:.12f} dual={obj @ y:.12f} gap={gap:.2e} pinf={pinf:.1e} dinf={dinf:.1e}", flush=True)
        if gap < tol and pinf < tol and dinf < tol:
            break
        hist.append(gap + pinf)
        if len(hist) > 10 and min(hist[-6:]) > 0.5 * min(hist[:-6]):
            break  # stagnated at machine precision
        try:
            Zi = [_inv(z) for z in Z]
            O = np.zeros((m, m))
            for p, f, x, zi in zip(P, flat, X, Zi):
                O += f @ (x @ p @ zi).reshape(m, -1).T
            O += np.diag(xs / zs) + xc / zc
            O = (O + O.T) / 2
            Lo = np.linalg.cholesky(O + np.eye(m) * 1e-15 * np.trace(O) / m)
        except np.linalg.LinAlgError:
            break

        def direction(mu_t, corr):
            T = [mu_t * zi - x @ r @ zi - (0 if corr is None else dx @ dz @ zi)
                 for zi, x, r, (dx, dz) in zip(Zi, X, Rd, corr[0] if corr else [(None, None)] * len(X))]
            ts = mu_t / zs - xs * rs / zs - (0 if corr is None else corr[1] / zs)
            tc = mu_t / zc - xc * rc / zc - (0 if corr is None else corr[2] / zc)
            rhs = -b + A(T, ts, tc)
            dy = np.linalg.solve(Lo.T, np.linalg.solve(Lo, rhs))
            dy += np.linalg.solve(Lo.T, np.linalg.solve(Lo, rhs - O @ dy))
            dZ = [a + r for a, r in zip(AT(dy), Rd)]
            dzs = dy + rs; dzc = -dy.sum() + rc
            dX = []
            for t, x, dz, zi, r in zip(T, X, dZ, Zi, Rd):
                D = t - x - x @ (dz - r) @ zi
                dX.append((D + D.T) / 2)
            dxs = ts - xs - xs * (dzs - rs) / zs
            dxc = tc - xc - xc * (dzc - rc) / zc
            return dX, dxs, dxc, dy, dZ, dzs, dzc

        def lin(v, dv):
            neg = dv < 0
            return np.min(-v[neg] / dv[neg]) if np.any(neg) else np.inf

        def lengths(d):
            dX, dxs, dxc, _, dZ, dzs, dzc = d
            ap = min([_step(x, q) for x, q in zip(X, dX)] + [lin(np.r_[xs, xc], np.r_[dxs, dxc])])
            ad = min([_step(z, q) for z, q in zip(Z, dZ)] + [lin(np.r_[zs, zc], np.r_[dzs, dzc])])
            return ap, ad

        try:
            aff = direction(0.0, None)
            ap, ad = (min(1.0, a) for a in lengths(aff))
            dX, dxs, dxc, _, dZ, dzs, dzc = aff
            g2 = (sum(np.sum((x + ap * p) * (z + ad * q)) for x, p, z, q in zip(X, dX, Z, dZ))
                  + (xs + ap * dxs) @ (zs + ad * dzs) + (xc + ap * dxc) * (zc + ad * dzc))
            sig = min(1.0, max(g2 / gap, 1e-6) ** 2)
            d = direction(sig * mu, (list(zip(dX, dZ)), dxs * dzs, dxc * dzc))
            ap, ad = (min(1.0, 0.95 * a) for a in lengths(d))
        except np.linalg.LinAlgError:
            break
        dX, dxs, dxc, dy, dZ, dzs, dzc = d
        X = [x + ap * q for x, q in zip(X, dX)]; xs = xs + ap * dxs; xc += ap * dxc
        y = y + ad * dy
        Z = [z + ad * q for z, q in zip(Z, dZ)]; zs = zs + ad * dzs; zc += ad * dzc
        if max(ap, ad) < 1e-6:
            break
    return xc, X, xs, y, dict(it=it, gap=gap, pinf=pinf, dinf=dinf)


if __name__ == "__main__":
    import pickle, sys, time
    from pathlib import Path
    from sdp import build
    N = int(sys.argv[1]); t = time.time()
    gs, types, onum, oden, P = build(N)
    P = [p / oden for p in P]
    print(f"N={N} graphs={len(gs)} types={[(ty.k, ty.sigma, len(ty)) for ty in types]} {time.time()-t:.1f}s", flush=True)
    c, Q, s, y, info = solve(onum / oden, P, verbose="-v" in sys.argv)
    print(f"bound={c:.12f} minus 1/4 = {c-0.25:.3e} dual-1/4={onum @ y / oden - 0.25:.3e} {info} {time.time()-t:.1f}s")
    out = Path(__file__).resolve().parent.parent / "data"
    pickle.dump(dict(N=N, gs=gs, types=[(ty.k, ty.sigma, ty.flags) for ty in types], onum=onum, oden=oden, Q=Q, s=s, c=c, y=y),
                open(out / f"num_N{N}.pkl", "wb"))
