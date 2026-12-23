"""Numbers behind Figures 4 and 5 of the crystals paper. Usage: python figure_data.py [output folder]

Figure 4: noninteracting electrons in one dimension, density held fixed while the temperature falls.
Figure 5: the density of the helium atom from a correlated (Hylleraas) wavefunction, and its Kohn-Sham potential.
Writes figure_data.npz. Runs in under a minute with numpy and scipy.
"""
import sys
from pathlib import Path
import numpy as np
from numpy.polynomial import chebyshev as Ch, laguerre, legendre
from scipy.optimize import minimize


# ---------------------------------------------------------------- Figure 4
def cooling(kts, M=96, nk=40, q=3.0):
    """Potentials with one fixed density at several temperatures. Cell [0,1), hbar = m = 1, Fermi level 0.

    The potential maximizes the concave function  Omega_beta(v) - integral of v n  (Lieb 1983).
    """
    x = np.arange(M) / M
    K = np.fft.fftfreq(M, 1 / M) * 2 * np.pi
    F = np.exp(1j * np.outer(x, K)) / np.sqrt(M)
    bump = lambda c, w: np.exp((np.cos(2 * np.pi * (x - c)) - 1) / w)
    n = 0.45 + bump(0.3, 0.12) + 0.55 * bump(0.72, 0.10)
    n *= q / n.mean()
    ks = (np.arange(nk) + 0.5) / nk * np.pi          # k and -k give the same density
    T = [(F * (0.5 * (K + k) ** 2)) @ F.conj().T for k in ks]
    v = np.zeros(M)
    vs, energies, errors = [], [], []
    for kt in kts:
        b = 1 / kt

        def value(v):
            omega, nv = 0.0, np.zeros(M)
            for Tk in T:
                e, U = np.linalg.eigh(Tk + np.diag(v))
                omega -= 2 / b * np.logaddexp(0, -b * e).sum()
                nv += (np.abs(U) ** 2 * M) @ (2 / (1 + np.exp(np.clip(b * e, -500, 500))))
            return -(omega / nk - np.mean(v * n)), -(nv / nk - n) / M

        r = minimize(value, v, jac=True, method="L-BFGS-B",
                     options=dict(maxiter=4000, maxcor=40, ftol=1e-15, gtol=1e-8))
        v = r.x
        vs.append(v.copy())
        errors.append(np.abs(value(v)[1]).max() * M)
        energies.append(np.sort(np.concatenate([np.linalg.eigvalsh(Tk + np.diag(v))[:6] for Tk in T])))
    return dict(cool_x=x, cool_n=n, cool_kt=np.array(kts), cool_v=np.array(vs),
                cool_e=np.array(energies), cool_err=np.array(errors))


# ---------------------------------------------------------------- Figure 5
def helium(omega=9, zeta=2.0, R=8.0, deg=60):
    """Ground state exp(-zeta s) * sum c s^l t^m u^n, with s = r1+r2, t = r1-r2, u = r12, m even, l+m+n <= omega."""
    B = [(l, 2 * m, n) for l in range(omega + 1) for m in range(omega // 2 + 1) for n in range(omega + 1)
         if l + 2 * m + n <= omega]
    gx, gw = laguerre.laggauss(omega + 6)
    X, Y, Z = np.meshgrid(gx / zeta, gx / zeta, gx / (2 * zeta), indexing="ij")     # perimetric coordinates
    W = np.einsum("i,j,k->ijk", gw / zeta, gw / zeta, gw / (2 * zeta))
    r12, r1, r2 = (X + Y) / 2, (X + Z) / 2, (Y + Z) / 2
    s, t, u = r1 + r2, r1 - r2, r12
    P, D1, D2, D3 = [], [], [], []
    for l, m, n in B:
        p = s ** l * t ** m * u ** n
        ds = (l * s ** (l - 1) if l else 0) * t ** m * u ** n - zeta * p
        dt = s ** l * (m * t ** (m - 1) if m else 0) * u ** n
        du = s ** l * t ** m * (n * u ** (n - 1) if n else 0)
        for L, f in ((P, p), (D1, ds + dt), (D2, ds - dt), (D3, du * np.ones_like(p))):
            L.append(f.ravel())
    P, D1, D2, D3 = map(np.array, (P, D1, D2, D3))
    J = (W * r1 * r2 * r12).ravel()
    c1 = ((r1 ** 2 + r12 ** 2 - r2 ** 2) / (2 * r1 * r12)).ravel()
    c2 = ((r2 ** 2 + r12 ** 2 - r1 ** 2) / (2 * r2 * r12)).ravel()
    S = (P * J) @ P.T
    T = 0.5 * ((D1 * J) @ D1.T + (D2 * J) @ D2.T + 2 * (D3 * J) @ D3.T + (D1 * J * c1) @ D3.T
               + (D3 * J * c1) @ D1.T + (D2 * J * c2) @ D3.T + (D3 * J * c2) @ D2.T)
    V = (P * J * (-2 / r1 - 2 / r2 + 1 / r12).ravel()) @ P.T
    d = 1 / np.sqrt(np.diag(S))
    w, U = np.linalg.eigh(S * np.outer(d, d))
    A = U[:, w > 1e-13] / np.sqrt(w[w > 1e-13])
    e, C = np.linalg.eigh(A.T @ ((T + V) * np.outer(d, d)) @ A)
    E, c = e[0], d * (A @ C[:, 0])

    # density n(r) by quadrature over the other electron, then a Chebyshev fit of log n on [0, R]
    tau = np.cos(np.pi * (np.arange(deg + 1) + 0.5) / (deg + 1))
    r = (tau + 1) * R / 2
    lx, lw = legendre.leggauss(40)
    ex, ew = laguerre.laggauss(40)
    n = np.zeros_like(r)
    for i, a in enumerate(r):
        for b, wb in ((a * (lx + 1) / 2, lw * a / 2), (a + ex / (2 * zeta), ew * np.exp(ex) / (2 * zeta))):
            lo, hi = np.abs(a - b), a + b
            uu = lo[:, None] + (hi - lo)[:, None] * (lx + 1) / 2
            wu = (hi - lo)[:, None] * lw / 2
            ss, tt = a + b[:, None], a - b[:, None]
            f = sum(ci * ss ** l * tt ** m * uu ** k for ci, (l, m, k) in zip(c, B)) * np.exp(-zeta * ss)
            n[i] += np.sum(f ** 2 * b[:, None] * uu * wu * wb[:, None]) * 2 * np.pi / a
    L = Ch.chebfit(tau, np.log(n), deg - 8)
    gx, gw = legendre.leggauss(200)
    x = (gx + 1) * R / 2
    L[0] += np.log(2 / np.sum(gw * R / 2 * 4 * np.pi * x ** 2 * np.exp(Ch.chebval(2 * x / R - 1, L))))
    d1 = Ch.chebder(L) * 2 / R
    d2 = Ch.chebder(d1) * 2 / R
    g = np.linspace(0.02, 3, 600)
    y = 2 * g / R - 1
    n, l1, l2 = np.exp(Ch.chebval(y, L)), Ch.chebval(y, d1), Ch.chebval(y, d2)
    lap = l2 + l1 ** 2 + 2 * l1 / g                    # (Laplacian n)/n
    v = lap / 4 - l1 ** 2 / 8 + E + 2                  # one-electron formula; e = E - E(He+) = E + 2
    return dict(he_r=g, he_n=n, he_lap4=lap / 4, he_v=v, he_E=E,
                he_n0=np.exp(Ch.chebval(-1, L)), he_cusp=Ch.chebval(-1, d1))


if __name__ == "__main__":
    out = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent
    D = {**cooling([30.0, 10.0, 3.0, 0.3]), **helium()}
    np.savez(out / "figure_data.npz", **D)
    print("helium: energy %.6f (exact -2.903724), n(0) %.4f, slope of log n at 0 %.4f (Kato: -4)"
          % (D["he_E"], D["he_n0"], D["he_cusp"]))
    print("cooling: largest error of the density", D["cool_err"].max())
