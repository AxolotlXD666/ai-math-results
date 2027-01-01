"""
Numerical study of the discretized unit-circle superharmonic obstacle problem
(in the active window 34.2 deg < phi < 145.8 deg where R(e^{i phi}) > 2):
    min_{sigma >= 0}  int P_bal(0, phi) dsigma(phi)
    subject to:
      G sigma(phi) >= log(R(phi)) - log(2)   for all phi,
with complementarity sigma_i * (G sigma - h)_i = 0 at the fixed point of the
projected Gauss-Seidel / active-set iteration.

NOTE: This script provides finite-grid numerical evidence for the conjectured
spectral-L1 asymptotic floor (~0.4848); it is NOT a continuous optimality proof.
"""
import math
import cmath
import numpy as np


def joukowsky_w(z):
    s = cmath.sqrt(z * z - 1.0)
    w1 = z + s
    w2 = z - s
    return w1 if abs(w1) >= abs(w2) else w2


def build_kernel(n_pts=120, phi_min_deg=35.0, phi_max_deg=145.0):
    phis = np.linspace(math.radians(phi_min_deg), math.radians(phi_max_deg), n_pts)
    dphi = phis[1] - phis[0]
    ws = [joukowsky_w(cmath.exp(1j * phi)) for phi in phis]
    Rs = np.array([abs(w) for w in ws])
    psis = np.array([cmath.phase(w) for w in ws])

    # Green kernel matrix G[j, k] = 0.5 * (g(w_j, w_k) + g(w_j, conj(w_k)))
    G = np.zeros((n_pts, n_pts))
    for j in range(n_pts):
        wj = ws[j]
        Rj = Rs[j]
        for k in range(n_pts):
            if j == k:
                dw_dphi = 2.0 * (Rj ** 2) / abs(wj * wj - 1.0)
                self_val = math.log((Rj**2 - 1.0) / (dw_dphi * dphi / 2.0)) + 1.0
                g_conj = math.log(abs((wj * wj - 1.0) / (wj - wj.conjugate())))
                G[j, k] = 0.5 * (self_val + g_conj)
            else:
                wk = ws[k]
                g1 = math.log(abs((wj * wk.conjugate() - 1.0) / (wj - wk)))
                g2 = math.log(abs((wj * wk - 1.0) / (wj - wk.conjugate())))
                G[j, k] = 0.5 * (g1 + g2)

    # Objective vector p0[k] = P_sym(0, phi_k) = (R_k^2 - 1) / (R_k^2 - 2 R_k cos(psi_k) + 1)
    p0 = (Rs**2 - 1.0) / (Rs**2 - 2.0 * Rs * np.cos(psis) + 1.0)
    # RHS h[j] = log(R_j) - log(2)
    h = np.log(Rs) - math.log(2.0)
    return phis, Rs, psis, G, p0, h


def solve_equilibrium_arc(phis, G, p0, h, i_a, i_b):
    """Solve G_sub @ sigma_sub = h_sub on active indices [i_a..i_b]."""
    idx = np.arange(i_a, i_b + 1)
    G_sub = G[np.ix_(idx, idx)]
    h_sub = h[idx]
    sig_sub = np.linalg.solve(G_sub, h_sub)
    sig = np.zeros(len(phis))
    sig[idx] = sig_sub
    return sig


def solve_optimal_sigma(phis, G, p0, h):
    """
    Solve the linear complementarity problem (LCP) associated with the discretized
    obstacle problem:
        min_{sigma >= 0} p0^T sigma   s.t.   G sigma >= h,
    whose KKT complementarity conditions for the quadratic energy
        min_{sigma >= 0} 0.5 sigma^T G sigma - h^T sigma
    are:
        G sigma - h >= 0,   sigma >= 0,   sigma_i (G sigma - h)_i = 0.
    """
    n = len(phis)
    sig = np.zeros(n)
    for it in range(5000):
        max_diff = 0.0
        for j in range(n):
            r = h[j] - float(np.dot(G[j], sig)) + G[j, j] * sig[j]
            new_s = max(0.0, r / G[j, j])
            diff = abs(new_s - sig[j])
            if diff > max_diff:
                max_diff = diff
            sig[j] = new_s
        if max_diff < 1e-12:
            break
    return sig


def main():
    phis, Rs, psis, G, p0, h = build_kernel(n_pts=150, phi_min_deg=35.0, phi_max_deg=145.0)
    sig_eq = solve_optimal_sigma(phis, G, p0, h)
    supp = np.where(sig_eq > 1e-10)[0]
    phi_lo = math.degrees(phis[supp[0]])
    phi_hi = math.degrees(phis[supp[-1]])
    tot_mass = float(np.sum(sig_eq))
    removal_0 = float(np.dot(p0, sig_eq))
    rho_0 = 1.0 - removal_0
    c_star_58195 = 0.58195 * (rho_0 ** 2)
    c_star_58206 = 0.58206 * (rho_0 ** 2)

    primal_slack = G @ sig_eq - h
    min_primal_slack = float(np.min(primal_slack))
    max_comp = float(np.max(np.abs(sig_eq * primal_slack)))

    # Dual vector y for min_{sig >= 0} p0^T sig s.t. G sig >= h (dual: max_{y >= 0} h^T y s.t. G^T y <= p0):
    G_sub = G[np.ix_(supp, supp)]
    y = np.zeros(len(phis))
    y[supp] = np.linalg.solve(G_sub.T, p0[supp])
    dual_slack = p0 - G.T @ y
    min_dual_slack = float(np.min(dual_slack))
    dual_obj = float(np.dot(h, y))
    duality_gap = abs(removal_0 - dual_obj)

    print("=== Discretized Unit-Circle Obstacle Problem (150 pts): min_{sig>=0} p0^T sig s.t. G sig >= h ===")
    print(f"Support arc: [{phi_lo:.2f} deg, {phi_hi:.2f} deg] (count = {len(supp)}/{len(phis)})")
    print(f"Total complex mass eps = sum(sigma) = {tot_mass:.6f} (gamma = {1-tot_mass:.6f})")
    print(f"Balayage removal at x=1: p0^T sigma = {removal_0:.6f}")
    print(f"Remaining real density at x=1: rho(0) = {rho_0:.6f}")
    print(f"Primal feasibility min(G sig - h) = {min_primal_slack:.2e}")
    print(f"Dual feasibility   min(p0 - G^T y) = {min_dual_slack:.2e}, min(y) = {float(np.min(y)):.2e}")
    print(f"Complementarity    max|sig * (G sig - h)| = {max_comp:.2e}")
    print(f"Duality gap        |p0^T sig - h^T y| = {duality_gap:.2e}")
    print(f"Numerical floor proxy: 0.58195*rho(0)^2 = {c_star_58195:.6f}, 0.58206*rho(0)^2 = {c_star_58206:.6f}")
    print("(NOTE: Floating-point finite-grid LP evidence only; does NOT prove continuous optimality.)")


if __name__ == "__main__":
    main()
