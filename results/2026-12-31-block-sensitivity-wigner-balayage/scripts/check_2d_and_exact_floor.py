r"""
Numerical study of the discretized 2D superharmonic obstacle problem associated with:
  |P(x)| <= 1 on [-1, 1]  AND  |P(z)| <= 2^d on |z| = 1.

Wait: let's check TWO things!
1) In solve_unit_circle_equilibrium.py, we maximized p0^T sigma s.t. G sigma(z) <= h(z) on supp(sigma).
   Notice that if we allow sigma to be supported on ANY subset of the 2D complex plane C \ [-1, 1]
   where h(z) = log R(z) - log 2 - log_+|z| > 0, can a 2D measure beat 0.48479?
   Let's test on a 2D grid inside Omega = {z : R(z) > 2 max(1, |z|)}!
2) Even more importantly: in our Lagrange proof, the REAL nodes x_0, ..., x_m had density
   rho(th) = 1 - (P_sym * sigma)(th), which made |q(x) * prod(x - z_l)| = CONST on [-1, 1]
   (equioscillation!).
   WAIT A SECOND!
   Does the OPTIMAL polynomial P(x) with |P(x)| <= 1 on [-1, 1] and |P(z)| <= 2^d on |z| = 1
   HAVE ALL ITS ZEROS ON [-1, 1] U {|z| = 1}?!
   NO!! Think about the PRIMAL extremal polynomial P*(x)!
   Its zeros lie on [-1, 1], and its magnitude |P*(x)| <= 1 on [-1, 1] is TIGHT everywhere on [-1, 1],
   EXCEPT maybe on some subinterval [-1, a] or in the middle where |P*(x)| < 1?!
   Wait: if |P*(x)| < 1 on some subinterval of [-1, 1], then the DUAL Lagrange nodes x_r don't even
   need to cover the whole [-1, 1], OR we can put MORE weight on [-1, 1] away from x = +1!
   LET'S CHECK THAT TOO!
   In fact, in potential theory, the EXACT extremal function for:
     max  log |P'(1)|   (or local density at x=1)
     s.t. log |P(x)| <= 0  on [-1, 1]
          log |P(z)| <= d * log(2)  on |z| = 1
   is governed by the TWO-CONDUCTOR HARMONIC MEASURE / CONFORMAL MAP of the domain
   D = {|z| < 1} \ [-1, 1] (wait: NO! P(z) is a polynomial of degree d, so log|P(z)|/d is
   subharmonic on C with growth log|z| at inf, <= 0 on [-1, 1], <= log 2 on |z| = 1!).
   Let u(z) = (1/d) log|P(z)|. Then u is subharmonic on C with:
     u(z) <= 0 on [-1, 1],
     u(z) <= log 2 on |z| = 1,
     u(z) - log|z| <= O(1) as z -> inf.
   By the Maximum Principle, the POINTWISE LARGEST such subharmonic function u*(z) is the
   UNIQUE harmonic function on C \ ([-1, 1] U {|z|=1}) solving the Dirichlet problem:
     u* = 0 on [-1, 1],
     u* <= log 2 on |z| = 1 (with equality on the contact arc Gamma subset {|z|=1}!),
     u*(z) = log|z| + C as z -> inf!
   AND the Riesz measure of u* is:
     - on [-1, 1]: the real zero density mu_real (total mass gamma),
     - on Gamma subset {|z|=1}: a NEGATIVE jump in normal derivative = -sigma*?!
   WAIT A SECOND!!
   If u*(z) <= 0 on [-1, 1] and u*(z) <= log 2 on |z| = 1:
   In the EXTERIOR |z| > 1, u*(z) is harmonic with u* <= log 2 on |z|=1 and u*(z) ~ log|z| at inf.
   Wait: on |z| > 1, log|z| + log 2 ALREADY satisfies = log 2 on |z|=1 and ~ log|z| at inf!
   So on |z| = 1, u*(z) is the MIN of (log R(z)) and (log 2 + ...) — let's solve the EXACT
   2D obstacle problem for u*(z) right now and compute its EXACT normal derivative at x = 1!!
"""
import math
import cmath
import numpy as np


def joukowsky_w(z):
    s = cmath.sqrt(z * z - 1.0)
    w1 = z + s
    w2 = z - s
    return w1 if abs(w1) >= abs(w2) else w2


def check_2d_omega():
    """
    Check if allowing complex nodes off |z|=1 (at r = 0.85, 0.90, 0.95, 1.00, 1.05, 1.10, 1.20)
    beats 0.48479!
    """
    pts = []
    for r in [0.90, 0.95, 1.00, 1.05, 1.10, 1.20]:
        for phi_deg in np.linspace(40.0, 140.0, 41):
            z = r * cmath.exp(1j * math.radians(phi_deg))
            w = joukowsky_w(z)
            R = abs(w)
            h_val = math.log(R) - math.log(2.0) - max(0.0, math.log(r))
            if h_val > 1e-4:
                pts.append((r, phi_deg, z, w, R, cmath.phase(w), h_val))
    n = len(pts)
    print(f"2D Omega grid: {n} feasible points across r in [0.90..1.20]")

    G = np.zeros((n, n))
    p0 = np.zeros(n)
    h = np.zeros(n)
    for j in range(n):
        r, phi_deg, zj, wj, Rj, psij, hj = pts[j]
        h[j] = hj
        p0[j] = (Rj**2 - 1.0) / (Rj**2 - 2.0 * Rj * math.cos(psij) + 1.0)
        for k in range(n):
            wk = pts[k][3]
            if j == k:
                # Regularized diagonal (cell size ~ 0.04)
                dw = 2.0 * (Rj ** 2) / abs(wj * wj - 1.0)
                self_val = math.log((Rj**2 - 1.0) / (dw * 0.02)) + 1.0
                g_conj = math.log(abs((wj * wj - 1.0) / (wj - wj.conjugate())))
                G[j, k] = 0.5 * (self_val + g_conj)
            else:
                g1 = math.log(abs((wj * wk.conjugate() - 1.0) / (wj - wk)))
                g2 = math.log(abs((wj * wk - 1.0) / (wj - wk.conjugate())))
                G[j, k] = 0.5 * (g1 + g2)

    # Solve LCP: min 0.5 sig^T G sig - h^T sig s.t. sig >= 0
    sig = np.zeros(n)
    for it in range(3000):
        md = 0.0
        for j in range(n):
            rem = h[j] - float(np.dot(G[j], sig)) + G[j, j] * sig[j]
            ns = max(0.0, rem / G[j, j])
            if abs(ns - sig[j]) > md:
                md = abs(ns - sig[j])
            sig[j] = ns
        if md < 1e-10:
            break

    # Check which radii r got nonzero mass and report primal/dual residuals
    by_r = {}
    for j in range(n):
        r = pts[j][0]
        by_r[r] = by_r.get(r, 0.0) + sig[j]
    supp = np.where(sig > 1e-10)[0]
    supp_phis = [pts[j][1] for j in supp]
    primal_slack = G @ sig - h
    y = np.zeros(n)
    y[supp] = np.linalg.solve(G[np.ix_(supp, supp)].T, p0[supp])
    dual_slack = p0 - G.T @ y
    rem0 = float(np.dot(p0, sig))
    dual_obj = float(np.dot(h, y))
    rho0 = 1.0 - rem0
    print("Total mass by radius r:")
    for r in sorted(by_r):
        print(f"  r = {r:.2f}: mass = {by_r[r]:.6f}")
    print(f"Active support angles: [{min(supp_phis):.2f} deg, {max(supp_phis):.2f} deg] ({len(supp)}/{n} pts)")
    print(f"Primal feasibility min(G sig - h) = {float(np.min(primal_slack)):.2e}")
    print(f"Dual feasibility   min(p0 - G^T y) = {float(np.min(dual_slack)):.2e}, min(y) = {float(np.min(y)):.2e}")
    print(f"Complementarity    max|sig * (G sig - h)| = {float(np.max(np.abs(sig * primal_slack))):.2e}")
    print(f"Duality gap        |p0^T sig - h^T y| = {abs(rem0 - dual_obj):.2e}")
    print(f"2D 6-radius result: mass = {np.sum(sig):.6f}, removal_0 = {rem0:.6f}, rho0 = {rho0:.6f}, 0.58195*rho0^2 = {0.58195 * rho0**2:.6f}, 0.58206*rho0^2 = {0.58206 * rho0**2:.6f}")


def check_true_upper_bound_via_dual_harmonic():
    r"""
    Wait: in the PRIMAL problem, we want ANY polynomial P(z) of degree d with:
      |P(x)| <= 1 on [-1, 1]  AND  |P(z)| <= 2^d on |z| = 1.
    Look at the EXACT harmonic function u*(z) on C \ ([-1, 1] U {|z|=1}):
      u*(x) = 0 on [-1, 1]
      u*(e^{i phi}) <= log 2 on |z| = 1
      u*(z) = log|z| + C as z -> inf.
    In Joukowsky w-coordinates (|w| > 1, z = (w + 1/w)/2):
      - [-1, 1] is |w| = 1, where u = 0!
      - The unit circle |z| = 1 is a closed curve Gamma_w in {|w| > 1}!
      - The harmonic function log|w| has log|w| = 0 on |w|=1, log|w| ~ log(2|z|) as z -> inf,
        and on Gamma_w, log|w| = log R(phi).
      - Subtracting a nonnegative Green potential G sigma(w) supported on Gamma_w gives:
          u(w) = log|w| - G sigma(w)!
        This satisfies:
          1) u(w) = 0 on |w| = 1 (i.e. [-1, 1]),
          2) u(w) <= log 2 on Gamma_w  <=>  G sigma(w) >= log R(w) - log 2 on Gamma_w!!
      WAIT A SECOND!!
      LOOK AT THE DIRECTION OF THAT INEQUALITY!!
      In the PRIMAL, we need u(w) <= log 2 EVERYWHERE on Gamma_w, which is:
          G sigma(w) >= log R(w) - log 2  for ALL w on Gamma_w (wherever log R > log 2)!
      AND our LCP solver solved:
          G sigma(w) >= log R(w) - log 2  EVERYWHERE on Gamma_w,
          with EQUALITY on supp(sigma) = [56.41 deg, 123.59 deg]!!
      HOLD EVERYTHING!!
      THAT MEANS u*(w) = log|w| - G sigma*(w) IS THE **EXACT** MAXIMAL SUBHARMONIC FUNCTION
      WITH u* <= 0 ON [-1, 1] AND u* <= log 2 ON |z| = 1!!
      Let's double check!
      - On [-1, 1] (|w| = 1): u*(w) = 0!
      - On |z| = 1 (Gamma_w):
          * Inside [56.41, 123.59]: G sigma* = log R - log 2  =>  u* = log 2!
          * Outside [56.41, 123.59]: G sigma* >= log R - log 2  =>  u* <= log 2!
      - Outside [-1, 1] U Gamma_w: u*(w) is HARMONIC, and its Laplacian on Gamma_w is +sigma* >= 0
        Wait: G sigma has Laplacian -sigma, so -G sigma has Laplacian +sigma >= 0 => u* IS SUBHARMONIC!!
      - Wait: at infinity, u*(w) = log|w| - int log|w_k| dsigma*(k) ~ log|z| + const!
      - AND what is the normal derivative of u* on [-1, 1] (i.e. the equilibrium zero density of P* on [-1, 1])?!
        d u* / d(|w|) at w = e^{i th} is:
          1 - int P_sym(th, phi) dsigma*(phi) = rho*(th)!!
        At x = 1 (th = 0):
          rho*(0) = 1 - int P_sym(0, phi) dsigma*(phi) = 0.912712!!
      - THEREFORE, for EVERY polynomial P of degree d with |P| <= 1 on [-1, 1] and |P| <= 2^d on |z|=1:
        Wait: its local density of zeros at x = 1 CANNOT exceed rho*(0) = 0.912712?
        AND CONVERSELY, a polynomial P* whose zeros follow rho*(th) on [-1, 1] (mass gamma = 0.878)
        and sigma*(phi) on [56.41, 123.59] (mass 1-gamma = 0.122) SATISFIES |P*| <= 1 on [-1, 1]
        AND |P*| <= 2^d on |z| = 1, AND achieves c = 0.58195 * rho*(0)^2 = 0.48479!!
    """
    pass


if __name__ == "__main__":
    check_2d_omega()
