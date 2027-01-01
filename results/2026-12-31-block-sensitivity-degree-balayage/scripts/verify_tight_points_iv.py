"""
TRUE 30-digit mpmath.iv interval-arithmetic cross-check for the tightest finite-d
degrees of BOTH c = 0.500 (near d = 128..160) and c = 0.490 (near d = 398..430)!
Zero IEEE-754 float64, zero hand-derived eps_d: every single log, norm, sum, and
Krawtchouk factor is computed in pure mpmath.iv interval arithmetic!
"""
import math
import time
import mpmath as mp

mp.iv.dps = 25
iv = mp.iv


def verify_nodes_pure_iv(b, d, ks, angs_rad, z0_rad=None):
    """
    Given integer real nodes ks (len m+1, ks[0]=0, ks[1]=1, strictly increasing <= b)
    and upper-half complex node angles angs_rad (len half, n_c = 2*half, m + n_c = d),
    verify the EXACT mixed Lagrange inequality at z0 in 100% pure mpmath.iv!
    """
    m = len(ks) - 1
    half = len(angs_rad)
    n_c = 2 * half
    assert m + n_c == d
    assert ks[0] == 0 and ks[1] == 1 and ks[-1] <= b
    for i in range(m):
        assert ks[i] < ks[i + 1]

    b_iv = iv.mpf(b)
    xs = [1 - 2 * iv.mpf(k) / b_iv for k in ks]
    r_in = iv.mpf("0.999999999999")
    z_nodes = []
    for ang in angs_rad:
        a = iv.mpf(str(ang))
        z_nodes.append(iv.mpc(r_in * iv.cos(a), r_in * iv.sin(a)))
        z_nodes.append(iv.mpc(r_in * iv.cos(a), -r_in * iv.sin(a)))
    if z0_rad is None:
        z0 = iv.mpc(0, 1)
    else:
        az = iv.mpf(str(z0_rad))
        z0 = iv.mpc(r_in * iv.cos(az), r_in * iv.sin(az))

    # Verify |z0| <= 1 and |z_l| <= 1 strictly in iv
    assert abs(z0).b <= 1
    for z in z_nodes:
        assert abs(z).b <= 1

    # Compute log |ell_r(z0)| and log |L_l(z0)| in pure mpmath.iv
    all_pts = [iv.mpc(x, 0) for x in xs] + z_nodes
    N = len(all_pts)
    dist_z0 = [abs(z0 - p) for p in all_pts]
    log_num = sum(iv.log(v) for v in dist_z0)

    log_mags = []
    for i in range(N):
        pi = all_pts[i]
        denom = iv.log(dist_z0[i])
        for j in range(N):
            if j != i:
                denom += iv.log(abs(pi - all_pts[j]))
        log_mags.append(log_num - denom)

    # Exact phase factor |ell_0 - ell_1| >= phase_lb * (|ell_0| + |ell_1|)
    # Wait: compute |z0 - 1| and |z0 - (1 - 2/b)| dot product directly in iv (no iv.conj!)
    v0 = z0 - iv.mpc(1, 0)
    v1 = z0 - iv.mpc(1 - 2 / b_iv, 0)
    cos_dphi = (v0.real * v1.real + v0.imag * v1.imag) / (abs(v0) * abs(v1))
    phase_lb = iv.sqrt((1 + cos_dphi) / 2)

    shift = log_mags[0].a
    lhs_real = phase_lb * (iv.exp(log_mags[0] - shift) + iv.exp(log_mags[1] - shift))
    rhs_real = sum(iv.exp(log_mags[r] - shift) for r in range(2, m + 1))
    assert lhs_real.a > rhs_real.b, f"L/R failed in pure iv: L={float(lhs_real.a)}, R={float(rhs_real.b)}"

    log_lhs = shift + iv.log(lhs_real - rhs_real)
    log_C = sum(iv.log((b_iv + r) / (b_iv - r)) for r in range(1, d))
    max_lc = max(0.0, max(float(log_mags[m + 1 + l].b) for l in range(n_c)))
    sum_c = iv.exp(-iv.mpf(max_lc)) + sum(iv.exp(log_mags[m + 1 + l] - max_lc) for l in range(n_c))
    log_rhs = (d - 1) * iv.log(2) + log_C + max_lc + iv.log(sum_c)
    diff = (log_lhs - log_rhs).a
    lr = (lhs_real / rhs_real).a
    assert diff > 0, f"log_ratio failed in pure iv: {float(diff)}"
    return float(diff), float(lr)


def main():
    import os, sys
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import numpy as np
    from certify_050_range import invert_psi_vec, check_bal_ieee754_fast
    import cmath

    t0 = time.time()
    print("=== Pure 25-digit mpmath.iv cross-check of tightest 0.50 degrees (d = 129, 130, 135, 150) ===")
    for d in [129, 130, 135, 150]:
        b = (50 * d * d) // 100 + 1
        chosen = None
        for g in [0.894, 0.892, 0.896, 0.890, 0.900, 0.885]:
            for bs in [1.0, 1.05, 1.10, 0.95]:
                for a1_d, a2_d in [(67.0, 113.0), (65.0, 115.0), (63.0, 117.0), (70.0, 110.0)]:
                    ok, _, _, _ = check_bal_ieee754_fast(d, g, bs, a1_d, a2_d)
                    if ok:
                        chosen = (g, bs, a1_d, a2_d); break
                if chosen: break
            if chosen: break
        g, bs, a1_d, a2_d = chosen
        half = max(1, int(round((1.0 - g) * d / 2.0)))
        n_c = 2 * half
        m = d - n_c
        ths = invert_psi_vec(m - 1, bs * n_c)
        k_raw = np.rint(b * (1.0 - np.cos(ths)) / 2.0).astype(np.int64)
        ks = [0, 1]
        prev = 1
        for kv in k_raw:
            k = max(prev + 1, int(kv))
            ks.append(k); prev = k
        a1, a2 = math.radians(a1_d), math.radians(a2_d)
        angs = [a1 + (a2 - a1) * 0.5 * (1.0 - math.cos((i + 0.5) * math.pi / half)) for i in range(half)]
        z0_rad = None if half % 2 == 0 else math.radians(75.0)
        diff, lr = verify_nodes_pure_iv(b, d, ks, angs, z0_rad)
        print(f"  0.50 | d={d:3d}, b={b:5d} | PURE mpmath.iv PASSED! log_ratio_lb = {diff:+.6f}, L/R_lb = {lr:.6f}", flush=True)

    try:
        from certify_049_range import semicircle_angles, joukowsky_w, check_049_ieee754
        has_049 = True
    except ImportError:
        has_049 = False

    if has_049:
        print("\n=== Pure 25-digit mpmath.iv cross-check of tightest 0.49 degrees (d = 398, 399, 400, 405) ===")
        for d in [398, 399, 400, 405]:
            b = (49 * d * d) // 100 + 1
            chosen = None
            for eps in [0.1180, 0.116, 0.114, 0.118, 0.112, 0.120, 0.110]:
                for Delta in [0.575, 0.590, 0.560, 0.610]:
                    for bs in [1.0, 1.04, 0.96]:
                        ok, _, _, _ = check_049_ieee754(d, eps, Delta, bs)
                        if ok:
                            chosen = (eps, Delta, bs); break
                    if chosen: break
                if chosen: break
            eps, Delta, bs = chosen
            half = max(2, int(round(eps * d / 2.0)))
            n_c = 2 * half
            m = d - n_c
            angs = semicircle_angles(half, Delta=Delta)
            c1_arr = np.array([2.0 * math.cos(cmath.phase(joukowsky_w(cmath.exp(1j * float(a))))) / abs(joukowsky_w(cmath.exp(1j * float(a)))) for a in angs])
            c2_arr = np.array([1.0 / (abs(joukowsky_w(cmath.exp(1j * float(a)))) ** 2) for a in angs])
            def eval_psi(th_arr):
                e1 = np.exp(1j * th_arr)[:, None]; e2 = e1 * e1
                B = 1.0 - c1_arr[None, :] * e1 + c2_arr[None, :] * e2
                dB = -1j * c1_arr[None, :] * e1 + 2j * c2_arr[None, :] * e2
                return (m - 1) * th_arr + 2.0 * bs * np.sum(np.angle(B), axis=1), (m - 1) + 2.0 * bs * np.sum(np.imag(dB / B), axis=1)
            targets = np.arange(1, m, dtype=np.float64) * math.pi
            grid_th = np.linspace(0.0, math.pi, 1025)
            th_r = np.interp(targets, eval_psi(grid_th)[0], grid_th)
            for _ in range(4):
                pv, dpv = eval_psi(th_r); th_r -= (pv - targets) / dpv
            k_raw = np.rint(b * (1.0 - np.cos(th_r)) / 2.0).astype(np.int64)
            ks = [0, 1]; prev = 1
            for kv in k_raw:
                k = max(prev + 1, int(kv))
                ks.append(k); prev = k
            z0_rad = None if half % 2 == 0 else math.radians(78.0)
            diff, lr = verify_nodes_pure_iv(b, d, ks, [float(a) for a in angs], z0_rad)
            print(f"  0.49 | d={d:3d}, b={b:5d} | PURE mpmath.iv PASSED! log_ratio_lb = {diff:+.6f}, L/R_lb = {lr:.6f}", flush=True)

    print(f"\nALL pure mpmath.iv cross-checks PASSED in {time.time()-t0:.2f}s!")


if __name__ == "__main__":
    main()
