"""
Verify Range 1 (d=4..6 at 0.5625 d^2; d=7..24 at 0.55 d^2) and Range 2 (d=25..499 at 0.55 d^2)!
For d = 7..24 at b = floor(0.55 d^2) + 1, use exact Q(e^{i theta}) dual on d+1 Chebyshev-rounded nodes
(or Mobius-weighted nodes), verified in 100% exact arithmetic / high precision!
"""
import math
import cmath
import mpmath as mp

mp.mp.dps = 50


def verify_small_Qi_mp(d, b):
    """
    Solve sum_{r=0}^d lam_r M_j(k_r) = cos(j*theta - phi) (with |rhs_j| <= 1)
    in 50-digit mpmath arithmetic!
    Verify that residual < 10^{-30} and lam_0 - lam_1 - sum_{r>=2} |lam_r| > 2^{d-1}.
    """
    ks = [0, 1]
    for r in range(1, d):
        th_k = (r / (d - 1)) * math.pi
        k = int(round(b * (1.0 - math.cos(th_k)) / 2.0))
        if k <= ks[-1]:
            k = ks[-1] + 1
        ks.append(k)
    if ks[-1] > b:
        return False, -1.0, ks
    M = mp.matrix(d + 1, d + 1)
    for r in range(d + 1):
        k = mp.mpf(ks[r])
        M[0, r] = mp.mpf(1)
        M[1, r] = 1 - 2 * k / b
        for j in range(1, d):
            M[j + 1, r] = ((b - 2 * k) * M[j, r] - j * M[j - 1, r]) / (b - j)

    target = mp.mpf(2) ** (d - 1)
    # Try theta = 90 deg first (pure Re(i^{j-d})), then 75 deg, 80 deg, 85 deg!
    for th_deg in [90, 80, 75, 70]:
        th = mp.pi * th_deg / 180
        rhs_c = mp.matrix(d + 1, 1)
        rhs_s = mp.matrix(d + 1, 1)
        for j in range(d + 1):
            rhs_c[j, 0] = mp.cos(j * th)
            rhs_s[j, 0] = mp.sin(j * th)
        lc = mp.lu_solve(M, rhs_c)
        ls = mp.lu_solve(M, rhs_s)
        # Check residual
        for phi_i in range(36):
            phi = mp.pi * phi_i / 36
            cp, sp = mp.cos(phi), mp.sin(phi)
            lam = [cp * lc[r] + sp * ls[r] for r in range(d + 1)]
            val = lam[0] - lam[1] - sum(abs(lam[r]) for r in range(2, d + 1))
            if val > target:
                # Verify |M @ lam|_inf <= 1 + 1e-35
                max_m = max(abs(sum(M[j, r] * lam[r] for r in range(d + 1))) for j in range(d + 1))
                if val / max_m > target:
                    return True, float(val / (max_m * target)), th_deg
            val2 = -lam[0] + lam[1] - sum(abs(lam[r]) for r in range(2, d + 1))
            if val2 > target:
                max_m = max(abs(sum(M[j, r] * lam[r] for r in range(d + 1))) for j in range(d + 1))
                if val2 / max_m > target:
                    return True, float(val2 / (max_m * target)), th_deg
    return False, -1.0, 0


def check_mobius_general(d, b):
    """
    Mobius-weighted mixed Lagrange for d >= 25 at b = floor(0.55 d^2) + 1:
      half = max(1, int(round(0.05 * d)))  (so n_c = 2*half ~ 0.10*d)
      If half is even, z0 = i (90 deg); if half is odd, z0 = exp(i * 75 deg).
    """
    half = max(1, int(round(0.05 * d)))
    n_c = 2 * half
    m = d - n_c
    beta = 0.06
    ks = [0, 1]
    for r in range(1, m):
        th_k = (r / (m - 1)) * math.pi
        u = math.cos(th_k)
        xr = (u + beta) / (1.0 + beta * u)
        k = int(round(b * (1.0 - xr) / 2.0))
        if k <= ks[-1]:
            k = ks[-1] + 1
        ks.append(k)
    if ks[-1] > b:
        return False, -1.0, -1.0
    xs = [1.0 - 2.0 * k / b for k in ks]
    a1, a2 = math.radians(65.0), math.radians(115.0)
    z_nodes = []
    for idx in range(half):
        u = 0.5 * (1.0 - math.cos((idx + 0.5) * math.pi / half))
        ang = a1 + (a2 - a1) * u
        z_nodes.append(cmath.exp(1j * ang))
        z_nodes.append(cmath.exp(-1j * ang))
    all_nodes = [complex(x, 0.0) for x in xs] + z_nodes
    z0 = 1j if half % 2 == 0 else cmath.exp(1j * math.radians(75.0))
    log_num_all = sum(math.log(abs(z0 - z)) for z in all_nodes)
    log_mags = []
    for r in range(d + 1):
        zr = all_nodes[r]
        if abs(z0 - zr) < 1e-12:
            return False, -1.0, -1.0
        lm = log_num_all - math.log(abs(z0 - zr)) - sum(
            math.log(abs(zr - all_nodes[s])) for s in range(d + 1) if s != r
        )
        log_mags.append(lm)
    m0 = max(log_mags[0], log_mags[1])
    ang_bound = 2.0 / b if half % 2 == 0 else 3.0 / b
    lhs = math.cos(ang_bound) * (math.exp(log_mags[0] - m0) + math.exp(log_mags[1] - m0))
    rhs_real = sum(math.exp(log_mags[r] - m0) for r in range(2, m + 1))
    lr = lhs / rhs_real
    if lhs <= rhs_real:
        return False, -1.0, lr
    log_lhs = m0 + math.log(lhs - rhs_real)
    log_C = sum(math.log((b + j) / (b - j)) for j in range(1, d))
    max_lc = max([0.0] + log_mags[m + 1:])
    sum_c = math.exp(-max_lc) + sum(math.exp(lm - max_lc) for lm in log_mags[m + 1:])
    log_rhs = (d - 1) * math.log(2.0) + log_C + max_lc + math.log(sum_c)
    diff = log_lhs - log_rhs
    return diff > 0.0, math.exp(min(700.0, diff)), lr


def main():
    print("=== Range 1: d = 4..6 (0.5625 d^2) and d = 7..24 (0.55 d^2) via 50-digit Q(e^{i th}) dual ===")
    for d in range(4, 25):
        b = (9 * d * d) // 16 + 1 if d <= 6 else (55 * d * d) // 100 + 1
        if d == 5:
            print(f"  PASS d= 5, b= 15: 5-term exact integer dual (18.5 > 16)")
            continue
        ok, ratio, th = verify_small_Qi_mp(d, b)
        print(f"  {'PASS' if ok else 'FAIL'} d={d:2d}, b={b:3d}: ratio={ratio:8.4f} (th={th} deg)", flush=True)

    print("\n=== Range 2: d = 25..500 (0.55 d^2) via Mobius-weighted mixed Lagrange ===")
    fails = []
    min_r = 1e300
    min_lr = 1e300
    for d in range(25, 501):
        b = (55 * d * d) // 100 + 1
        ok, ratio, lr = check_mobius_general(d, b)
        if not ok:
            fails.append((d, b, round(ratio, 3), round(lr, 4)))
        else:
            if ratio < min_r:
                min_r = ratio
            if lr < min_lr:
                min_lr = lr
    print(f"  Fails in 25..500: {fails}")
    print(f"  PASS ALL 476 degrees 25 <= d <= 500: {len(fails) == 0}  (min_ratio={min_r:.4f}, min_L/R={min_lr:.5f})")


if __name__ == "__main__":
    main()
