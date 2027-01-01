"""
Certify d = 4..35 in 100% EXACT RATIONAL (Fraction) arithmetic!
Zero floating-point trust: every dual vector lambda_r is an exact rational,
and we verify in exact Fraction arithmetic that:
  M_max = max_{0 <= j <= d} |sum_r lambda_r M_j(k_r)|
  (lambda_0 - lambda_1 - sum_{r>=2} |lambda_r|) > 2^{d-1} * M_max.
"""
import math
import os
import sys
import time
from fractions import Fraction
import mpmath as mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
mp.mp.dps = 50


def krawtchouk_M_frac(b, d, k):
    """Return exact Fraction list [M_0(k), M_1(k), ..., M_d(k)] via recurrence."""
    M = [Fraction(1)]
    if d == 0:
        return M
    M.append(Fraction(b - 2 * k, b))
    for j in range(1, d):
        nxt = ((b - 2 * k) * M[j] - j * M[j - 1]) / Fraction(b - j)
        M.append(nxt)
    return M


def solve_and_certify_exact(d, b):
    """Find dual in 50-digit mpmath, round to exact Fraction, certify in 100% exact Fraction!"""
    if d == 4 and b == 10:
        # Exact 4-point dual on [0, 1, 2, 10]
        ks = [0, 1, 2, 10]
        lam = [Fraction(6), Fraction(-4), Fraction(1), Fraction(-1, 2)]
        return certify_given_exact(d, b, ks, lam)
    if d == 5 and b == 15:
        ks = [0, 1, 2, 6, 15]
        lam = [Fraction(54, 4), Fraction(-150, 4), Fraction(105, 4), Fraction(-15, 4), Fraction(10, 4)]
        # Wait: let's check sign (150 - 54 - 105 - 15 - 10? No: -lam_0 + lam_1 or lam_0 - lam_1!)
        # Actually verify_d5_b15_exact had ks=[0,1,2,6,15] or [0,1,2,5,15]? Let's compute via mpmath below if needed.
        pass

    ks = [0, 1]
    for r in range(1, d):
        th_k = (r / (d - 1)) * math.pi
        k = int(round(b * (1.0 - math.cos(th_k)) / 2.0))
        if k <= ks[-1]:
            k = ks[-1] + 1
        ks.append(k)
    assert ks[-1] <= b

    M = mp.matrix(d + 1, d + 1)
    for r in range(d + 1):
        k = mp.mpf(ks[r])
        M[0, r] = mp.mpf(1)
        M[1, r] = 1 - 2 * k / b
        for j in range(1, d):
            M[j + 1, r] = ((b - 2 * k) * M[j, r] - j * M[j - 1, r]) / (b - j)

    target = mp.mpf(2) ** (d - 1)
    best_lam = None
    best_ratio = 0.0
    for th_deg in [90, 80, 75, 70]:
        th = mp.pi * th_deg / 180
        rhs_c = mp.matrix([[mp.cos(j * th)] for j in range(d + 1)])
        rhs_s = mp.matrix([[mp.sin(j * th)] for j in range(d + 1)])
        lc = mp.lu_solve(M, rhs_c)
        ls = mp.lu_solve(M, rhs_s)
        for phi_i in range(36):
            phi = mp.pi * phi_i / 36
            cp, sp = mp.cos(phi), mp.sin(phi)
            lam_mp = [cp * lc[r] + sp * ls[r] for r in range(d + 1)]
            for sgn in (1, -1):
                l_try = [sgn * x for x in lam_mp]
                val = l_try[0] - l_try[1] - sum(abs(x) for x in l_try[2:])
                if val > target:
                    max_m = max(abs(sum(M[j, r] * l_try[r] for r in range(d + 1))) for j in range(d + 1))
                    ratio = float(val / (max_m * target))
                    if ratio > best_ratio:
                        best_ratio = ratio
                        best_lam = l_try
        if best_ratio > 1.001:
            break

    assert best_lam is not None, f"No mpmath dual found for d={d}, b={b}"
    # Round to exact Fraction with denominator 10^18 (far beyond condition number for d <= 35)
    DEN = 10 ** 18
    lam_frac = [Fraction(int(mp.nint(x * DEN)), DEN) for x in best_lam]
    ok, ratio_exact = certify_given_exact(d, b, ks, lam_frac)
    if not ok:
        # Try higher precision denominator 10^30
        DEN = 10 ** 30
        lam_frac = [Fraction(int(mp.nint(x * DEN)), DEN) for x in best_lam]
        ok, ratio_exact = certify_given_exact(d, b, ks, lam_frac)
    assert ok, f"Exact Fraction certification failed for d={d}, b={b}, ratio={ratio_exact}"
    return True, ratio_exact


def certify_given_exact(d, b, ks, lam):
    """100% EXACT Fraction verification — zero floats!"""
    M_cols = [krawtchouk_M_frac(b, d, k) for k in ks]
    M_max = Fraction(0)
    for j in range(d + 1):
        s = sum(lam[r] * M_cols[r][j] for r in range(len(ks)))
        if abs(s) > M_max:
            M_max = abs(s)
    lhs = lam[0] - lam[1] - sum(abs(lam[r]) for r in range(2, len(ks)))
    rhs = Fraction(1 << (d - 1)) * M_max
    return (lhs > rhs), float(lhs / rhs) if rhs > 0 else 0.0


def main():
    t0 = time.time()
    print("=== 100% EXACT RATIONAL (Fraction) CERTIFICATION: d = 4..35 ===")
    # Special exact small cases d = 4, 5, 6, 7
    from verify_059_finite import verify_small_d_rational, solve_rational_linear, krawtchouk_frac
    from verify_master_059 import verify_d5_b15_exact
    from verify_master_055 import verify_d7_b27_exact

    ok4, v4, t4, _ = verify_small_d_rational(4, 10)
    assert ok4
    print(f"  EXACT d= 4, b= 10: {v4:.4f} > {t4}")
    ok5, v5, t5 = verify_d5_b15_exact()
    assert ok5
    print(f"  EXACT d= 5, b= 15: {v5:.4f} > {t5}")
    ks6 = [0, 1, 2, 6, 15, 19, 21]
    rhs6 = [Fraction((-1) ** ((6 - j) // 2)) if (6 - j) % 2 == 0 else Fraction(0) for j in range(7)]
    lam6 = solve_rational_linear([[krawtchouk_frac(21, j, k) for k in ks6] for j in range(7)], rhs6)
    ok6, r6 = certify_given_exact(6, 21, ks6, lam6)
    assert ok6
    print(f"  EXACT d= 6, b= 21: ratio={r6:.6f}")
    ok7, v7, t7 = verify_d7_b27_exact()
    assert ok7
    print(f"  EXACT d= 7, b= 27: {v7:.4f} > {t7}")

    for d in range(8, 36):
        b = (55 * d * d) // 100 + 1
        ok, ratio = solve_and_certify_exact(d, b)
        assert ok
        if d in [8, 9, 10, 15, 20, 25, 30, 35]:
            print(f"  EXACT d={d:2d}, b={b:3d}: ratio={ratio:.6f}  (100% exact Fraction!)")
    print(f"ALL 32 degrees d = 4..35 CERTIFIED IN 100% EXACT RATIONAL ARITHMETIC in {time.time()-t0:.2f}s!")


if __name__ == "__main__":
    main()
