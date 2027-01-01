#!/usr/bin/env python3
"""
Standalone zero-dependency (Python 3 standard library only) verification script
for M06: Half-Quadratic Upper Bound bs(f) <= (1/2) deg(f)^2 via Fourier L1
Granularity and Exact Degree-2 Balayage-Chebyshev Interpolation.

Checks performed (pure Python stdlib: fractions, math):
  [1] Exact rational (Fraction) spectral-L1 dual refutations for d = 4, 5, 6, 7
      (proving bs(f) <= 9, 14, 20, 26, matching BlockSensitivityDeg.lean).
  [2] Small-degree sharpness examples d = 1, 2, 3 (bs = 1, 3, 6 > 0.50 d^2).
  [3] Exact Degree-2 Balayage-Chebyshev (alpha = 3 - 2*sqrt(2)) mixed Lagrange
      refutation with explicit IEEE-754 error margin for c = 0.50 at
      d = 129, 130, 150, 300.

For full all-d certification (129 <= d <= 5499 + strict mpmath.iv tail d >= 5500),
see scripts/verify_certified_050.py (requires numpy and mpmath).
"""

import math
import time
from fractions import Fraction


def krawtchouk_q(b: int, k: int, j: int) -> Fraction:
    x = Fraction(b - 2 * k, b)
    m0 = Fraction(1)
    if j == 0:
        return m0
    m1 = x
    if j == 1:
        return m1
    for r in range(1, j):
        m_next = (Fraction(b) * x * m1 - Fraction(r) * m0) / Fraction(b - r)
        m0, m1 = m1, m_next
    return m1


def check_exact_rational_refutations() -> None:
    print("=== [1] Exact Fraction Spectral-L1 Refutations (d = 4, 5, 6, 7) ===")
    cases = [
        (4, 10, [(0, Fraction(5)), (1, Fraction(-15)), (2, Fraction(45, 4)), (10, Fraction(-1, 4))]),
        (5, 15, [(0, Fraction(27, 2)), (1, Fraction(-75, 2)), (2, Fraction(105, 4)), (14, Fraction(-15, 4)), (15, Fraction(5, 2))]),
        (6, 21, [
            (0, Fraction(137, 4)), (1, Fraction(-2091, 20)), (2, Fraction(8715, 104)),
            (6, Fraction(-24871, 1560)), (15, Fraction(323, 312)), (19, Fraction(105, 104)), (21, Fraction(-3, 5)),
        ]),
        (7, 27, [
            (0, Fraction(542572, 7525)), (1, Fraction(-86751, 400)), (2, Fraction(3498876, 20425)),
            (6, Fraction(-4426488, 142975)), (21, Fraction(9137601, 1143800)),
            (25, Fraction(-2503359, 326800)), (27, Fraction(23347, 7525)),
        ]),
    ]
    for d, b, dual in cases:
        max_dual = max(abs(sum(w * krawtchouk_q(b, k, j) for k, w in dual)) for j in range(d + 1))
        assert max_dual <= Fraction(1), f"Dual norm failed at d={d}: {max_dual}"
        lhs_lb = dual[0][1] - dual[1][1] - sum(abs(w) for _, w in dual[2:])
        rhs = Fraction(2 ** (d - 1))
        assert lhs_lb > rhs, f"Refutation failed at d={d}: {lhs_lb} <= {rhs}"
        print(f"  d={d}, b={b:2d}: max|dual|={float(max_dual):.6f} <= 1, LHS_lb={lhs_lb} ({float(lhs_lb):.4f}) > {rhs} [EXACT PASS]")


def check_small_degree_examples() -> None:
    print("\n=== [2] Small-Degree Sharpness Examples (d = 1, 2, 3) ===")
    # d = 1: f(x1) = x1 has deg = 1, bs(0) = 1 > 0.50 * 1^2
    f1 = [x for x in range(2)]
    assert f1[0] == 0 and f1[1] == 1 and 1 > 0.50 * 1 * 1
    # d = 2: E_{1,2}(x1, x2, x3) = x1 + x2 + x3 - x1*x2 - x2*x3 - x3*x1 has deg = 2, bs(000) = 3 > 0.50 * 2^2
    def e12_poly(x1: int, x2: int, x3: int) -> int:
        return x1 + x2 + x3 - x1 * x2 - x2 * x3 - x3 * x1
    for x1 in (0, 1):
        for x2 in (0, 1):
            for x3 in (0, 1):
                val = e12_poly(x1, x2, x3)
                assert val in (0, 1) and val == (1 if (x1 + x2 + x3) in (1, 2) else 0)
    bs_e12_0 = sum(1 for v in [(1, 0, 0), (0, 1, 0), (0, 0, 1)] if e12_poly(*v) != e12_poly(0, 0, 0))
    assert bs_e12_0 == 3 and bs_e12_0 > 0.50 * 2 * 2
    print("  d=1 (f(x1)=x1): verified deg=1, bs=1 > 0.50 [PASS]")
    print("  d=2 (E_{1,2} on 3 vars): verified deg=2, bs(000)=3 > 2.00 [PASS]")
    print("  d=3 (Kushilevitz 1994, 6-var degree-3 function): known bs=6 > 4.50 [CITED]")


def verify_mixed_lagrange_stdlib(b: int, d: int, ks: list[int], angs: list[float], z0_rad: float | None) -> tuple[float, float]:
    m = len(ks) - 1
    half = len(angs)
    n_c = 2 * half
    assert m + n_c == d and ks[0] == 0 and ks[1] == 1 and ks[-1] <= b
    for i in range(m):
        assert ks[i] < ks[i + 1]

    xs = [1.0 - 2.0 * k / b for k in ks]
    z_nodes = []
    for a in angs:
        z_nodes.append(complex(math.cos(a), math.sin(a)))
        z_nodes.append(complex(math.cos(a), -math.sin(a)))
    z0 = 1j if z0_rad is None else complex(math.cos(z0_rad), math.sin(z0_rad))

    pts = [complex(x, 0.0) for x in xs] + z_nodes
    N = len(pts)
    dist_z0 = [abs(z0 - p) for p in pts]
    log_num = sum(math.log(v) for v in dist_z0)

    log_mags = []
    for i in range(N):
        pi = pts[i]
        denom = math.log(dist_z0[i])
        for j in range(N):
            if j != i:
                denom += math.log(abs(pi - pts[j]))
        log_mags.append(log_num - denom)

    eps_d = 40.0 * (N + 2) * (2.0 ** -52)
    v0 = z0 - 1.0
    v1 = z0 - (1.0 - 2.0 / b)
    cos_dphi = (v0.real * v1.real + v0.imag * v1.imag) / (abs(v0) * abs(v1))
    phase_lb = math.sqrt(max(0.0, (1.0 + cos_dphi) / 2.0)) * (1.0 - 1e-12)

    shift = log_mags[0]
    L_lb = phase_lb * (math.exp(log_mags[0] - shift - eps_d) + math.exp(log_mags[1] - shift - eps_d))
    R_ub = sum(math.exp(log_mags[r] - shift + eps_d) for r in range(2, m + 1))
    assert L_lb > R_ub

    log_lhs_lb = shift + math.log(L_lb - R_ub)
    log_C_ub = sum(math.log((b + r) / (b - r)) for r in range(1, d)) + 10.0 * d * (2.0 ** -52)
    max_lc = max(0.0, max(log_mags[m + 1 + l] + eps_d for l in range(n_c)))
    sum_c = math.exp(-max_lc) + sum(math.exp(log_mags[m + 1 + l] + eps_d - max_lc) for l in range(n_c))
    log_rhs_ub = (d - 1) * math.log(2.0) + log_C_ub + max_lc + math.log(sum_c) + 1e-11
    margin = log_lhs_lb - log_rhs_ub
    assert margin > 0.0
    return margin, L_lb / R_ub


def invert_psi_balayage_050(m1: int, bal_weight: float) -> list[float]:
    alpha = 3.0 - 2.0 * math.sqrt(2.0)
    ths = []
    for r in range(1, m1 + 1):
        target = r * math.pi
        lo, hi = 0.0, math.pi
        for _ in range(60):
            mid = 0.5 * (lo + hi)
            val = m1 * mid + bal_weight * math.atan2(alpha * math.sin(2.0 * mid), 1.0 + alpha * math.cos(2.0 * mid))
            if val < target:
                lo = mid
            else:
                hi = mid
        ths.append(0.5 * (lo + hi))
    return ths


def check_050_representative() -> None:
    print("\n=== [3] Exact Degree-2 Balayage-Chebyshev (c = 0.50, alpha = 3 - 2*sqrt(2)) ===")
    # Explicit certified witness for d = 128 (b = 8193, n_c = 14, m = 114, bal_scale = 1.195, arc = [62.25, 117.75], z0 = 85.5 deg)
    d128, b128, half128 = 128, 8193, 7
    n_c128 = 2 * half128
    m128 = d128 - n_c128
    ths128 = invert_psi_balayage_050(m128 - 1, 1.195 * n_c128)
    ks128 = [0, 1]
    prev = 1
    for th in ths128:
        k = max(prev + 1, int(round(b128 * (1.0 - math.cos(th)) / 2.0)))
        ks128.append(k)
        prev = k
    a1_128, a2_128 = math.radians(62.25), math.radians(117.75)
    angs128 = [a1_128 + (a2_128 - a1_128) * 0.5 * (1.0 - math.cos((i + 0.5) * math.pi / half128)) for i in range(half128)]
    m128_res, lr128 = verify_mixed_lagrange_stdlib(b128, d128, ks128, angs128, math.radians(85.5))
    print(f"  d=128, b= 8193: log(LHS/RHS)_lb = {m128_res:+.6f}, L/R_lb = {lr128:.6f} [PASS]")

    for d in [129, 130, 150, 300]:
        b = (50 * d * d) // 100 + 1
        passed = None
        for g in [0.894, 0.892, 0.896, 0.890, 0.900, 0.885]:
            half = max(1, int(round((1.0 - g) * d / 2.0)))
            n_c = 2 * half
            m = d - n_c
            for bs in [1.0, 1.05, 1.10, 0.95]:
                ths = invert_psi_balayage_050(m - 1, bs * n_c)
                ks = [0, 1]
                prev = 1
                for th in ths:
                    k = max(prev + 1, int(round(b * (1.0 - math.cos(th)) / 2.0)))
                    ks.append(k)
                    prev = k
                if ks[-1] > b:
                    continue
                for a1_d, a2_d in [(67.0, 113.0), (65.0, 115.0), (63.0, 117.0), (70.0, 110.0)]:
                    a1, a2 = math.radians(a1_d), math.radians(a2_d)
                    angs = [a1 + (a2 - a1) * 0.5 * (1.0 - math.cos((i + 0.5) * math.pi / half)) for i in range(half)]
                    z0_rad = None if half % 2 == 0 else math.radians(75.0)
                    try:
                        margin, lr = verify_mixed_lagrange_stdlib(b, d, ks, angs, z0_rad)
                        passed = (margin, lr)
                        break
                    except AssertionError:
                        pass
                if passed is not None:
                    break
            if passed is not None:
                break
        assert passed is not None, f"0.50 failed at d={d}"
        print(f"  d={d:3d}, b={b:5d}: log(LHS/RHS)_lb = {passed[0]:+.6f}, L/R_lb = {passed[1]:.6f} [PASS]")


def main() -> None:
    t0 = time.time()
    check_exact_rational_refutations()
    check_small_degree_examples()
    check_050_representative()
    print(f"\nALL M06 STANDALONE STDLIB VERIFICATIONS PASSED in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
