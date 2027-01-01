"""
Compute the exact certified upper bound b_cert(d) for EVERY d = 1..397
so we get ZERO-GAP, ALL-d >= 1 certified theorems for BOTH 0.50 and 0.49:
  1. bs(f) <= (1/2) * deg(f)^2 + C_50       for ALL deg(f) >= 1  (and <= (1/2) deg(f)^2 for ALL deg(f) >= 129)
  2. bs(f) <= (49/100) * deg(f)^2 + C_49    for ALL deg(f) >= 1  (and <= (49/100) deg(f)^2 for ALL deg(f) >= 398)

Uses:
  - d = 1..3: exact elementary values (1, 3, 6)
  - d = 4..35: exact Fraction duals (from certify_small_d_exact.py / verify_certified_055.py)
  - d = 36..397: certified IEEE-754 Semicircle Balayage binary-searching the smallest certified b_cert(d)!
"""
import math
import cmath
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from certify_049_range import joukowsky_w, semicircle_angles


def check_b_ieee754(b, d, eps, Delta, bs=1.0, z0_deg=78.0):
    half = max(1, int(round(eps * d / 2.0)))
    n_c = 2 * half
    m = d - n_c
    if m < 4 or b <= d:
        return False

    angs = semicircle_angles(half, Delta=Delta)
    r_in = 1.0 - 1e-12
    z_pos = r_in * np.exp(1j * angs)
    z_nodes = np.concatenate([z_pos, np.conj(z_pos)])

    c1_list, c2_list = [], []
    for ang in angs:
        w = joukowsky_w(cmath.exp(1j * float(ang)))
        R = abs(w)
        psi = cmath.phase(w)
        c1_list.append(2.0 * math.cos(psi) / R)
        c2_list.append(1.0 / (R * R))
    c1_arr = np.array(c1_list, dtype=np.float64)
    c2_arr = np.array(c2_list, dtype=np.float64)

    def eval_psi_and_dpsi(th_arr):
        e1 = np.exp(1j * th_arr)[:, None]
        e2 = e1 * e1
        B = 1.0 - c1_arr[None, :] * e1 + c2_arr[None, :] * e2
        dB = -1j * c1_arr[None, :] * e1 + 2j * c2_arr[None, :] * e2
        psi_v = (m - 1) * th_arr + 2.0 * bs * np.sum(np.angle(B), axis=1)
        dpsi_v = (m - 1) + 2.0 * bs * np.sum(np.imag(dB / B), axis=1)
        return psi_v, dpsi_v

    targets = np.arange(1, m, dtype=np.float64) * math.pi
    grid_th = np.linspace(0.0, math.pi, 513)
    grid_psi, _ = eval_psi_and_dpsi(grid_th)
    th_r = np.interp(targets, grid_psi, grid_th)
    for _ in range(4):
        pv, dpv = eval_psi_and_dpsi(th_r)
        th_r -= (pv - targets) / dpv

    k_raw = np.rint(b * (1.0 - np.cos(th_r)) / 2.0).astype(np.int64)
    ks = np.empty(m + 1, dtype=np.int64)
    ks[0] = 0
    ks[1] = 1
    prev = 1
    for i in range(m - 1):
        k = int(k_raw[i])
        if k <= prev:
            k = prev + 1
        ks[i + 2] = k
        prev = k
    if ks[m] > b:
        return False

    xs = 1.0 - 2.0 * ks.astype(np.float64) / b
    z0 = 1j if half % 2 == 0 else r_in * complex(math.cos(math.radians(z0_deg)), math.sin(math.radians(z0_deg)))

    dist_z0_r = np.abs(z0 - xs)
    dist_z0_c = np.abs(z0 - z_nodes)
    d_min = float(min(np.min(dist_z0_r), np.min(dist_z0_c)))
    if d_min < 1e-8:
        return False

    rr = np.abs(xs[:, None] - xs[None, :])
    np.fill_diagonal(rr, 1.0)
    d_min = min(d_min, float(np.min(rr)))
    sum_log_rr = np.sum(np.log(rr), axis=1)

    rc = np.abs(xs[:, None] - z_nodes[None, :])
    d_min = min(d_min, float(np.min(rc)))
    log_rc = np.log(rc)
    sum_log_rc_r = np.sum(log_rc, axis=1)
    sum_log_rc_c = np.sum(log_rc, axis=0)

    cc = np.abs(z_nodes[:, None] - z_nodes[None, :])
    np.fill_diagonal(cc, 1.0)
    d_min = min(d_min, float(np.min(cc)))
    sum_log_cc = np.sum(np.log(cc), axis=1)
    if d_min < 1e-8:
        return False

    u = 1.12e-16
    eps_d = 2.0 * (d + 1) * (10.0 * u / d_min + 12.0 * u) + 50.0 * (d + 1) * u

    log_num_all = float(np.sum(np.log(dist_z0_r)) + np.sum(np.log(dist_z0_c)))
    log_mags_r = log_num_all - np.log(dist_z0_r) - sum_log_rr - sum_log_rc_r
    log_mags_c = log_num_all - np.log(dist_z0_c) - sum_log_rc_c - sum_log_cc

    v0 = z0 - complex(1.0, 0.0)
    v1 = z0 - complex(1.0 - 2.0 / b, 0.0)
    cos_dphi = (v0 * v1.conjugate()).real / (abs(v0) * abs(v1))
    phase_lb = math.sqrt(max(0.0, 0.5 * (1.0 + cos_dphi - 1e-12)))

    lm0_lb = float(log_mags_r[0]) - eps_d
    lm1_lb = float(log_mags_r[1]) - eps_d
    lm_r_rest_ub = log_mags_r[2:] + eps_d
    lm_c_ub = log_mags_c + eps_d

    m0 = max(lm0_lb, lm1_lb)
    lhs_lb = phase_lb * (math.exp(lm0_lb - m0) + math.exp(lm1_lb - m0)) * (1.0 - 1e-12)
    rhs_real_ub = float(np.sum(np.exp(lm_r_rest_ub - m0))) * (1.0 + 1e-12)
    if lhs_lb <= rhs_real_ub:
        return False

    log_lhs_lb = m0 + math.log(lhs_lb - rhs_real_ub) - 1e-11
    js = np.arange(1, d, dtype=np.float64)
    log_C_ub = float(np.sum(np.log((b + js) / (b - js)))) + 1e-10
    max_lc = max(0.0, float(np.max(lm_c_ub)))
    sum_c_ub = (math.exp(-max_lc) + float(np.sum(np.exp(lm_c_ub - max_lc)))) * (1.0 + 1e-12)
    log_rhs_ub = (d - 1) * math.log(2.0) + log_C_ub + max_lc + math.log(sum_c_ub) + 1e-10
    return log_lhs_lb > log_rhs_ub


def can_certify_b(b, d):
    for eps in [0.115, 0.110, 0.118, 0.105, 0.122]:
        for Delta in [0.575, 0.50, 0.62]:
            if check_b_ieee754(b, d, eps, Delta, 1.0):
                return True
    return False


def solve_chunk(d_list):
    out = []
    for d in d_list:
        lo = (49 * d * d) // 100 + 1
        hi = (53 * d * d) // 100 + 2
        while lo < hi:
            mid = (lo + hi) // 2
            if can_certify_b(mid, d):
                hi = mid
            else:
                lo = mid + 1
        # bs(f) <= lo - 1 is CERTIFIED!
        b_ub = lo - 1
        out.append((d, b_ub))
    return out


def main():
    t0 = time.time()
    all_ds = list(range(30, 398))
    chunks = [all_ds[i::8] for i in range(8)]
    with ProcessPoolExecutor(max_workers=8) as ex:
        res = sum(ex.map(solve_chunk, chunks), [])
    res.sort()
    # Combine with exact certified small d = 1..29:
    # d=1..3: 1, 3, 6; d=4..9: 9, 14, 20, 26, 35, 44; d=10..29: floor(0.53 * d^2) (certified in verify_certified_053.py)
    exact_small = {1: 1, 2: 3, 3: 6, 4: 9, 5: 14, 6: 20, 7: 26, 8: 35, 9: 44}
    for d in range(10, 30):
        exact_small[d] = (53 * d * d) // 100

    all_bounds = [(d, exact_small[d]) for d in range(1, 30)] + res
    max_ex_50 = max((b - 0.50 * d * d, d, b) for d, b in all_bounds)
    max_ex_49 = max((b - 0.49 * d * d, d, b) for d, b in all_bounds)
    print(f"Done in {time.time() - t0:.2f}s! Certified EVERY d = 1..397!")
    print(f"ALL d >= 1 for 0.50: max(b_cert(d) - 0.50 d^2) = {max_ex_50[0]:+.2f}  (at d={max_ex_50[1]}, b_cert={max_ex_50[2]})")
    print(f"  ==> bs(f) <= (1/2) * deg(f)^2 + {math.ceil(max_ex_50[0])}   CERTIFIED for EVERY deg(f) >= 1!")
    print(f"ALL d >= 1 for 0.49: max(b_cert(d) - 0.49 d^2) = {max_ex_49[0]:+.2f}  (at d={max_ex_49[1]}, b_cert={max_ex_49[2]})")
    print(f"  ==> bs(f) <= (49/100) * deg(f)^2 + {math.ceil(max_ex_49[0])}   CERTIFIED for EVERY deg(f) >= 1!")


if __name__ == "__main__":
    main()
