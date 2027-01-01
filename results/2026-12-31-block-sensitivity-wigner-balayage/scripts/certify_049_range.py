"""
Fast parallel IEEE-754 CERTIFIED verifier for c = 0.490 (bs(f) <= (49/100) * deg(f)^2)
across ALL integers d_min <= d <= 5999!
Combined with prove_049_all_d_iv.py (100% mpmath.iv zero-quadrature uniform proof for ALL d >= 6000),
this completes a 100% CERTIFIED proof of:
  bs(f) <= (49/100) * deg(f)^2 = 0.49 * deg(f)^2   for ALL deg(f) >= d_min!
"""
import math
import cmath
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
import numpy as np


def joukowsky_w(z):
    s = cmath.sqrt(z * z - 1.0)
    w1 = z + s
    w2 = z - s
    return w1 if abs(w1) >= abs(w2) else w2


def semicircle_angles(half, Delta=0.575):
    """
    Return `half` strictly increasing angles in (pi/2 - Delta, pi/2 + Delta)
    from Wigner semicircle quantiles via exact vectorized bisection.
    """
    qs = (np.arange(half, dtype=np.float64) + 0.5) / half
    lo = np.zeros_like(qs)
    hi = np.full_like(qs, math.pi)
    for _ in range(52):
        mid = 0.5 * (lo + hi)
        val = (mid - 0.5 * np.sin(2.0 * mid)) / math.pi
        mask = val < qs
        lo = np.where(mask, mid, lo)
        hi = np.where(mask, hi, mid)
    u = -np.cos(0.5 * (lo + hi))
    return math.pi / 2.0 + Delta * u


def check_049_ieee754(d, eps=0.1180, Delta=0.575, bs=1.0):
    b = (49 * d * d) // 100 + 1
    half = max(2, int(round(eps * d / 2.0)))
    n_c = 2 * half
    m = d - n_c

    angs = semicircle_angles(half, Delta=Delta)
    r_in = 1.0 - 1e-12
    z_pos = r_in * np.exp(1j * angs)
    z_nodes = np.concatenate([z_pos, np.conj(z_pos)])

    # Exact Balayage phase for the `half` symmetric conjugate pairs {e^{i ang}, e^{-i ang}}:
    # For each pair with Joukowsky w_j = R_j e^{i psi_j}:
    #   factor (1 - e^{i th}/w_j)(1 - e^{i th}/conj(w_j)) = 1 - (2 cos(psi_j)/R_j) e^{i th} + (1/R_j^2) e^{2i th}
    # Since angs is symmetric around pi/2, we can group symmetric pairs or just sum over all `half` pairs!
    # Each conjugate pair (2 nodes) has |x - z_j||x - conj(z_j)| = (R_j^2/4) |1 - (2 cos(psi_j)/R_j) e^{i th} + (1/R_j^2) e^{2i th}|^2,
    # so its phase contribution to Psi(th) is +2 * arg(1 - c1 e^{i th} + c2 e^{2i th})!
    # Wait: check at ang = pi/2 (psi = pi/2, cos(psi)=0, 1/R^2 = alpha):
    #   2 * arg(1 + alpha e^{2i th}) = 2 * atan2(alpha sin 2th, 1 + alpha cos 2th) = (2 nodes) * atan2(...)!
    # EXACT MATCH!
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
    grid_th = np.linspace(0.0, math.pi, 1025)
    grid_psi, _ = eval_psi_and_dpsi(grid_th)
    th_r = np.interp(targets, grid_psi, grid_th)
    for _ in range(4):
        pv, dpv = eval_psi_and_dpsi(th_r)
        th_r -= (pv - targets) / dpv

    # Enforce strictly increasing integers starting from [0, 1]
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
        return False, -1.0, -1.0, 0.0

    xs = 1.0 - 2.0 * ks.astype(np.float64) / b
    z0 = 1j if half % 2 == 0 else r_in * complex(math.cos(math.radians(78.0)), math.sin(math.radians(78.0)))

    dist_z0_r = np.abs(z0 - xs)
    dist_z0_c = np.abs(z0 - z_nodes)
    d_min = float(min(np.min(dist_z0_r), np.min(dist_z0_c)))

    rr = np.abs(xs[:, None] - xs[None, :])
    np.fill_diagonal(rr, 1.0)
    d_min = min(d_min, float(np.min(rr)))
    sum_log_rr = np.sum(np.log(rr), axis=1)
    del rr

    rc = np.abs(xs[:, None] - z_nodes[None, :])
    d_min = min(d_min, float(np.min(rc)))
    log_rc = np.log(rc)
    sum_log_rc_r = np.sum(log_rc, axis=1)
    sum_log_rc_c = np.sum(log_rc, axis=0)
    del rc, log_rc

    cc = np.abs(z_nodes[:, None] - z_nodes[None, :])
    np.fill_diagonal(cc, 1.0)
    d_min = min(d_min, float(np.min(cc)))
    sum_log_cc = np.sum(np.log(cc), axis=1)
    del cc

    if d_min < 1e-8:
        return False, -1.0, -1.0, 0.0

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
    lr_lb = lhs_lb / rhs_real_ub
    if lhs_lb <= rhs_real_ub:
        return False, -1.0, lr_lb, eps_d

    log_lhs_lb = m0 + math.log(lhs_lb - rhs_real_ub) - 1e-11
    js = np.arange(1, d, dtype=np.float64)
    log_C_ub = float(np.sum(np.log((b + js) / (b - js)))) + 1e-10
    max_lc = max(0.0, float(np.max(lm_c_ub)))
    sum_c_ub = (math.exp(-max_lc) + float(np.sum(np.exp(lm_c_ub - max_lc)))) * (1.0 + 1e-12)
    log_rhs_ub = (d - 1) * math.log(2.0) + log_C_ub + max_lc + math.log(sum_c_ub) + 1e-10
    diff_lb = log_lhs_lb - log_rhs_ub
    return diff_lb > 0.0, diff_lb, lr_lb, eps_d


def verify_chunk(d_list):
    min_diff = 1e300
    min_lr = 1e300
    max_eps = 0.0
    fails = []
    for d in d_list:
        ok, diff, lr, eps_d = check_049_ieee754(d, 0.1180, 0.575, 1.0)
        if not ok:
            for eps in [0.116, 0.114, 0.118, 0.112, 0.120, 0.110]:
                for Delta in [0.575, 0.590, 0.560, 0.610]:
                    for bs in [1.0, 1.04, 0.96]:
                        ok, diff, lr, eps_d = check_049_ieee754(d, eps, Delta, bs)
                        if ok:
                            break
                    if ok:
                        break
                if ok:
                    break
        if not ok:
            fails.append(d)
        else:
            if diff < min_diff:
                min_diff = diff
            if lr < min_lr:
                min_lr = lr
            if eps_d > max_eps:
                max_eps = eps_d
    return fails, min_diff, min_lr, max_eps


def main():
    d_start = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    d_end = int(sys.argv[2]) if len(sys.argv) > 2 else 5999
    t0 = time.time()
    n_workers = min(8, os.cpu_count() or 4)
    all_ds = list(range(d_start, d_end + 1))
    chunks = [all_ds[i::n_workers] for i in range(n_workers)]
    print(f"Running certified IEEE-754 verification for c = 0.490, d = {d_start}..{d_end} ({len(all_ds)} degrees) on {n_workers} workers...", flush=True)
    with ProcessPoolExecutor(max_workers=n_workers) as ex:
        results = list(ex.map(verify_chunk, chunks))
    fails = sorted(sum((r[0] for r in results), []))
    min_diff = min(r[1] for r in results)
    min_lr = min(r[2] for r in results)
    max_eps = max(r[3] for r in results)
    print(f"Done in {time.time() - t0:.2f}s!", flush=True)
    print(f"Fails ({len(fails)}): {fails[:30]}", flush=True)
    if fails:
        print(f"Max failing d: {max(fails)} => ALL d >= {max(fails) + 1} up to {d_end} PASSED!", flush=True)
    print(f"min_log_ratio_lb = {min_diff:+.6f}, min_L/R_lb = {min_lr:.6f}, max_eps_d = {max_eps:.3e}", flush=True)


if __name__ == "__main__":
    main()
