#!/usr/bin/env python3
"""Standalone verification script for P94 (nu2-Toeplitz factor period profile).

Checks:
  A. 2-adic valuation trichotomy (nu2(j + p)).
  B. Scaled mismatch criterion M_t(m).
  C. Gap-to-period-length relation L_f(p) = p + 2^t * G - 1 on finite prefix.
  D. Theorem 1: B_t = N_{>=1} => G = 1, L_f(p) = p + 2^t - 1 (f(s) = s + 1 and injective f).
  E. Theorem 2: B_t = odd positive integers => G = 3, L_f(p) = p + 3*2^t - 1, plus mod-16 witness table.
  F. Theorem 3: B_t = empty => global 2^t-periodicity.
  G. Counterexample f3(s) = s mod 3: L(2) = 7 (witness i=13, l=7), L(6) = 9 (witness i=9, l=9),
     and gap-covering invariants block_three_m1 / block_two_m3.
  H. Numerical exploration of m-independence for all 32 subsets B_t <= {1..5} (non-proof support).

Uses only Python 3 standard library and writes no files to disk.
"""
import itertools
import json
import sys

N = 1 << 13  # 8192


def nu2(n: int) -> int:
    c = 0
    while n % 2 == 0:
        n //= 2
        c += 1
    return c


def build_word(f, n: int = N):
    return [f(nu2(j)) for j in range(1, n + 1)]


def has_period_at(f, p: int, i: int, length: int) -> bool:
    for k in range(length - p):
        if f(nu2(i + k)) != f(nu2(i + k + p)):
            return False
    return True


def max_period_len_prefix(w, p: int) -> int:
    n = len(w)
    if p >= n:
        return n
    bad = [j for j in range(1, n - p + 1) if w[j - 1] != w[j + p - 1]]
    if not bad:
        return n
    best = 0
    prev = 0
    for j in bad + [n - p + 1]:
        best = max(best, j - prev - 1)
        prev = j
    return p + best


def in_Mset(f, t: int, m: int, y: int) -> bool:
    if y % 2 == 0:
        return f(t + nu2(y)) != f(t)
    return f(t + nu2(y + m)) != f(t)


def max_gap_M(f, t: int, m: int, ymax: int):
    pts = [0] + [y for y in range(1, ymax) if in_Mset(f, t, m, y)]
    if len(pts) < 2:
        return None
    return max(b - a for a, b in zip(pts, pts[1:]))


def main() -> int:
    report = {"all_ok": True}

    # A: nu2 trichotomy
    bad_a = 0
    for j in range(1, 300):
        for p in range(1, 150):
            s, t, r = nu2(j), nu2(p), nu2(j + p)
            ok = (r == s) if s < t else ((r == t) if s > t else (r >= t + 1))
            if not ok:
                bad_a += 1
    report["A_nu2_trichotomy"] = {"checked": 299 * 149, "violations": bad_a}
    report["all_ok"] &= (bad_a == 0)

    # B: scaled mismatch criterion
    f_test = lambda s: (s * s + 3) % 5
    bad_b = 0
    for t in (0, 1, 2):
        for m in range(1, 40, 2):
            for y in range(1, 150):
                j = (1 << t) * y
                p = (1 << t) * m
                lhs = f_test(nu2(j)) != f_test(nu2(j + p))
                rhs = in_Mset(f_test, t, m, y)
                if lhs != rhs:
                    bad_b += 1
    report["B_scaled_criterion"] = {"violations": bad_b}
    report["all_ok"] &= (bad_b == 0)

    # C: gap formula L_f(p) = p + 2^t * G - 1 on prefix (both odd and even p)
    c_violations = {}
    for name, ff, expected_G in (
        ("ruler_s_plus_1", lambda s: s + 1, 1),
        ("period_doubling_mod2", lambda s: s % 2, 3),
    ):
        w = build_word(ff, N)
        bad_c = 0
        for p in range(1, 150):
            t = nu2(p)
            m = p >> t
            ymax = (N - p) // (1 << t)
            g = max_gap_M(ff, t, m, ymax)
            if g != expected_G:
                bad_c += 1
                continue
            pred = p + (expected_G << t) - 1
            got = max_period_len_prefix(w, p)
            if got != pred:
                bad_c += 1
        c_violations[name] = bad_c
        report["all_ok"] &= (bad_c == 0)
    report["C_exact_profile_prefix"] = c_violations

    # D: Theorem 1 (B_t = N_{>=1})
    d_vals = {}
    for name, ff in (("id", lambda s: s), ("affine_3s_plus_1", lambda s: 3 * s + 1)):
        vals = {max_gap_M(ff, t, m, 2048) for t in (0, 1, 2) for m in range(1, 40, 2)}
        d_vals[name] = sorted(vals)
    report["D_theorem1_G"] = d_vals
    report["all_ok"] &= (d_vals["id"] == [1] and d_vals["affine_3s_plus_1"] == [1])

    # E: Theorem 2 (B_t = odd positive integers) and mod-16 witness table
    e_vals = sorted(
        {max_gap_M(lambda s: s % 2, t, m, 2048) for t in (0, 1, 2) for m in range(1, 40, 2)}
    )
    table = {1: 2, 3: 15, 5: 14, 7: 3, 9: 2, 11: 15, 13: 14, 15: 3}
    bad_e = 0
    for r, y in table.items():
        for m in range(r, 2000, 16):
            def val(z):
                return nu2(z) if z % 2 == 0 else nu2(z + m)
            tup = (val(y), val(y + 1), val(y + 2), val(y + 3))
            if tup not in {(1, 2, 2, 1), (1, 4, 2, 1), (1, 2, 4, 1)}:
                bad_e += 1
            if not (tup[0] % 2 == 1 and tup[1] % 2 == 0 and tup[2] % 2 == 0 and tup[3] % 2 == 1):
                bad_e += 1
    report["E_theorem2"] = {"G_values": e_vals, "mod16_table_violations": bad_e}
    report["all_ok"] &= (e_vals == [3] and bad_e == 0)

    # F: Theorem 3 (degenerate B_t = empty => 2^t-periodic)
    bad_f = 0
    for t in (0, 1, 2, 3):
        ff = lambda s, t=t: min(s, t)
        per = 1 << t
        for j in range(1, 2000):
            if ff(nu2(j + per)) != ff(nu2(j)):
                bad_f += 1
    w_const = build_word(lambda s: 7, N)
    ok_const = (max_period_len_prefix(w_const, 2) == N)
    report["F_theorem3_degenerate"] = {"periodicity_violations": bad_f, "const_L2_eq_N": ok_const}
    report["all_ok"] &= (bad_f == 0 and ok_const)

    # G: Counterexample f3(s) = s mod 3
    f3 = lambda s: s % 3
    w3 = build_word(f3, N)
    l2 = max_period_len_prefix(w3, 2)
    l6 = max_period_len_prefix(w3, 6)
    wit_m1 = has_period_at(f3, 2, 13, 7)
    wit_m3 = has_period_at(f3, 6, 9, 9)
    b3_bad = sum(
        1
        for y in range(1, 4096)
        if not (in_Mset(f3, 1, 1, y) or in_Mset(f3, 1, 1, y + 1) or in_Mset(f3, 1, 1, y + 2))
    )
    b2_bad = sum(
        1
        for y in range(1, 4096)
        if not (in_Mset(f3, 1, 3, y) or in_Mset(f3, 1, 3, y + 1))
    )
    ok_g = (l2 == 7 and l6 == 9 and wit_m1 and wit_m3 and b3_bad == 0 and b2_bad == 0)
    report["G_counterexample_mod3"] = {
        "L(2)": l2,
        "L(6)": l6,
        "L(2)-2": l2 - 2,
        "L(6)-6": l6 - 6,
        "witness_i13_l7": wit_m1,
        "witness_i9_l9": wit_m3,
        "block3_m1_violations": b3_bad,
        "block2_m3_violations": b2_bad,
    }
    report["all_ok"] &= ok_g

    # H: Numerical support for m-independence (finite subsets B <= {1..5})
    ms = list(range(1, 24, 2))
    agree = 0
    total = 1 << 5
    for bits in itertools.product([0, 1], repeat=5):
        B = {i + 1 for i, b in enumerate(bits) if b}
        gs = {max_gap_M(lambda s, B=B: (0 if s in B else 1), 0, m, 2048) for m in ms}
        indep = (len(gs) == 1)
        pred = (len(B) == 0) or (1 in B and 2 not in B)
        if indep == pred:
            agree += 1
    report["H_m_independence_numeric_only"] = {"agreement": f"{agree}/{total}"}

    print(json.dumps(report, indent=2, sort_keys=True))
    return 0 if report["all_ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
