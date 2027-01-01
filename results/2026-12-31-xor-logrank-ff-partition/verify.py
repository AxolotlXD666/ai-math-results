#!/usr/bin/env python3
"""
Standalone zero-dependency (Python 3 standard library only) verification script
for M09: Finite-Field Affine Partitions Refuting Single-Step Greedy Potentials
for the XOR Log-Rank Conjecture.

Checks performed (pure Python stdlib):
  [1] Exact finite-field affine partition V_a = {(a*(v + lam), v) : v in ker(Tr)}
      over F_{2^d} for d = 1..6: verifies pairwise disjointness, exact cover of
      F_2^{2d-1}, and exact nonzero frequency multiplicity in {0, 2}.
  [2] Exact single-step potential drops for f_d and hybrid F_{d,2}: confirms
      Delta(alpha) <= 1 (for f_d) and <= 3/2 (for F_{d,2}) across all nonzero
      hyperplanes, and ||f_hat||_inf growth <= 2^{-d-1}.
"""

import time


# Primitive irreducible polynomials over GF(2) for d = 1..6
IRRED = {
    1: 0b11,        # x + 1
    2: 0b111,       # x^2 + x + 1
    3: 0b1011,      # x^3 + x + 1
    4: 0b10011,     # x^4 + x + 1
    5: 0b100101,    # x^5 + x^2 + 1
    6: 0b1000011,   # x^6 + x + 1
}


def gf_mul(a: int, b: int, d: int, mod: int) -> int:
    res = 0
    while b:
        if b & 1:
            res ^= a
        b >>= 1
        a <<= 1
        if a & (1 << d):
            a ^= mod
    return res


def gf_trace(x: int, d: int, mod: int) -> int:
    res = 0
    cur = x
    for _ in range(d):
        res ^= cur
        cur = gf_mul(cur, cur, d, mod)
    return res & 1


def verify_ff_partition(d: int) -> None:
    mod = IRRED[d]
    N = 1 << d
    lam = next(x for x in range(1, N) if gf_trace(x, d, mod) == 1)
    H = [v for v in range(N) if gf_trace(v, d, mod) == 0]
    assert len(H) == (1 << (d - 1))

    # Build V_a = {(a*(v + lam), v) : v in H}
    seen = set()
    for a in range(N):
        coset = [(gf_mul(a, v ^ lam, d, mod), v) for v in H]
        assert len(set(coset)) == len(H)
        for pt in coset:
            assert pt not in seen, f"Collision at d={d}, a={a}, pt={pt}"
            seen.add(pt)
    assert len(seen) == N * len(H)

    # Check multiplicity of every nonzero frequency (xi, eta) in V_a^perp
    # Linear part of V_a is L_a = {(a*v, v) : v in H}.
    # Inner product via trace: <(xi, eta), (u, v)> = Tr(xi*u) ^ Tr(eta*v).
    # Note: distinct functionals on H are parameterized by eta mod {0, 1}.
    mult_counts = {0: 0, 2: 0}
    # Map H to basis coordinates of F_2^{d-1} to enumerate all dual functionals cleanly
    basis_H = []
    span = {0}
    for v in H:
        if v not in span:
            basis_H.append(v)
            span = span | {s ^ v for s in span}
    assert len(basis_H) == d - 1

    # Enumerate all (xi, eta_bits) != (0, 0)
    for xi in range(N):
        for eta_bits in range(1 << (d - 1)):
            if xi == 0 and eta_bits == 0:
                continue
            hits = 0
            for a in range(N):
                ok = True
                for idx, v in enumerate(basis_H):
                    val = gf_trace(gf_mul(xi, gf_mul(a, v, d, mod), d, mod), d, mod) ^ ((eta_bits >> idx) & 1)
                    if val != 0:
                        ok = False
                        break
                if ok:
                    hits += 1
            assert hits in (0, 2), f"Unexpected multiplicity {hits} at d={d}, xi={xi}, eta={eta_bits}"
            mult_counts[hits] += 1

    expected_zero = (1 << (d - 1)) - 1
    expected_two = N * (N - 1) // 2
    assert mult_counts[0] == expected_zero and mult_counts[2] == expected_two
    print(f"  d={d} (F_{{2^{d}}}, m={N:2d} cosets): exact partition of {len(seen):4d} pts, "
          f"nonzero freq mults = {{0: {mult_counts[0]}, 2: {mult_counts[2]}}} [PASS]")


def check_hyperplane_l1_identity() -> None:
    print("=== [1] Pointwise Hyperplane L1-Drop Identity ===")
    for u in [-3.5, -1.0, 0.0, 0.75, 2.5]:
        for v in [-4.0, -0.5, 0.0, 1.25, 3.0]:
            lhs = abs(u + v) + abs(u - v)
            rhs = 2.0 * (abs(u) + abs(v) - min(abs(u), abs(v)))
            assert abs(lhs - rhs) < 1e-12
    print("  |u + v| + |u - v| = 2(|u| + |v| - min(|u|, |v|)) verified [PASS]")


def fwht(vals: list[float]) -> list[float]:
    n_pts = len(vals)
    a = list(vals)
    step = 1
    while step < n_pts:
        for i in range(0, n_pts, 2 * step):
            for j in range(step):
                u, v = a[i + j], a[i + j + step]
                a[i + j] = u + v
                a[i + j + step] = u - v
        step *= 2
    return [x / n_pts for x in a]


def gf_inv(x: int, d: int, mod: int) -> int:
    assert x != 0
    for y in range(1, 1 << d):
        if gf_mul(x, y, d, mod) == 1:
            return y
    raise ValueError("No inverse")


def verify_exact_hyperplane_folding(d: int, hybrid: bool) -> None:
    """Build actual Boolean truth table of f_d (or F_{d,2}), compute exact FWHT,
    and check EVERY colliding hyperplane direction alpha != 0 on BOTH sides b in {0, 1}."""
    mod = IRRED[d]
    N = 1 << d
    lam = next(x for x in range(1, N) if gf_trace(x, d, mod) == 1)
    H = [v for v in range(N) if gf_trace(v, d, mod) == 0]
    basis_H = []
    span = {0}
    for v in H:
        if v not in span:
            basis_H.append(v)
            span = span | {s ^ v for s in span}
    h_dim = d - 1
    y_bits = 2 * N if hybrid else N
    n_vars = d + h_dim + y_bits
    total = 1 << n_vars

    # Map h_idx -> v in H
    h_vals = []
    for mask in range(1 << h_dim):
        v = 0
        for bit in range(h_dim):
            if (mask >> bit) & 1:
                v ^= basis_H[bit]
        h_vals.append(v)

    tbl = [0.0] * total
    for idx in range(total):
        u = idx & ((1 << d) - 1)
        h_idx = (idx >> d) & ((1 << h_dim) - 1)
        y_mask = idx >> (d + h_dim)
        v = h_vals[h_idx]
        a = gf_mul(u, gf_inv(v ^ lam, d, mod), d, mod)
        if not hybrid:
            bit = (y_mask >> a) & 1
            tbl[idx] = -1.0 if bit else 1.0
        else:
            b1 = (y_mask >> (2 * a)) & 1
            b2 = (y_mask >> (2 * a + 1)) & 1
            tbl[idx] = -1.0 if (b1 & b2) else 1.0

    fhat = fwht(tbl)
    supp = [w for w, c in enumerate(fhat) if abs(c) > 1e-12]
    s = len(supp)
    L = sum(abs(fhat[w]) for w in supp)
    linf = max(abs(fhat[w]) for w in supp)

    if not hybrid:
        assert s == N * N and abs(L - N) < 1e-9 and abs(linf - 1.0 / N) < 1e-9
    else:
        assert s == 3 * N * N + 1 and abs(L - (1.5 * N + 0.5)) < 1e-9 and abs(linf - 0.5) < 1e-9

    # Collect all colliding directions alpha = w1 ^ w2 != 0 (non-colliding directions have 0 drop)
    coll_dirs = set()
    for i in range(len(supp)):
        wi = supp[i]
        for j in range(i + 1, len(supp)):
            coll_dirs.add(wi ^ supp[j])

    max_dL = 0.0
    max_ds = 0
    max_dinf = 0.0
    for alpha in coll_dirs:
        L0 = L1 = 0.0
        s0 = s1 = 0
        inf0 = inf1 = 0.0
        visited = set()
        for w in supp:
            if w in visited:
                continue
            wp = w ^ alpha
            visited.add(w)
            visited.add(wp)
            u_c = fhat[w]
            v_c = fhat[wp]
            c0 = abs(u_c + v_c)
            c1 = abs(u_c - v_c)
            if c0 > 1e-12:
                L0 += c0
                s0 += 1
                if c0 > inf0:
                    inf0 = c0
            if c1 > 1e-12:
                L1 += c1
                s1 += 1
                if c1 > inf1:
                    inf1 = c1
        max_dL = max(max_dL, L - L0, L - L1)
        max_ds = max(max_ds, s - s0, s - s1)
        max_dinf = max(max_dinf, inf0 - linf, inf1 - linf)

    if not hybrid:
        assert max_dL <= 1.0 + 1e-9
        assert max_ds <= (3 * N) // 2
        assert max_dinf <= 1.0 / N + 1e-9
        name = f"f_{d}"
    else:
        assert max_dL <= 1.5 + 1e-9
        assert max_ds <= (9 * N) // 2
        assert max_dinf <= 1.0 / (2 * N) + 1e-9
        name = f"F_{{{d},2}}"
    print(f"  {name:7s} (n={n_vars:2d}, s={s:3d}, L={L:5.1f}): checked {len(coll_dirs):4d} colliding dirs, "
          f"max dL={max_dL:.3f}, max ds={max_ds:2d}, max dLinf={max_dinf:.4f} [PASS]")


def main() -> None:
    t0 = time.time()
    check_hyperplane_l1_identity()
    print("\n=== [2] Exact Finite-Field Affine Partition & Multiplicity-2 Theorem (d = 1..6) ===")
    for d in range(1, 7):
        verify_ff_partition(d)
    print("\n=== [3] Exhaustive Truth-Table FWHT & Single-Sided Hyperplane Folding (f_1..3, F_{1,2}, F_{2,2}) ===")
    for d in (1, 2, 3):
        verify_exact_hyperplane_folding(d, hybrid=False)
    for d in (1, 2):
        verify_exact_hyperplane_folding(d, hybrid=True)
    print(f"\nALL M09 STANDALONE STDLIB VERIFICATIONS PASSED in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
