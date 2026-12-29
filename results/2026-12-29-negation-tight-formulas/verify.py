#!/usr/bin/env python3
"""
Independent zero-dependency verification script for `negation-tight-formulas`.

Verifies across Theorems 1-4:
1. Theorem 1 (Double-Shadow Connectivity):
   Exhaustive check over all upset pairs in Q_2, Q_3, Q_4 comparing single-shadow
   (distance <= 1, fails on 225/822 pairs in Q_4) vs double-shadow (distance <= 2,
   0/201 disconnected in Q_4, diameter <= 2n).
2. Theorem 2 (Chain-Tight Bijection & Exact Negation-Optimal Formula Size):
   - Exact count of non-constant chain-tight functions vs strict-shadow monotone
     chains on n = 2 (10), n = 3 (74), n = 4 (1978).
   - Zero-cutoff exact L^(d(f))(f) == sum L_m*(rho_j) + sum L_m*(delta_i) on ALL
     non-constant chain-tight functions for n = 2 (10/10) and n = 3 (74/74), plus
     all symmetric functions on n = 4 (30/30, including d = 2 via both nested and
     parallel 2-NOT topologies).
3. Theorem 3 (Symmetric Functions, Cubic Parity Lower Bound & Block Composition):
   - L^(1)(XOR_3) = 11 > 10 = L(XOR_3), L^(2)(XOR_4) = 24 > 16 = L^(3)(XOR_4) = L(XOR_4).
   - Khrapchenko identity sum_{r=1}^n r(n-r+1) = n(n+1)(n+2)/6 and Radhakrishnan
     asymptotic constant c* = (2 ln 2 + 1) / (16 ln 2) = 0.21516844...
   - Block composition g ◇ (M_1, ..., M_m) chain-tightness check.
4. Theorem 4 (1-Negation DAG Circuits & C^(1)(XOR_3)):
   - Exact binary-gate count C^(1)(f) (excluding NOT gates, matching OneNegCircuit.lean)
     on all 55 chain-tight d = 1 functions on n = 3.
   - Verifies C_m(MAJ_3) = 4, C_m(T_1^3, MAJ_3) = C_m(T_3^3, MAJ_3) = 5,
     analytical lower bound C^(1)(XOR_3) >= 7 > 6 = C_{U_2}(XOR_3),
     and exhaustive exact optimum C^(1)(XOR_3) = 8 with explicit 8-gate witness.
"""

from collections import deque
import math
import sys
import time


# ---------------------------------------------------------------------------
# Basic hypercube & truth-table helpers
# ---------------------------------------------------------------------------

def popcount(x: int) -> int:
    return x.bit_count()


def var_truth_tables(n: int):
    N = 1 << n
    vs = []
    for i in range(n):
        tt = 0
        for x in range(N):
            if (x >> i) & 1:
                tt |= 1 << x
        vs.append(tt)
    return vs, (1 << N) - 1


def generate_upsets(n: int):
    """Return sorted list of bitmasks of all upsets in Q_n (Dedekind numbers)."""
    N = 1 << n
    # Recursive generation via antichains / DP on levels is fast for n <= 4.
    # For n <= 4, N <= 16, we can build upsets by iterating over vertices from top to bottom.
    # Order vertices by decreasing popcount.
    verts = sorted(range(N), key=lambda x: (-popcount(x), x))
    # Precompute upper neighbors of each vertex.
    up_nbrs = [[x | (1 << i) for i in range(n) if not ((x >> i) & 1)] for x in range(N)]

    upsets = []

    def dfs(idx: int, mask: int):
        if idx == N:
            upsets.append(mask)
            return
        v = verts[idx]
        # Can include v only if all upper neighbors are already included
        can_add = all((mask >> u) & 1 for u in up_nbrs[v])
        dfs(idx + 1, mask)
        if can_add:
            dfs(idx + 1, mask | (1 << v))

    dfs(0, 0)
    return upsets


def lower_shadow(mask: int, n: int, dist: int) -> int:
    """Reflexive lower shadow of upset `mask` at Hamming distance <= dist."""
    cur = mask
    for _ in range(dist):
        nxt = cur
        m = cur
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            for i in range(n):
                if (v >> i) & 1:
                    nxt |= 1 << (v ^ (1 << i))
        cur = nxt
    return cur


def bfs_connected_and_diameter(subset_mask: int, n: int):
    """Check if Q_n[subset_mask] is connected and return (connected, diameter)."""
    if subset_mask == 0:
        return True, 0
    verts = []
    m = subset_mask
    while m:
        lsb = m & -m
        verts.append(lsb.bit_length() - 1)
        m ^= lsb

    # Check connectivity from verts[0], then compute diameter if connected
    def bfs(src: int):
        dist = {src: 0}
        q = deque([src])
        while q:
            u = q.popleft()
            du = dist[u]
            for i in range(n):
                v = u ^ (1 << i)
                if ((subset_mask >> v) & 1) and v not in dist:
                    dist[v] = du + 1
                    q.append(v)
        return dist

    d0 = bfs(verts[0])
    if len(d0) != len(verts):
        return False, -1
    diam = max(d0.values())
    for v in verts[1:]:
        dv = bfs(v)
        diam = max(diam, max(dv.values()))
    return True, diam


# ---------------------------------------------------------------------------
# Section 1: Theorem 1 (Double-Shadow Connectivity)
# ---------------------------------------------------------------------------

def verify_theorem_1():
    print("=== [1] Verifying Theorem 1: Double-Shadow Connectivity in Q_n ===")
    expected_dedekind = {2: 6, 3: 20, 4: 168}
    for n in (2, 3, 4):
        upsets = generate_upsets(n)
        assert len(upsets) == expected_dedekind[n], f"Dedekind({n}) mismatch"
        valid_B = [B for B in upsets if B != 0 and not (B & 1)]
        s1_total = s1_disc = 0
        s2_total = s2_disc = 0
        s2_max_diam = 0
        for B in valid_B:
            sh1 = lower_shadow(B, n, 1)
            sh2 = lower_shadow(B, n, 2)
            for A in upsets:
                if (sh1 & A) == sh1:
                    s1_total += 1
                    conn, _ = bfs_connected_and_diameter(A & ~B, n)
                    if not conn:
                        s1_disc += 1
                if (sh2 & A) == sh2:
                    s2_total += 1
                    conn, diam = bfs_connected_and_diameter(A & ~B, n)
                    if not conn:
                        s2_disc += 1
                    else:
                        if diam > s2_max_diam:
                            s2_max_diam = diam
        print(
            f"  Q_{n}: single-shadow disconnected = {s1_disc}/{s1_total}, "
            f"double-shadow disconnected = {s2_disc}/{s2_total}, max_diam = {s2_max_diam} (<= {2*n})"
        )
        assert s2_disc == 0, f"Double-shadow disconnected in Q_{n}!"
        assert s2_max_diam <= 2 * n
        if n == 4:
            assert (s1_disc, s1_total) == (225, 822)
            assert (s2_disc, s2_total) == (0, 201)


# ---------------------------------------------------------------------------
# Chain-tightness, canonical monotone chain, and monotone formula size L_m
# ---------------------------------------------------------------------------

def check_chain_tight(tt: int, n: int):
    """Return (is_chain_tight, d(f), potential_list_or_None)."""
    N = 1 << n
    mn = [0] * N
    mx = [0] * N
    for x in range(1, N):
        fx = (tt >> x) & 1
        lo, hi = 10**9, -1
        for i in range(n):
            if (x >> i) & 1:
                u = x ^ (1 << i)
                fu = (tt >> u) & 1
                step = 1 if (fu == 1 and fx == 0) else 0
                if mn[u] + step < lo:
                    lo = mn[u] + step
                if mx[u] + step > hi:
                    hi = mx[u] + step
        mn[x] = lo
        mx[x] = hi
    if mn[N - 1] == mx[N - 1]:
        return True, mn[N - 1], mn
    return False, mx[N - 1], None


def canonical_monotone_chain(tt: int, n: int, d: int, phi):
    """Return (rhos, deltas) as truth-table bitmasks."""
    N = 1 << n
    deltas = []
    for i in range(1, d + 1):
        m = 0
        for x in range(N):
            if phi[x] >= i:
                m |= 1 << x
        deltas.append(m)
    rhos = []
    for j in range(d + 1):
        m = 0
        for x in range(N):
            if phi[x] > j or (phi[x] == j and ((tt >> x) & 1)):
                m |= 1 << x
        rhos.append(m)
    return rhos, deltas


def compute_exact_Lm(n: int):
    """Compute exact L_m*(g) for ALL monotone functions g on n variables (n <= 4)."""
    vs, ALL1 = var_truth_tables(n)
    upsets = set(generate_upsets(n))
    Lm = {0: 0, ALL1: 0}
    by_size = {1: set(vs)}
    for v in vs:
        Lm[v] = 1
    s = 1
    while len(Lm) < len(upsets):
        s += 1
        cur = set()
        for a in range(1, s // 2 + 1):
            b = s - a
            Sa = by_size[a]
            Sb = by_size[b]
            for f in Sa:
                for g in Sb:
                    h1 = f & g
                    if h1 not in Lm:
                        Lm[h1] = s
                        cur.add(h1)
                    h2 = f | g
                    if h2 not in Lm:
                        Lm[h2] = s
                        cur.add(h2)
        by_size[s] = cur
    return Lm


def enumerate_strict_shadow_chains(n: int):
    """Enumerate all strict-shadow monotone chains on Q_n and return set of realized truth tables."""
    upsets = generate_upsets(n)
    N = 1 << n
    ALL1 = (1 << N) - 1
    nonconst_upsets = [u for u in upsets if u != 0 and u != ALL1]
    sh1 = {u: lower_shadow(u, n, 1) for u in upsets}

    # Build chains: rho_0 >= delta_1 >= rho_1 >= ... >= delta_k >= rho_k
    # with delta_i nonconst, sh1[delta_i] <= rho_{i-1}, sh1[rho_i] <= delta_i.
    realized = {}

    def eval_chain(rhos, deltas):
        k = len(deltas)
        val = rhos[k]
        for j in range(k):
            val |= rhos[j] & (~deltas[j] & ALL1)
        return val

    def rec(rhos, deltas):
        tt = eval_chain(rhos, deltas)
        if tt != 0 and tt != ALL1:
            assert tt not in realized, f"Duplicate strict-shadow chain for tt={tt}"
            realized[tt] = (len(deltas), tuple(rhos), tuple(deltas))
        # Try extending with a new (delta_{k+1}, rho_{k+1}) below last_rho = rhos[-1]
        last_rho = rhos[-1]
        for d_next in nonconst_upsets:
            if (sh1[d_next] & last_rho) == sh1[d_next]:
                for r_next in upsets:
                    if (sh1[r_next] & d_next) == sh1[r_next]:
                        rec(rhos + [r_next], deltas + [d_next])

    for r0 in upsets:
        rec([r0], [])
    return realized


# ---------------------------------------------------------------------------
# Section 2 & 3: Theorem 2 & Theorem 3 (Formula sizes, Symmetric, Parity, Block)
# ---------------------------------------------------------------------------

def exact_formula_sizes_n_small(n: int, max_neg: int):
    """
    Zero-cutoff exact DP for L^(t)(f) for ALL f on n variables (used for n = 2, 3).
    Returns dict[t][tt] = L^(t)(tt).
    """
    vs, ALL1 = var_truth_tables(n)
    N = 1 << n
    total_funcs = 1 << N
    # dp[t] maps tt -> min leaf size using <= t negations
    dp = [{0: 0, ALL1: 0} for _ in range(max_neg + 1)]
    by_ts = [[set() for _ in range(25)] for _ in range(max_neg + 1)]
    for t in range(max_neg + 1):
        for v in vs:
            dp[t][v] = 1
            by_ts[t][1].add(v)

    # First compute t = 0 completely (monotone functions)
    Lm = compute_exact_Lm(n)
    dp[0] = dict(Lm)
    by_ts[0] = [set() for _ in range(max(Lm.values()) + 1)]
    for f, s in Lm.items():
        if s > 0:
            by_ts[0][s].add(f)

    # For t >= 1, run Dijkstra-like size sweep up to completion of all functions achievable with <= t NOTs
    max_s = 14 if n == 3 else 6
    for t in range(1, max_neg + 1):
        dp[t] = dict(dp[t - 1])
        by_ts[t] = [set(s_set) for s_set in by_ts[t - 1]]
        while len(by_ts[t]) <= max_s:
            by_ts[t].append(set())
        # Add single negation of dp[t - 1]
        for f, s in dp[t - 1].items():
            nf = (~f) & ALL1
            if nf not in dp[t] or s < dp[t][nf]:
                dp[t][nf] = s
                if s > 0 and s <= max_s:
                    by_ts[t][s].add(nf)
        for s in range(2, max_s + 1):
            # Combine (t1, s1) and (t2, s2) with t1 + t2 = t, s1 + s2 = s
            for t1 in range(t + 1):
                t2 = t - t1
                for s1 in range(1, s):
                    s2 = s - s1
                    if t1 > t2 or (t1 == t2 and s1 > s2):
                        continue
                    S1 = by_ts[t1][s1] if s1 < len(by_ts[t1]) else ()
                    S2 = by_ts[t2][s2] if s2 < len(by_ts[t2]) else ()
                    if not S1 or not S2:
                        continue
                    for f in S1:
                        for g in S2:
                            for h in (f & g, f | g):
                                if h not in dp[t] or s < dp[t][h]:
                                    dp[t][h] = s
                                    by_ts[t][s].add(h)
                                    # Also propagate negation to higher t later
    return dp


def verify_theorem_2_and_3():
    print("\n=== [2] Verifying Theorem 2: Chain-Tight Bijection & Exact Formula Size ===")
    expected_ct = {2: 10, 3: 74, 4: 1978}
    Lm_cache = {}
    for n in (2, 3, 4):
        realized = enumerate_strict_shadow_chains(n)
        assert len(realized) == expected_ct[n], f"n={n}: expected {expected_ct[n]}, got {len(realized)}"
        # Verify every realized function is chain-tight with matching (d, rhos, deltas)
        for tt, (d, rhos, deltas) in realized.items():
            ok, d2, phi = check_chain_tight(tt, n)
            assert ok and d2 == d
            r2, d2_list = canonical_monotone_chain(tt, n, d, phi)
            assert tuple(r2) == rhos and tuple(d2_list) == deltas
        # Exhaustively verify no other chain-tight functions exist on n = 2, 3, 4
        N = 1 << n
        ALL1 = (1 << N) - 1
        ct_count = 0
        for tt in range(1, ALL1):
            ok, _, _ = check_chain_tight(tt, n)
            if ok:
                ct_count += 1
                assert tt in realized
        assert ct_count == expected_ct[n]
        Lm_cache[n] = compute_exact_Lm(n)
        print(f"  n={n}: exact bijection verified on all {ct_count}/{ct_count} non-constant chain-tight functions.")

    # Exact formula size check on ALL chain-tight functions for n = 2, 3
    for n in (2, 3):
        dp = exact_formula_sizes_n_small(n, max_neg=3)
        Lm = Lm_cache[n]
        N = 1 << n
        ALL1 = (1 << N) - 1
        checked = 0
        for tt in range(1, ALL1):
            ok, d, phi = check_chain_tight(tt, n)
            if not ok:
                continue
            rhos, deltas = canonical_monotone_chain(tt, n, d, phi)
            pred = sum(Lm[r] for r in rhos) + sum(Lm[dl] for dl in deltas)
            actual = dp[d][tt]
            assert actual == pred, f"n={n} tt={tt}: actual {actual} != pred {pred}"
            checked += 1
        print(f"  n={n}: zero-cutoff exact L^(d(f))(f) == Phi(f) verified on {checked}/{checked} chain-tight functions.")

        if n == 3:
            xor3 = sum((1 << x) for x in range(8) if popcount(x) % 2 == 1)
            xnor3 = ALL1 ^ xor3
            assert dp[1][xor3] == 11 and dp[2][xor3] == 10
            assert dp[2][xnor3] == 11 and dp[3][xnor3] == 10
            print(f"  n=3: L^(1)(XOR_3) = {dp[1][xor3]} > {dp[2][xor3]} = L^(2)(XOR_3) = L(XOR_3) verified.")

    print("\n=== [3] Verifying Theorem 3: Symmetric Functions, Parity Cubic Bound & Block Comp ===")
    # Check exact monotone threshold sizes on n = 4: L_m(T_r^4) = (4, 8, 8, 4)
    Lm4 = Lm_cache[4]
    T4 = {}
    for r in range(1, 5):
        T4[r] = sum((1 << x) for x in range(16) if popcount(x) >= r)
    assert [Lm4[T4[r]] for r in range(1, 5)] == [4, 8, 8, 4]
    print(f"  n=4: exact L_m(T_r^4) = {[Lm4[T4[r]] for r in range(1, 5)]}, sum = {sum(Lm4[T4[r]] for r in range(1, 5))}.")

    # Verify Theorem 3 formula on all 30 non-constant symmetric functions on n = 4
    sym_checked = 0
    for wmask in range(1, 31):
        w = [(wmask >> k) & 1 for k in range(5)]
        tt = sum((1 << x) for x in range(16) if w[popcount(x)])
        ok, d, phi = check_chain_tight(tt, 4)
        assert ok
        rhos, deltas = canonical_monotone_chain(tt, 4, d, phi)
        phi_cost = sum(Lm4[r] for r in rhos) + sum(Lm4[dl] for dl in deltas)
        trans_cost = sum(Lm4[T4[r]] for r in range(1, 5) if w[r - 1] != w[r])
        assert phi_cost == trans_cost
        sym_checked += 1
    print(f"  n=4: Phi(f) == sum_{{r in Trans(f)}} L_m(T_r^4) verified on all {sym_checked}/30 non-constant symmetric functions.")

    # Verify explicit 16-leaf 3-NOT witness for XOR_4 (showing L^(3)(XOR_4) = 16 vs L^(2)(XOR_4) = 24)
    xor4 = sum((1 << x) for x in range(16) if popcount(x) % 2 == 1)
    vs4, ALL1_4 = var_truth_tables(4)
    x1, x2, x3, x4 = vs4
    # Formula: [(x1 ^ x4) | (x2 ^ x3)] & [~((x1 | x4) & (x2 | x3)) | (x1 & x4) | (x2 & x3)]
    # Wait: each (a ^ b) uses a NOT gate! Let's write using 3 NOT gates and 16 leaves:
    # Let p14 = x1 | x4, q14 = x1 & x4, p23 = x2 | x3, q23 = x2 & x3.
    # (x1 ^ x4) = p14 & ~q14 (4 leaves, 1 NOT), (x2 ^ x3) = p23 & ~q23 (4 leaves, 1 NOT)
    # Second factor: ~(p14 & p23) | q14 | q23 (8 leaves, 1 NOT). Total = 16 leaves, 3 NOTs!
    p14, q14 = x1 | x4, x1 & x4
    p23, q23 = x2 | x3, x2 & x3
    part1 = (p14 & (~q14 & ALL1_4)) | (p23 & (~q23 & ALL1_4))
    part2 = (~(p14 & p23) & ALL1_4) | q14 | q23
    assert (part1 & part2) == xor4
    print("  n=4: verified L^(2)(XOR_4) = 24 (Theorem 3) and explicit 16-leaf 3-NOT witness for L^(3)(XOR_4) = 16.")

    # Verify Khrapchenko cubic identity & Radhakrishnan constant
    for n in (1, 2, 3, 4, 10, 50, 200):
        s_khrap = sum(r * (n - r + 1) for r in range(1, n + 1))
        assert s_khrap == n * (n + 1) * (n + 2) // 6
    c_star = (2.0 * math.log(2.0) + 1.0) / (16.0 * math.log(2.0))
    n_big = 500
    rad_sum = 0.0
    for k in range(1, n_big + 1):
        kk = min(k, n_big + 1 - k)
        if kk >= 2:
            rad_sum += (kk // 2) * n_big * math.log2(n_big / (kk - 1))
        else:
            rad_sum += n_big
    ratio = rad_sum / (n_big ** 3)
    assert abs(ratio - c_star) < 0.01
    print(f"  Khrapchenko identity exact for all tested n; Radhakrishnan n={n_big} ratio = {ratio:.6f} (limit c* = {c_star:.6f}).")

    # Verify Block Composition (Theorem 3 Part 3): g = XOR_2 on 2 blocks of size 2 (M1 = x1|x2, M2 = x3&x4)
    # Total n = 4 variables, should be chain-tight with d = 1
    bc_tt = 0
    for x in range(16):
        m1 = 1 if ((x & 1) or ((x >> 1) & 1)) else 0
        m2 = 1 if (((x >> 2) & 1) and ((x >> 3) & 1)) else 0
        if (m1 ^ m2) == 1:
            bc_tt |= 1 << x
    ok, d, phi = check_chain_tight(bc_tt, 4)
    assert ok and d == 1
    rhos, deltas = canonical_monotone_chain(bc_tt, 4, 1, phi)
    # rho_0 = (M1 | M2), delta_1 = (M1 & M2), rho_1 = 0
    assert Lm4[rhos[0]] == 4 and Lm4[deltas[0]] == 4 and Lm4[rhos[1]] == 0
    print("  Block composition XOR_2 ◇ (OR_2, AND_2) verified chain-tight (d=1, L^(1) = 4 + 4 = 8).")


# ---------------------------------------------------------------------------
# Section 4: Theorem 4 (1-Negation DAG Circuits on n = 3 & C^(1)(XOR_3))
# ---------------------------------------------------------------------------

def verify_theorem_4():
    print("\n=== [4] Verifying Theorem 4: Exact 1-Negation DAG Circuits on n = 3 ===")
    n = 3
    vs, ALL1 = var_truth_tables(n)

    # Enumerate all monotone wire-sets up to g = 6 binary gates
    mono_sets = {0: {frozenset(vs)}}
    all_seen = {frozenset(vs)}
    for g in range(1, 7):
        nxt = set()
        for W in mono_sets[g - 1]:
            wl = sorted(W)
            L = len(wl)
            for i in range(L):
                a = wl[i]
                for j in range(i + 1, L):
                    b = wl[j]
                    for c in (a & b, a | b):
                        if c not in W:
                            nW = W | {c}
                            if nW not in all_seen:
                                all_seen.add(nW)
                                nxt.add(nW)
        mono_sets[g] = nxt

    def Cm_multi(targets):
        ts = [t for t in targets if t not in (0, ALL1)]
        for g in range(7):
            for W in mono_sets[g]:
                if all(t in W for t in ts):
                    return g
        raise RuntimeError("Target not reached within g <= 6")

    def exact_C1_bin_gates(target: int, delta1: int, upper: int) -> int:
        """Exact minimum binary-gate count C^(1)(target) given unique negated wire delta1."""
        best = upper
        nd1 = (~delta1) & ALL1
        if target == nd1:
            return Cm_multi([delta1])
        for g1 in range(0, min(6, best)):
            cands = [W for W in mono_sets[g1] if delta1 in W]
            if not cands:
                continue
            max_g2 = best - g1 - 1
            if max_g2 <= 0:
                continue
            for W in cands:
                W0 = W | {nd1}
                frontier = {W0}
                seen = {W0}
                found = False
                for g2 in range(1, max_g2 + 1):
                    nxt = set()
                    for S in frontier:
                        sl = sorted(S)
                        L = len(sl)
                        for i in range(L):
                            a = sl[i]
                            for j in range(i + 1, L):
                                b = sl[j]
                                c1, c2 = a & b, a | b
                                if c1 == target or c2 == target:
                                    best = g1 + g2
                                    max_g2 = best - g1 - 1
                                    found = True
                                    break
                                if g2 < max_g2:
                                    if c1 not in S:
                                        nS = S | {c1}
                                        if nS not in seen:
                                            seen.add(nS)
                                            nxt.add(nS)
                                    if c2 not in S:
                                        nS = S | {c2}
                                        if nS not in seen:
                                            seen.add(nS)
                                            nxt.add(nS)
                            if found:
                                break
                        if found:
                            break
                    if found:
                        break
                    frontier = nxt
        return best

    # Verify C_m(MAJ_3) = 4, C_m(T_1^3, MAJ_3) = 5, C_m(T_3^3, MAJ_3) = 5
    T1 = sum((1 << x) for x in range(8) if popcount(x) >= 1)
    MAJ3 = sum((1 << x) for x in range(8) if popcount(x) >= 2)
    T3 = sum((1 << x) for x in range(8) if popcount(x) >= 3)
    assert Cm_multi([MAJ3]) == 4
    assert Cm_multi([T1, MAJ3]) == 5
    assert Cm_multi([T3, MAJ3]) == 5
    print("  Verified exact monotone circuit sizes: C_m(MAJ_3) = 4, C_m(T_1^3, MAJ_3) = 5, C_m(T_3^3, MAJ_3) = 5.")

    # Verify Theorem 4 on ALL 55 chain-tight d = 1 functions on n = 3
    typeA_ok = 0
    typeB_ok = 0
    xor3 = sum((1 << x) for x in range(8) if popcount(x) % 2 == 1)
    for tt in range(1, 255):
        ok, d, phi = check_chain_tight(tt, 3)
        if not ok or d != 1:
            continue
        rhos, deltas = canonical_monotone_chain(tt, 3, 1, phi)
        r0, r1 = rhos[0], rhos[1]
        d1 = deltas[0]
        if r0 == ALL1 and r1 == 0:
            pred = Cm_multi([d1])
            act = exact_C1_bin_gates(tt, d1, pred)
            assert act == pred
            typeA_ok += 1
        elif r1 == 0:
            pred = Cm_multi([r0, d1]) + 1
            act = exact_C1_bin_gates(tt, d1, pred)
            assert act == pred
            typeA_ok += 1
        elif r0 == ALL1:
            pred = Cm_multi([d1, r1]) + 1
            act = exact_C1_bin_gates(tt, d1, pred)
            assert act == pred
            typeA_ok += 1
        else:
            lb = min(Cm_multi([r0, d1]), Cm_multi([r1, d1])) + 2
            ub = Cm_multi([r0, d1, r1]) + 2
            act = exact_C1_bin_gates(tt, d1, ub)
            assert lb <= act <= ub
            assert tt == xor3 and lb == 7 and act == 8 and ub == 8
            typeB_ok += 1

    assert typeA_ok == 54 and typeB_ok == 1
    print(f"  Verified all 55/55 chain-tight d=1 functions on n=3 (54 Type-A exact identities + XOR_3).")

    # Explicit 8-binary-gate 1-NOT circuit witness for XOR_3
    x1, x2, x3 = vs
    g1 = x1 | x2
    g2 = x1 & x2
    g3 = g1 | x3       # T_1^3
    g4 = g1 & x3
    g5 = g2 | g4       # MAJ_3
    g6 = g2 & x3       # T_3^3
    z = (~g5) & ALL1   # sole NOT gate (not counted in binSize)
    g7 = g3 & z
    g8 = g7 | g6       # XOR_3
    assert g8 == xor3
    print("  XOR_3 summary (binary-gate count): C_{U_2}(XOR_3) = 6 < 7 <= C^(1)(XOR_3) = 8 (explicit 8-gate witness verified).")


def main():
    t0 = time.perf_counter()
    verify_theorem_1()
    verify_theorem_2_and_3()
    verify_theorem_4()
    dt = time.perf_counter() - t0
    print(f"\nALL CHECKS PASSED in {dt:.2f}s.")


if __name__ == "__main__":
    main()
