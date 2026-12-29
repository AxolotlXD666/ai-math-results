#!/usr/bin/env python3
"""Standalone verification script for P93 (minimal absent words of generalized period-doubling words).

Checks the block law, 1-positions, zero-run lengths, column projection criterion,
three-family structural characterization, closed-form cardinality formula,
reduction to the classical period-doubling word (k = 2), and large-length spot checks.

Zero external dependencies; deterministic; writes no auxiliary files.
"""
import itertools
import sys


def p_word(k: int, n_max: int) -> tuple[int, ...]:
    out = []
    for n in range(n_max):
        x = n + 1
        e = 0
        while x % k == 0:
            x //= k
            e += 1
        out.append(e & 1)
    return tuple(out)


def core(k: int, t: int) -> int:
    while t % k == 0:
        t //= k
    return t


def factor_sets(w: tuple[int, ...], lmax: int) -> dict[int, set[tuple[int, ...]]]:
    return {L: {w[i : i + L] for i in range(len(w) - L + 1)} for L in range(1, lmax + 1)}


def brute_maw(w: tuple[int, ...], lmax: int) -> dict[int, frozenset[tuple[int, ...]]]:
    fac = factor_sets(w, lmax)
    res: dict[int, frozenset[tuple[int, ...]]] = {1: frozenset()}
    for L in range(2, lmax + 1):
        prev, cur = fac[L - 1], fac[L]
        cand = set()
        for v in prev:
            cand.add((0,) + v)
            cand.add((1,) + v)
        res[L] = frozenset(
            u for u in cand if u not in cur and u[1:] in prev and u[:-1] in prev
        )
    return res


def maw_at(w: tuple[int, ...], L: int) -> frozenset[tuple[int, ...]]:
    if L == 1:
        return frozenset()
    prev = {w[i : i + L - 1] for i in range(len(w) - L + 2)}
    cur = {w[i : i + L] for i in range(len(w) - L + 1)}
    cand = set()
    for v in prev:
        cand.add((0,) + v)
        cand.add((1,) + v)
    return frozenset(
        u for u in cand if u not in cur and u[1:] in prev and u[:-1] in prev
    )


def two_ends(L: int) -> tuple[int, ...]:
    u = [0] * L
    u[0] = 1
    u[L - 1] = 1
    return tuple(u)


def sigma(k: int, m: int, beta: tuple[int, ...]) -> tuple[int, ...]:
    u = [0] * (1 + k * (m - 1))
    for j in range(m):
        u[j * k] = 1 - beta[j]
    return tuple(u)


def predict_maw(k: int, lmax: int) -> dict[int, frozenset[tuple[int, ...]]]:
    res: dict[int, frozenset[tuple[int, ...]]] = {1: frozenset()}
    for L in range(2, lmax + 1):
        s: set[tuple[int, ...]] = set()
        if L == 2 * k:
            s.add((0,) * L)
        if L <= 2 * k and L != k + 1:
            s.add(two_ends(L))
        if L % k == 1 and L >= k + 1:
            m = (L - 1) // k + 1
            for g in res[m]:
                if all(x == 1 for x in g):
                    continue
                s.add(sigma(k, m, g))
        res[L] = frozenset(s)
    return res


def closed_form(k: int, L: int) -> int:
    if L == 2:
        return 1
    j = core(k, L - 1)
    if j == 1 or j > 2 * k - 1:
        return 0
    return 2 if j == 2 * k - 1 else 1


def main() -> int:
    # V1: Block law (k = 2..9, W = 60000)
    words_60k = {k: p_word(k, 60000) for k in range(2, 10)}
    for k, w in words_60k.items():
        for n in range(len(w) // k - 1):
            for r in range(k):
                want = 0 if r <= k - 2 else 1 - w[n]
                assert w[k * n + r] == want, f"V1 failed at k={k}, n={n}, r={r}"
    print("V1 block law (k=2..9, W=60000): PASS")

    # V2: 1-positions, no adjacent 1s, zero-run lengths = {k-1, 2k-1}
    for k, w in words_60k.items():
        assert all(i % k == k - 1 for i, c in enumerate(w) if c == 1), f"V2 col failed k={k}"
        assert all(w[i] * w[i + 1] == 0 for i in range(len(w) - 1)), f"V2 adj failed k={k}"
        runs, cur = set(), 0
        for x in w:
            if x == 0:
                cur += 1
            elif cur:
                runs.add(cur)
                cur = 0
        assert runs == {k - 1, 2 * k - 1}, f"V2 runs failed k={k}: {runs}"
    print("V2 ones column, isolation, zero runs (k=2..9): PASS")

    # V3: Column projection criterion (exhaustive over {0,1}^L)
    for k in range(2, 8):
        fac = factor_sets(words_60k[k], 12)
        lmax = 9 if k >= 6 else 11
        for L in range(1, lmax + 1):
            real = fac[L]
            for u in itertools.product((0, 1), repeat=L):
                ok = False
                for c in range(min(k, L)):
                    if all(u[t] == 0 for t in range(L) if t % k != c):
                        proj = tuple(1 - u[t] for t in range(c, L, k))
                        if proj in fac[len(proj)]:
                            ok = True
                            break
                assert (u in real) == ok, f"V3 failed at k={k}, L={L}, u={u}"
    print("V3 column projection criterion (k=2..7, exhaustive): PASS")

    # V4, V5, V6, V8 on W = 60000, L <= 60
    for k, w in words_60k.items():
        b = brute_maw(w, 60)

        # V4: all-zero MAW iff L = 2k
        assert (0,) * (2 * k) in b[2 * k], f"V4 missing 0^(2k) at k={k}"
        for L in range(2, 61):
            if L != 2 * k:
                assert (0,) * L not in b[L], f"V4 spurious 0^L at k={k}, L={L}"

        # V5: two-ends family 10^(L-2)1
        for L in range(2, 61):
            pred = (L <= 2 * k) and (L != k + 1)
            assert (two_ends(L) in b[L]) == pred, f"V5 failed at k={k}, L={L}"

        # V6: single-column MAWs equal lifted family (k = 2..9)
        lmax6 = min(2 * k * k + 2, 60)
        for L in range(2, lmax6 + 1):
            single = set()
            for u in b[L]:
                ones = [i for i, c in enumerate(u) if c]
                cols = {i % k for i in ones}
                if len(cols) == 1:
                    assert min(cols) == 0, f"V6 nonzero column at k={k}, L={L}, u={u}"
                    single.add(u)
            if L % k == 1 and L >= k + 1:
                m = (L - 1) // k + 1
                lift = {sigma(k, m, g) for g in b[m] if not all(x == 1 for x in g)}
            else:
                lift = set()
            assert single == lift, f"V6 mismatch at k={k}, L={L}"

        # V8: closed-form cardinality and k = 2 reduction
        for L in range(2, 61):
            assert len(b[L]) == closed_form(k, L), f"V8 mismatch at k={k}, L={L}"
        if k == 2:
            got = [L for L in range(2, 61) if b[L]]
            want = [2] + [3 * (2**e) + 1 for e in range(20) if 3 * (2**e) + 1 <= 60]
            assert got == want, f"V8 k=2 reduction mismatch: {got} != {want}"
    print("V4-V6, V8 families, lift bijection, closed form (k=2..9, L<=60): PASS")

    # V7: Structure theorem exact equality and window saturation (W vs 2W)
    for k in range(2, 8):
        lmax = min(2 * k * k + 2 * k + 4, 56)
        b1 = brute_maw(p_word(k, 100000), lmax)
        b2 = brute_maw(p_word(k, 200000), lmax)
        pred = predict_maw(k, lmax)
        for L in range(2, lmax + 1):
            assert b1[L] == pred[L], f"V7 structure mismatch at k={k}, L={L}"
            assert b1[L] == b2[L], f"V7 saturation mismatch at k={k}, L={L}"
    print("V7 structure theorem and window saturation (k=2..7, W=100000 vs 200000): PASS")

    # V9: Large-length spot checks (W = 1,200,000)
    spot_cases = (
        (3, [37, 46, 55, 109]),
        (4, [49, 81, 97, 113]),
        (5, [61, 81, 161]),
    )
    for k, lengths in spot_cases:
        w = p_word(k, 1200000)
        for L in lengths:
            got = len(maw_at(w, L))
            want = closed_form(k, L)
            assert got == want, f"V9 mismatch at k={k}, L={L}: got {got}, want {want}"
    print("V9 large-length spot checks (k=3,4,5, W=1200000): PASS")

    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
