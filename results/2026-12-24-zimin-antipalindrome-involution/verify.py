#!/usr/bin/env python3
"""Independent zero-dependency verification for P95:
Antipalindromic factors of Zimin words under arbitrary alphabet involutions.
"""

from __future__ import annotations


def nu2(n: int) -> int:
    """Return the 2-adic valuation of a positive integer n."""
    assert n >= 1
    v = 0
    while n % 2 == 0:
        n //= 2
        v += 1
    return v


def zimin(k: int) -> list[int]:
    """Return the k-th Zimin word Z_k over {1, ..., k}."""
    w: list[int] = []
    for m in range(1, k + 1):
        w = w + [m] + w
    return w


def all_factors(w: list[int]) -> set[tuple[int, ...]]:
    """Return the set of all non-empty contiguous factors of w."""
    n = len(w)
    return {tuple(w[i:j]) for i in range(n) for j in range(i + 1, n + 1)}


def all_involutions(k: int) -> list[dict[int, int]]:
    """Generate all involutions on {1, ..., k}."""
    out: list[dict[int, int]] = []

    def rec(rem: list[int], mapping: dict[int, int]) -> None:
        if not rem:
            out.append(dict(mapping))
            return
        x = rem[0]
        # x fixed
        m1 = dict(mapping)
        m1[x] = x
        rec(rem[1:], m1)
        # x paired with y
        for idx, y in enumerate(rem[1:]):
            m2 = dict(mapping)
            m2[x] = y
            m2[y] = x
            rec(rem[1 : idx + 1] + rem[idx + 2 :], m2)

    rec(list(range(1, k + 1)), {})
    return out


def is_strict_antipalindrome(u: tuple[int, ...], tau: dict[int, int]) -> bool:
    """Check whether u is a non-empty strict tau-antipalindrome."""
    if not u:
        return False
    if any(tau[x] == x for x in u):
        return False
    return all(u[i] == tau[u[-1 - i]] for i in range(len(u)))


def main() -> None:
    # 1. Ruler identity, length-2 alternation, and distance-2 separation for k = 1..10.
    for k in range(1, 11):
        w = zimin(k)
        assert len(w) == (1 << k) - 1, f"length mismatch for k={k}"
        for j in range(1, len(w) + 1):
            assert w[j - 1] == 1 + nu2(j), f"ruler identity failed at k={k}, j={j}"
        if k >= 2:
            for i in range(len(w) - 1):
                assert (w[i] == 1) != (w[i + 1] == 1), f"alternation failed at k={k}, i={i}"
            for j in range(2, len(w) - 1, 2):
                assert w[j - 1] != w[j + 1], f"distance-2 separation failed at k={k}, j={j}"

    # 2. Explicit witness positions j = 2^(r-1) for every non-a letter r in {2..k}.
    for k in range(2, 11):
        w = zimin(k)
        for r in range(2, k + 1):
            j = 1 << (r - 1)
            assert 2 <= j <= len(w) - 1
            assert (w[j - 2], w[j - 1]) == (1, r)
            assert (w[j - 1], w[j]) == (r, 1)

    # 3. Swap involution a <-> b (1 <-> 2, fixing 3..k) for k = 2..10.
    for k in range(2, 11):
        w = zimin(k)
        tau = {x: x for x in range(1, k + 1)}
        tau[1], tau[2] = 2, 1
        ap = {u for u in all_factors(w) if is_strict_antipalindrome(u, tau)}
        assert ap == {(1, 2), (2, 1)}, f"swap corollary failed at k={k}: {ap}"

    # 4. Exhaustive verification over all alphabet involutions for k = 2..7.
    total_involutions = 0
    for k in range(2, 8):
        w = zimin(k)
        facs = all_factors(w)
        invs = all_involutions(k)
        total_involutions += len(invs)
        for tau in invs:
            actual = {u for u in facs if is_strict_antipalindrome(u, tau)}
            expected = {(1, tau[1]), (tau[1], 1)} if tau[1] != 1 else set()
            assert actual == expected, (
                f"classification mismatch at k={k}, tau={tau}: "
                f"actual={sorted(actual)}, expected={sorted(expected)}"
            )

    assert total_involutions == 350, f"unexpected involution count: {total_involutions}"
    print("P95 verification passed:")
    print("  - Ruler identity, alternation, distance-2 separation, witnesses: k = 1..10 OK")
    print("  - Swap involution (1 <-> 2, others fixed): k = 2..10, AP_tau(Z_k) = {(1,2), (2,1)} OK")
    print(f"  - All alphabet involutions for k = 2..7 ({total_involutions} cases): 0 violations OK")


if __name__ == "__main__":
    main()
