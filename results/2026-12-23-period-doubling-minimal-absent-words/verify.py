#!/usr/bin/env python3
"""Independent verification for P87: minimal absent words of the period-doubling word.

Object:
  w(2n) = 0, w(2n+1) = 1 - w(n)  (n >= 0),
  the fixed point of 0 -> 01, 1 -> 00 (OEIS A096268).

Modules:
  M1  E/O dichotomy (Lemma 2.1): exhaustive over all 2^L binary words for 1 <= L <= 16.
  M2  Zero runs (Lemma 2.2): 0^r in Fact(w) <=> 1 <= r <= 3; longest zero run in w[0..10^6-1].
  M3  Small factor tables (Proposition 5.1): Fact_2, Fact_3, Fact_4 and M_4 = {0000, 1001}.
  M4  Branch classification (Theorem 3.5): for 5 <= L <= 100, every MAW has odd L, E != 0, O = 0.
  M5  Reduction (Theorem 4.1): M_{2m-1} = iota(complement(M_m)) for m in {4, 7, 13, 25, 49}.
  M6  Main theorem: lengths up to LMAX=100 are {2} U {3*2^{k-1}+1}, counts 1 (L=2) and 2 (L=L_k),
      and cumulative count #{u in M : |u| <= L_k} = 2k + 1.
  M7  Window stability: factor and MAW sets up to LMAX=100 agree on prefixes of length W and 2W.

Standard library only, deterministic, writes no files.
"""
import itertools
import sys


def pd_word(n: int) -> bytes:
    """Return the prefix w[0..n-1] of the period-doubling word."""
    w = bytearray(n)
    for i in range(n):
        w[i] = 0 if (i & 1) == 0 else 1 - w[i >> 1]
    return bytes(w)


def factor_sets(w: bytes, lmax: int) -> dict[int, set[bytes]]:
    """Return {L: set of factors of w of length L} for 0 <= L <= lmax."""
    occ: dict[int, set[bytes]] = {}
    n = len(w)
    for length in range(0, lmax + 1):
        occ[length] = {w[i : i + length] for i in range(n - length + 1)}
    return occ


def comp(word: bytes) -> bytes:
    """Return the bitwise complement of a binary word."""
    return bytes(1 - c for c in word)


def is_maw(u: bytes, occ: dict[int, set[bytes]]) -> bool:
    """Return True iff u is a minimal absent word with respect to occ."""
    length = len(u)
    if length < 2 or u in occ[length]:
        return False
    return (u[1:] in occ[length - 1]) and (u[:-1] in occ[length - 1])


def maws_at(length: int, occ: dict[int, set[bytes]]) -> list[bytes]:
    """Return the sorted list of MAWs of given length >= 2."""
    cand: set[bytes] = set()
    for v in occ[length - 1]:
        cand.add(v + b"\x00")
        cand.add(v + b"\x01")
        cand.add(b"\x00" + v)
        cand.add(b"\x01" + v)
    return sorted(u for u in cand if is_maw(u, occ))


def iota(x: bytes) -> bytes:
    """Insert 0 between consecutive letters of x."""
    out = bytearray()
    for i, c in enumerate(x):
        out.append(c)
        if i + 1 < len(x):
            out.append(0)
    return bytes(out)


def fmt(word: bytes) -> str:
    return "".join(str(c) for c in word)


def main() -> int:
    W = 1 << 15  # 32768
    LMAX = 100
    w = pd_word(W)
    occ = factor_sets(w, LMAX)
    comp_occ = {L: {comp(f) for f in occ[L]} for L in range(LMAX + 1)}

    # M1: Lemma 2.1 (E/O dichotomy) exhaustive over all 2^L words, 1 <= L <= 16
    bad1 = 0
    for L in range(1, 17):
        for tup in itertools.product((0, 1), repeat=L):
            u = bytes(tup)
            even_part = u[0::2]
            odd_part = u[1::2]
            branch_a = all(c == 0 for c in even_part) and (odd_part in comp_occ[len(odd_part)])
            branch_b = all(c == 0 for c in odd_part) and (even_part in comp_occ[len(even_part)])
            if (u in occ[L]) != (branch_a or branch_b):
                bad1 += 1
    assert bad1 == 0, f"M1 failed: {bad1} counterexamples"
    print(f"M1 E/O dichotomy (1 <= L <= 16 exhaustive): OK (bad={bad1})")

    # M2: Lemma 2.2 (longest zero run in w[0..10^6-1])
    w_1m = pd_word(1_000_000)
    run = 0
    best_run = 0
    for c in w_1m:
        if c == 0:
            run += 1
            if run > best_run:
                best_run = run
        else:
            run = 0
    zero3_in = b"\x00\x00\x00" in occ[3]
    zero4_in = b"\x00\x00\x00\x00" in occ[4]
    assert best_run == 3 and zero3_in and not zero4_in, "M2 failed"
    print(f"M2 zero runs (first 10^6 letters): OK (max_run={best_run}, 0^3 in Fact={zero3_in}, 0^4 in Fact={zero4_in})")

    # M3: Proposition 5.1 (Fact_2, Fact_3, Fact_4 and M_4)
    f2 = sorted(fmt(t) for t in occ[2])
    f3 = sorted(fmt(t) for t in occ[3])
    f4 = sorted(fmt(t) for t in occ[4])
    m2 = [fmt(u) for u in maws_at(2, occ)]
    m4 = [fmt(u) for u in maws_at(4, occ)]
    assert f2 == ["00", "01", "10"], f"Unexpected Fact_2: {f2}"
    assert f3 == ["000", "001", "010", "100", "101"], f"Unexpected Fact_3: {f3}"
    assert f4 == ["0001", "0010", "0100", "0101", "1000", "1010"], f"Unexpected Fact_4: {f4}"
    assert m2 == ["11"], f"Unexpected M_2: {m2}"
    assert m4 == ["0000", "1001"], f"Unexpected M_4: {m4}"
    print(f"M3 base tables: OK (|Fact_2|={len(f2)}, |Fact_3|={len(f3)}, |Fact_4|={len(f4)}, M_2={m2}, M_4={m4})")

    # M4: Theorem 3.5 (for 5 <= L <= LMAX, every MAW has odd L, E != 0, O == 0)
    bad4 = 0
    for L in range(5, LMAX + 1):
        for u in maws_at(L, occ):
            even_part = u[0::2]
            odd_part = u[1::2]
            if (L % 2 == 0) or (not all(c == 0 for c in odd_part)) or (not any(c == 1 for c in even_part)):
                bad4 += 1
    assert bad4 == 0, f"M4 failed: {bad4} violations"
    print(f"M4 branch classification (5 <= L <= {LMAX}): OK (bad={bad4})")

    # M5: Theorem 4.1 (reduction M_{2m-1} = iota(comp(M_m)))
    for m in (4, 7, 13, 25, 49):
        lhs = set(maws_at(2 * m - 1, occ))
        rhs = {iota(comp(x)) for x in maws_at(m, occ)}
        assert lhs == rhs and len(lhs) == 2, f"M5 failed at m={m}"
    print("M5 reduction M_{2m-1} = iota(comp(M_m)) for m in {4, 7, 13, 25, 49}: OK")

    # M6: Main theorem (lengths, per-length counts, cumulative counts)
    obs = [L for L in range(2, LMAX + 1) if maws_at(L, occ)]
    pred = sorted({2} | {3 * (2 ** (k - 1)) + 1 for k in range(1, 10) if 3 * (2 ** (k - 1)) + 1 <= LMAX})
    assert obs == pred, f"M6 lengths mismatch: obs={obs}, pred={pred}"
    counts = {L: len(maws_at(L, occ)) for L in obs}
    assert all(counts[L] == (1 if L == 2 else 2) for L in obs), f"M6 counts mismatch: {counts}"
    for k in range(1, 10):
        lk = 3 * (2 ** (k - 1)) + 1
        if lk <= LMAX:
            cum = sum(counts[L] for L in obs if L <= lk)
            assert cum == 2 * k + 1, f"M6 cumulative mismatch at k={k}"
    print(f"M6 main theorem (L <= {LMAX}): OK (lengths={obs}, counts={counts})")

    # M7: Window stability (W vs 2W)
    w2 = pd_word(2 * W)
    occ2 = factor_sets(w2, LMAX)
    for L in range(2, LMAX + 1):
        assert maws_at(L, occ) == maws_at(L, occ2), f"M7 instability at L={L}"
    print(f"M7 window stability (W={W} vs 2W={2 * W}, L <= {LMAX}): OK")

    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
