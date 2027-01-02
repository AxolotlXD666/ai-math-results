#!/usr/bin/env python3
"""Independent verifier for M11: Narrow Admissible k-Tuple Upper Bounds (k = 1473, 3096, 3097, 3098).

Checks:
1. Exact cardinality, strict monotonicity, endpoints, and admissibility across all primes p <= k
   for all four certificate tuples in data/.
2. Exact nesting of k = 3096 and k = 3097 inside k = 3098.
3. Search-window reconstruction reachability for both base constructions ([346, 6379), y=105
   and [1423, 15213), y=221).
4. Bit-for-bit agreement between data/ files and the BitTree constants in lean/NarrowAdmissibleData.lean,
   plus exact BitTree depth (7 for tree1473, 8 for tree3098).
5. Independent verification of cert1473 and cert3098 tables in lean/NarrowAdmissibleData.lean
   (every composite divisor witness and every odd prime missing-residue checkSkip scan).
6. Hygiene check: zero sorry, admit, or native_decide in lean/*.lean.
"""

from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent

RECORDS = [
    (1473, 12060, 12066, "admissible_1473_12060.txt"),
    (3096, 27562, 27566, "admissible_3096_27562.txt"),
    (3097, 27570, 27574, "admissible_3097_27570.txt"),
    (3098, 27578, 27580, "admissible_3098_27578.txt"),
]


def primes_up_to(n: int) -> list[int]:
    sieve = [True] * (n + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            for j in range(i * i, n + 1, i):
                sieve[j] = False
    return [i for i, ok in enumerate(sieve) if ok]


def verify_tuple(path: Path, k: int, diam: int) -> list[int]:
    vals = [int(line.strip()) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]
    assert len(vals) == k, f"{path.name}: expected length {k}, got {len(vals)}"
    assert vals[0] == 0, f"{path.name}: expected first element 0, got {vals[0]}"
    assert vals[-1] == diam, f"{path.name}: expected last element {diam}, got {vals[-1]}"
    assert all(vals[i] < vals[i + 1] for i in range(k - 1)), f"{path.name}: not strictly increasing"
    assert all(x % 2 == 0 for x in vals), f"{path.name}: expected all even entries"

    ps = primes_up_to(k)
    for p in ps:
        seen = {x % p for x in vals}
        assert len(seen) < p, f"{path.name}: covers all residue classes mod {p}"
    return vals


def parse_bittree(expr: str):
    tokens = re.findall(r"\(|\)|\.leaf|\.node|\d+", expr)
    pos = 0

    def parse():
        nonlocal pos
        tok = tokens[pos]
        if tok == "(":
            pos += 1
            res = parse()
            assert tokens[pos] == ")"
            pos += 1
            return res
        if tok == ".leaf":
            pos += 1
            val = int(tokens[pos])
            pos += 1
            return ("leaf", val)
        if tok == ".node":
            pos += 1
            left = parse()
            right = parse()
            return ("node", left, right)
        raise ValueError(f"Unexpected token {tok}")

    tree = parse()
    assert pos == len(tokens)
    return tree


def bittree_depth(tree) -> int:
    if tree[0] == "leaf":
        return 0
    return 1 + max(bittree_depth(tree[1]), bittree_depth(tree[2]))


def bittree_test(tree, idx: int) -> bool:
    k = idx // 64
    b = idx % 64
    node = tree
    while node[0] == "node":
        node = node[1] if (k % 2 == 0) else node[2]
        k //= 2
    return ((node[1] >> b) & 1) == 1


def parse_cert_list(expr: str) -> list[tuple[int, int]]:
    return [(int(a), int(b)) for a, b in re.findall(r"\(\s*(\d+)\s*,\s*(\d+)\s*\)", expr)]


def verify_lean_data(tuples: dict[int, list[int]]) -> None:
    lean_data = (ROOT / "lean" / "NarrowAdmissibleData.lean").read_text(encoding="utf-8")
    specs = [
        (1473, 6030, 7, 10623),
        (3098, 13789, 8, 25609),
    ]
    for k, L, expected_depth, expected_lookups in specs:
        m = re.search(rf"def tree{k} : BitTree :=\s*(.+?)\n\ndef cert{k}", lean_data, re.S)
        assert m, f"Could not find tree{k} in NarrowAdmissibleData.lean"
        tree = parse_bittree(m.group(1))
        depth = bittree_depth(tree)
        assert depth == expected_depth, f"tree{k}: expected depth {expected_depth}, got {depth}"
        decoded = [2 * i for i in range(L + 1) if bittree_test(tree, i)]
        assert decoded == tuples[k], f"BitTree tree{k} mismatch with data/admissible_{k}_*.txt"

        mc = re.search(rf"def cert{k} : List \(Nat × Nat\) := \[(.*?)\]", lean_data, re.S)
        assert mc, f"Could not find cert{k} in NarrowAdmissibleData.lean"
        cert = parse_cert_list(mc.group(1))
        assert len(cert) == k + 1, f"cert{k}: expected length {k + 1}, got {len(cert)}"

        total_lookups = 0
        for n, (tag, witness) in enumerate(cert):
            if n < 2:
                assert (tag, witness) == (0, 0), f"cert{k}[{n}]: expected (0, 0)"
            elif n == 2:
                assert (tag, witness) == (1, 1), f"cert{k}[2]: expected (1, 1)"
            elif tag == 0:
                assert 2 <= witness < n and n % witness == 0, f"cert{k}[{n}]: invalid divisor {witness}"
            elif tag == 1:
                assert 0 <= witness < n, f"cert{k}[{n}]: invalid residue {witness}"
                pos = witness
                while pos <= L:
                    assert not bittree_test(tree, pos), f"cert{k}[{n}]: hit at {pos}"
                    total_lookups += 1
                    pos += n
            else:
                raise AssertionError(f"cert{k}[{n}]: unknown tag {tag}")
        assert total_lookups == expected_lookups, (
            f"cert{k}: expected {expected_lookups} checkSkip lookups, got {total_lookups}"
        )
        print(
            f"  [OK] Lean BitTree & cert{k}: depth={depth}, len(cert)={len(cert)}, "
            f"checkSkip_lookups={total_lookups}, bit-for-bit match."
        )


def verify_lean_hygiene() -> None:
    for p in sorted((ROOT / "lean").glob("*.lean")):
        if p.name == "Challenge.lean":
            continue  # Palomar Challenge specification intentionally uses `sorry` placeholders
        txt = p.read_text(encoding="utf-8")
        clean = re.sub(r"/-.*?-/", "", txt, flags=re.S)
        clean = re.sub(r"--.*", "", clean)
        for bad in ("sorry", "admit", "native_decide"):
            assert not re.search(rf"\b{bad}\b", clean), f"Forbidden token `{bad}` in {p.name}"
    print("  [OK] Lean hygiene passed (zero sorry / admit / native_decide in proof modules).")


def verify_reconstruction_windows(tuples: dict[int, list[int]]) -> None:
    window_specs = [
        (1473, 12066, 346, 105, 1584, 54, 11),
        (3098, 27580, 1423, 221, 3258, 87, 10),
    ]
    for k, rec_H, a0, y, exp_surv, exp_active, exp_max_bucket in window_specs:
        L = rec_H // 2
        odd_ps = [p for p in primes_up_to(k + 10) if p > 2]
        hard_ps = [p for p in odd_ps if p <= y]
        surv = [m for m in range(a0, a0 + L) if all(m % p != 0 for p in hard_ps)]
        assert len(surv) == exp_surv, f"k={k}: expected {exp_surv} survivors, got {len(surv)}"
        surv_set = set(surv)

        m_target = [a0 + h // 2 for h in tuples[k]]
        assert all(a0 <= m < a0 + L for m in m_target), f"k={k}: target element outside [{a0}, {a0 + L})"
        assert all(m in surv_set for m in m_target), f"k={k}: target element killed by hard sieve y={y}"
        m_target_set = set(m_target)

        active = 0
        max_b = 0
        for p in odd_ps:
            if p <= y:
                continue
            buckets = [[] for _ in range(p)]
            for m in surv:
                buckets[m % p].append(m)
            mn = min(len(b) for b in buckets)
            if mn == 0:
                continue
            active += 1
            cap = mn + 6
            cands = [r for r in range(p) if len(buckets[r]) <= cap or r == 0]
            max_b = max(max_b, max(len(buckets[r]) for r in cands))
            compat = [r for r in cands if all(m not in m_target_set for m in buckets[r])]
            assert len(compat) >= 1, f"k={k}, p={p}: no compatible candidate residue in reconstruction window"
        assert active == exp_active, f"k={k}: expected {exp_active} active primes, got {active}"
        assert max_b == exp_max_bucket, f"k={k}: expected max bucket {exp_max_bucket}, got {max_b}"
        print(
            f"  [OK] Reconstruction window k={k} [{a0}, {a0 + L}), y={y}: "
            f"surv={len(surv)}, active={active}, max_bucket={max_b}, target reachable."
        )


def main() -> int:
    print("Verifying M11: Narrow Admissible k-Tuple Upper Bounds")
    tuples: dict[int, list[int]] = {}
    for k, diam, old_diam, fname in RECORDS:
        vals = verify_tuple(ROOT / "data" / fname, k, diam)
        tuples[k] = vals
        print(f"  [OK] k={k:4d}: H={diam:5d} < MIT_old={old_diam:5d} (diff=-{old_diam - diam}) [{fname}]")

    # Verify exact nesting
    assert tuples[3097] == tuples[3098][:-1], "k=3097 is not dropLast of k=3098"
    assert tuples[3096] == [x - 8 for x in tuples[3098][1:-1]], "k=3096 is not shifted interior of k=3098"
    print("  [OK] Nesting verified: k=3097 = H3098[:-1], k=3096 = (H3098[1:-1] - 8).")

    verify_reconstruction_windows(tuples)
    verify_lean_data(tuples)
    verify_lean_hygiene()
    print("ALL CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
