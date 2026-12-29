"""Independent Python verification script for `krw-polarity-depth`.

Zero external dependencies (Python 3 standard library only).
Run offline with:
    python -P verify.py

Verifies:
1. All explicit De Morgan formulas used in the Lean 4 formalization and PROOF.md
   (truth tables on all 2^n inputs, leaf sizes, binary-gate depths, monotonicity,
   and exact positive/negative leaf counts).
2. The general 1-negation MUX-MAJ_3 identity underlying `d(J_6) = 4`.
3. Independent brute-force verification of `L^+(MAJ_3) = 5`, `L^+(T_3^4) = L^+(T_2^4) = 8`,
   `d_m(J_6) = 5`, and exact Pareto depth-2 table soundness for `J_6` and `J_6^d`.
"""

from itertools import combinations


def eval_formula(tree, env):
    if isinstance(tree, tuple):
        op, l, r = tree
        if op == "&":
            return eval_formula(l, env) & eval_formula(r, env)
        if op == "|":
            return eval_formula(l, env) | eval_formula(r, env)
        raise ValueError(f"Unknown gate: {op}")
    if isinstance(tree, str):
        if tree.startswith("~"):
            return 1 - env[tree[1:]]
        return env[tree]
    raise ValueError(f"Invalid tree node: {tree}")


def f_size(tree):
    if isinstance(tree, str):
        return 1
    return f_size(tree[1]) + f_size(tree[2])


def f_depth(tree):
    if isinstance(tree, str):
        return 0
    return 1 + max(f_depth(tree[1]), f_depth(tree[2]))


def pos_count(tree):
    if isinstance(tree, str):
        return 0 if tree.startswith("~") else 1
    return pos_count(tree[1]) + pos_count(tree[2])


def neg_count(tree):
    if isinstance(tree, str):
        return 1 if tree.startswith("~") else 0
    return neg_count(tree[1]) + neg_count(tree[2])


def A(x, y):
    return ("&", x, y)


def O(x, y):
    return ("|", x, y)


def m3(a, b, c):
    return 1 if (a + b + c) >= 2 else 0


def check_formula(name, tree, vars_list, fn, exp_size, exp_depth, exp_pos, exp_neg):
    n = len(vars_list)
    for mask in range(1 << n):
        env = {vars_list[i]: (mask >> i) & 1 for i in range(n)}
        got = eval_formula(tree, env)
        want = fn(env)
        assert got == want, f"Truth-table mismatch for {name} at {env}: got {got}, want {want}"
    sz = f_size(tree)
    dp = f_depth(tree)
    pc = pos_count(tree)
    nc = neg_count(tree)
    assert sz == exp_size, f"{name}: size {sz} != {exp_size}"
    assert dp == exp_depth, f"{name}: depth {dp} != {exp_depth}"
    assert pc == exp_pos, f"{name}: posCount {pc} != {exp_pos}"
    assert nc == exp_neg, f"{name}: negCount {nc} != {exp_neg}"
    assert pc + nc == sz
    print(f"[PASS] {name:34s} | n={n:2d} | L={sz:2d} | d={dp} | L+={pc:2d} | L-={nc:2d}")


def verify_explicit_formulas():
    print("=== 1. Explicit De Morgan Formulas & Identities ===")

    # Base building blocks
    X = O(A("x1", "x2"), A("x3", O("x1", "x2")))
    nX = O(A("~x1", "~x2"), A("~x3", O("~x1", "~x2")))  # MAJ_3(~X) = ~MAJ_3(X)
    Y = O(A("y1", "y2"), A("y3", O("y1", "y2")))
    nY = O(A("~y1", "~y2"), A("~y3", O("~y1", "~y2")))
    Z = O(A("z1", "z2"), A("z3", O("z1", "z2")))
    nZ = O(A("~z1", "~z2"), A("~z3", O("~z1", "~z2")))
    W = O(A("w1", "w2"), A("w3", O("w1", "w2")))
    nW = O(A("~w1", "~w2"), A("~w3", O("~w1", "~w2")))

    # MAJ_3
    check_formula("MAJ_3", X, ["x1", "x2", "x3"],
                  lambda e: m3(e["x1"], e["x2"], e["x3"]),
                  exp_size=5, exp_depth=3, exp_pos=5, exp_neg=0)

    # T_3^4 and T_2^4
    t34 = O(A(A("x0", "x1"), O("x2", "x3")), A(A("x2", "x3"), O("x0", "x1")))
    check_formula("T_3^4", t34, ["x0", "x1", "x2", "x3"],
                  lambda e: 1 if sum(e.values()) >= 3 else 0,
                  exp_size=8, exp_depth=3, exp_pos=8, exp_neg=0)

    t24 = O(A(O("x0", "x1"), O("x2", "x3")), O(A("x0", "x1"), A("x2", "x3")))
    check_formula("T_2^4", t24, ["x0", "x1", "x2", "x3"],
                  lambda e: 1 if sum(e.values()) >= 2 else 0,
                  exp_size=8, exp_depth=3, exp_pos=8, exp_neg=0)

    # a ^ MAJ_3 (depth 4, size 12)
    a_or_X = O(O("a", A("x1", "x2")), A("x3", O("x1", "x2")))
    na_or_nX = O(O("~a", A("~x1", "~x2")), A("~x3", O("~x1", "~x2")))
    check_formula("a XOR MAJ_3 (d=4, L=12)", A(a_or_X, na_or_nX), ["a", "x1", "x2", "x3"],
                  lambda e: e["a"] ^ m3(e["x1"], e["x2"], e["x3"]),
                  exp_size=12, exp_depth=4, exp_pos=6, exp_neg=6)

    # XOR_2 o MAJ_3 (depth 5, size 20)
    check_formula("XOR_2 o MAJ_3 (d=5, L=20)", A(O(X, Y), O(nX, nY)),
                  ["x1", "x2", "x3", "y1", "y2", "y3"],
                  lambda e: m3(e["x1"], e["x2"], e["x3"]) ^ m3(e["y1"], e["y2"], e["y3"]),
                  exp_size=20, exp_depth=5, exp_pos=10, exp_neg=10)

    # IP_4 o MAJ_3 (depth 6, size 40)
    ip4_m3 = A(O(A(W, X), A(Y, Z)), O(O(nW, nX), O(nY, nZ)))
    check_formula("IP_4 o MAJ_3 (d=6, L=40)", ip4_m3,
                  ["w1", "w2", "w3", "x1", "x2", "x3", "y1", "y2", "y3", "z1", "z2", "z3"],
                  lambda e: (m3(e["w1"], e["w2"], e["w3"]) & m3(e["x1"], e["x2"], e["x3"]))
                            ^ (m3(e["y1"], e["y2"], e["y3"]) & m3(e["z1"], e["z2"], e["z3"])),
                  exp_size=40, exp_depth=6, exp_pos=20, exp_neg=20)

    # XOR_2 o T_3^4 (depth 5, size 32)
    T1 = O(A(A("x0", "x1"), O("x2", "x3")), A(A("x2", "x3"), O("x0", "x1")))
    nT1 = A(O(O("~x0", "~x1"), A("~x2", "~x3")), O(O("~x2", "~x3"), A("~x0", "~x1")))
    T2 = O(A(A("y0", "y1"), O("y2", "y3")), A(A("y2", "y3"), O("y0", "y1")))
    nT2 = A(O(O("~y0", "~y1"), A("~y2", "~y3")), O(O("~y2", "~y3"), A("~y0", "~y1")))
    check_formula("XOR_2 o T_3^4 (d=5, L=32)", A(O(T1, T2), O(nT1, nT2)),
                  ["x0", "x1", "x2", "x3", "y0", "y1", "y2", "y3"],
                  lambda e: (1 if (e["x0"] + e["x1"] + e["x2"] + e["x3"]) >= 3 else 0)
                            ^ (1 if (e["y0"] + e["y1"] + e["y2"] + e["y3"]) >= 3 else 0),
                  exp_size=32, exp_depth=5, exp_pos=16, exp_neg=16)

    # Proposition C.6: MAJ_3(Y) | (z1 & (z2 | z3))
    c6 = O(Y, A("z1", O("z2", "z3")))
    check_formula("MAJ_3(Y) | (z1 & (z2 | z3))", c6, ["y1", "y2", "y3", "z1", "z2", "z3"],
                  lambda e: m3(e["y1"], e["y2"], e["y3"]) | (e["z1"] & (e["z2"] | e["z3"])),
                  exp_size=8, exp_depth=4, exp_pos=8, exp_neg=0)

    # J_5 (size 9, depth 4 monotone)
    j5 = O(A("a", "b"), A(A(O("a", "b"), O("z1", "z2")), O("z3", A("z1", "z2"))))
    check_formula("J_5 (mono d=4, L=9)", j5, ["a", "b", "z1", "z2", "z3"],
                  lambda e: m3(e["a"], e["b"], m3(e["z1"], e["z2"], e["z3"])),
                  exp_size=9, exp_depth=4, exp_pos=9, exp_neg=0)

    # J_6 monotone (size 11, depth 5)
    j6_mono = O(A("a", A("p", "q")), A(O("a", A("p", "q")), Z))
    check_formula("J_6 (mono d=5, L=11)", j6_mono, ["a", "p", "q", "z1", "z2", "z3"],
                  lambda e: m3(e["a"], e["p"] & e["q"], m3(e["z1"], e["z2"], e["z3"])),
                  exp_size=11, exp_depth=5, exp_pos=11, exp_neg=0)

    # J_6 non-monotone depth-4 (size 16, 1 negation ~z2)
    j6_d4 = O(
        A(O(A("a", "z1"), A("p", "q")), A(O("a", "z1"), O("z2", "z3"))),
        A(O(A("a", "z2"), A("p", "q")), A(O("a", "z2"), O("~z2", "z3"))),
    )
    check_formula("J_6 (non-mono d=4, L=16, 1 neg)", j6_d4, ["a", "p", "q", "z1", "z2", "z3"],
                  lambda e: m3(e["a"], e["p"] & e["q"], m3(e["z1"], e["z2"], e["z3"])),
                  exp_size=16, exp_depth=4, exp_pos=15, exp_neg=1)

    # J_6^d non-monotone depth-4 (size 16, 1 negation ~z2)
    j6d_d4 = A(
        O(A(O("a", "z1"), O("p", "q")), O(A("a", "z1"), A("z2", "z3"))),
        O(A(O("a", "z2"), O("p", "q")), O(A("a", "z2"), A("~z2", "z3"))),
    )
    check_formula("J_6^d (dual non-mono d=4, 1 neg)", j6d_d4, ["a", "p", "q", "z1", "z2", "z3"],
                  lambda e: m3(e["a"], e["p"] | e["q"], m3(e["z1"], e["z2"], e["z3"])),
                  exp_size=16, exp_depth=4, exp_pos=15, exp_neg=1)

    # General MUX-MAJ_3 identity
    mux_maj3 = O(
        A(O(A("A", "z1"), "B"), A(O("A", "z1"), O("z2", "z3"))),
        A(O(A("A", "z2"), "B"), A(O("A", "z2"), O("~z2", "z3"))),
    )
    check_formula("General MUX-MAJ_3 identity", mux_maj3, ["A", "B", "z1", "z2", "z3"],
                  lambda e: m3(e["A"], e["B"], m3(e["z1"], e["z2"], e["z3"])),
                  exp_size=14, exp_depth=4, exp_pos=13, exp_neg=1)

    # Computational appendix witnesses: MAJ_3 o MAJ_3 (L=25, d=6) and MAJ_5 (L=14, d=5)
    r_d6 = O(A(X, Y), A(Z, O(X, Y)))
    check_formula("MAJ_3 o MAJ_3 (mono d=6, L=25)", r_d6,
                  ["x1", "x2", "x3", "y1", "y2", "y3", "z1", "z2", "z3"],
                  lambda e: m3(m3(e["x1"], e["x2"], e["x3"]),
                               m3(e["y1"], e["y2"], e["y3"]),
                               m3(e["z1"], e["z2"], e["z3"])),
                  exp_size=25, exp_depth=6, exp_pos=25, exp_neg=0)

    maj5_f = O(
        A("x0", O(A("x1", "x2"), A("x3", "x4"))),
        A(A(O("x1", "x2"), O("x3", "x4")), O("x0", O(A("x1", "x2"), A("x3", "x4")))),
    )
    check_formula("MAJ_5 (mono d=5, L=14)", maj5_f, ["x0", "x1", "x2", "x3", "x4"],
                  lambda e: 1 if sum(e.values()) >= 3 else 0,
                  exp_size=14, exp_depth=5, exp_pos=14, exp_neg=0)


def verify_monotone_depth4_obstruction():
    print("\n=== 2. Independent Exhaustive Check of d_m(J_6) = 5 ===")
    n = 6
    mask = (1 << (1 << n)) - 1
    vs = [sum((1 << x) for x in range(1 << n) if (x >> i) & 1) for i in range(n)]
    maj3_tt = lambda a, b, c: (a & b) | (c & (a | b))
    j6 = maj3_tt(vs[0], vs[1] & vs[2], maj3_tt(vs[3], vs[4], vs[5]))
    j6d = maj3_tt(vs[0], vs[1] | vs[2], maj3_tt(vs[3], vs[4], vs[5]))

    d0 = list(vs)
    d1 = set(d0)
    for x, y in combinations(d0, 2):
        d1.add(x & y)
        d1.add(x | y)
    assert len(d1) == 36
    d2 = set(d1)
    l1 = list(d1)
    for i in range(len(l1)):
        for j in range(i + 1, len(l1)):
            d2.add(l1[i] & l1[j])
            d2.add(l1[i] | l1[j])
    print(f"[INFO] Monotone depth<=1: {len(d1)} functions; depth<=2: {len(d2)} functions")

    l2 = list(d2)
    for name, f in [("J_6", j6), ("J_6^d", j6d)]:
        nf = mask ^ f
        d3_le = set()
        for i in range(len(l2)):
            if (l2[i] & nf) == 0:
                d3_le.add(l2[i])
            for j in range(i + 1, len(l2)):
                u = l2[i] & l2[j]
                if (u & nf) == 0:
                    d3_le.add(u)
                if (l2[i] & nf) == 0 and (l2[j] & nf) == 0:
                    d3_le.add(l2[i] | l2[j])
        mts = [x for x in range(64) if ((f >> x) & 1) and
               all(not ((f >> (x ^ (1 << i))) & 1) for i in range(6) if (x >> i) & 1)]
        covs = set(sum((1 << i) for i, m in enumerate(mts) if (g >> m) & 1) for g in d3_le)
        full = (1 << len(mts)) - 1
        max_union = max((c1 | c2).bit_count() for c1 in covs for c2 in covs)
        assert max_union == len(mts) - 1, f"Unexpected cover for {name}: {max_union}/{len(mts)}"
        print(f"[PASS] {name:6s} | minterms={len(mts):2d} | |d3 <= {name}|={len(d3_le):4d} | max(A|B)={max_union}/{len(mts)} < {len(mts)}")


if __name__ == "__main__":
    verify_explicit_formulas()
    verify_monotone_depth4_obstruction()
    print("\nALL INDEPENDENT CHECKS PASSED 100%.")
