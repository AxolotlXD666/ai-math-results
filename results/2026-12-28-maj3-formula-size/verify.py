#!/usr/bin/env python3

from itertools import product
import sys


class Lit:
    def __init__(self, idx: int, pol: bool = True):
        self.idx = idx
        self.pol = pol

    def eval(self, env) -> int:
        v = env[self.idx]
        return v if self.pol else (1 - v)

    def size(self) -> int:
        return 1

    def depth(self) -> int:
        return 0


class Gate:
    def __init__(self, op: str, left, right):
        assert op in ("and", "or")
        self.op = op
        self.left = left
        self.right = right

    def eval(self, env) -> int:
        a = self.left.eval(env)
        b = self.right.eval(env)
        return (a & b) if self.op == "and" else (a | b)

    def size(self) -> int:
        return self.left.size() + self.right.size()

    def depth(self) -> int:
        return 1 + max(self.left.depth(), self.right.depth())


def AND(a, b):
    return Gate("and", a, b)


def OR(a, b):
    return Gate("or", a, b)


def neg(f):
    if isinstance(f, Lit):
        return Lit(f.idx, not f.pol)
    return Gate("or" if f.op == "and" else "and", neg(f.left), neg(f.right))


def maj3_val(a: int, b: int, c: int) -> int:
    return 1 if (a + b + c) >= 2 else 0


def maj3_f(a, b, c):
    return OR(AND(a, b), AND(c, OR(a, b)))


def xor2_f(a, b):
    return AND(OR(a, b), OR(neg(a), neg(b)))


def ip4_f(x0, x1, x2, x3):
    return xor2_f(AND(x0, x1), AND(x2, x3))


def check(name: str, n: int, formula, target_fn, expected_size: int, expected_depth=None):
    sz = formula.size()
    dp = formula.depth()
    assert sz == expected_size, f"{name}: size {sz} != {expected_size}"
    if expected_depth is not None:
        assert dp == expected_depth, f"{name}: depth {dp} != {expected_depth}"
    for bits in product((0, 1), repeat=n):
        got = formula.eval(bits)
        want = target_fn(bits)
        assert got == want, f"{name}: mismatch on {bits}: got {got}, want {want}"
    print(f"OK  {name:16s} n={n:2d}  size={sz:2d}  depth={dp}  checked {1 << n} inputs")


def main() -> int:
    L = [Lit(i, True) for i in range(12)]

    check("AND_2", 2, AND(L[0], L[1]), lambda e: e[0] & e[1], 2, 1)
    check("OR_2", 2, OR(L[0], L[1]), lambda e: e[0] | e[1], 2, 1)
    check("XOR_2", 2, xor2_f(L[0], L[1]), lambda e: e[0] ^ e[1], 4, 2)
    check("MAJ_3", 3, maj3_f(L[0], L[1], L[2]), lambda e: maj3_val(e[0], e[1], e[2]), 5, 3)

    q4 = OR(AND(L[0], L[1]), AND(OR(L[0], L[1]), xor2_f(L[2], L[3])))
    check("Q_1", 4, q4, lambda e: maj3_val(e[0], e[1], e[2] ^ e[3]), 8)

    m5 = OR(
        AND(xor2_f(L[1], L[2]), OR(L[0], xor2_f(L[3], L[4]))),
        AND(L[0], xor2_f(L[3], L[4])),
    )
    check("M_5", 5, m5, lambda e: maj3_val(e[0], e[1] ^ e[2], e[3] ^ e[4]), 14)

    m_xor = maj3_f(xor2_f(L[0], L[1]), xor2_f(L[2], L[3]), xor2_f(L[4], L[5]))
    check(
        "MAJ3_o_XOR2",
        6,
        m_xor,
        lambda e: maj3_val(e[0] ^ e[1], e[2] ^ e[3], e[4] ^ e[5]),
        20,
        5,
    )

    m_ip4 = maj3_f(
        ip4_f(L[0], L[1], L[2], L[3]),
        ip4_f(L[4], L[5], L[6], L[7]),
        ip4_f(L[8], L[9], L[10], L[11]),
    )
    check(
        "MAJ3_o_IP4",
        12,
        m_ip4,
        lambda e: maj3_val(
            (e[0] & e[1]) ^ (e[2] & e[3]),
            (e[4] & e[5]) ^ (e[6] & e[7]),
            (e[8] & e[9]) ^ (e[10] & e[11]),
        ),
        40,
        6,
    )

    j4 = OR(AND(AND(L[2], L[3]), OR(L[0], L[1])), AND(L[0], L[1]))
    check("J_4", 4, j4, lambda e: maj3_val(e[0], e[1], e[2] & e[3]), 6)

    j5 = OR(AND(OR(L[0], L[1]), maj3_f(L[2], L[3], L[4])), AND(L[0], L[1]))
    check("J_5", 5, j5, lambda e: maj3_val(e[0], e[1], maj3_val(e[2], e[3], e[4])), 9)

    j6 = OR(
        AND(OR(L[0], AND(L[1], L[2])), maj3_f(L[3], L[4], L[5])),
        AND(L[0], AND(L[1], L[2])),
    )
    check("J_6", 6, j6, lambda e: maj3_val(e[0], e[1] & e[2], maj3_val(e[3], e[4], e[5])), 11)

    j6d = OR(
        AND(OR(L[0], OR(L[1], L[2])), maj3_f(L[3], L[4], L[5])),
        AND(L[0], OR(L[1], L[2])),
    )
    check("J_6^d", 6, j6d, lambda e: maj3_val(e[0], e[1] | e[2], maj3_val(e[3], e[4], e[5])), 11)

    j7aa = OR(
        AND(OR(AND(L[0], L[1]), AND(L[2], L[3])), maj3_f(L[4], L[5], L[6])),
        AND(AND(L[0], L[1]), AND(L[2], L[3])),
    )
    check(
        "J_7_aa",
        7,
        j7aa,
        lambda e: maj3_val(e[0] & e[1], e[2] & e[3], maj3_val(e[4], e[5], e[6])),
        13,
    )

    j7ao = OR(
        AND(OR(AND(L[0], L[1]), OR(L[2], L[3])), maj3_f(L[4], L[5], L[6])),
        AND(AND(L[0], L[1]), OR(L[2], L[3])),
    )
    check(
        "J_7_ao",
        7,
        j7ao,
        lambda e: maj3_val(e[0] & e[1], e[2] | e[3], maj3_val(e[4], e[5], e[6])),
        13,
    )

    k7 = OR(
        AND(maj3_f(L[1], L[2], L[3]), OR(L[0], maj3_f(L[4], L[5], L[6]))),
        AND(L[0], maj3_f(L[4], L[5], L[6])),
    )
    check(
        "K_7",
        7,
        k7,
        lambda e: maj3_val(e[0], maj3_val(e[1], e[2], e[3]), maj3_val(e[4], e[5], e[6])),
        17,
    )

    f8 = OR(
        AND(maj3_f(L[2], L[3], L[4]), OR(maj3_f(L[5], L[6], L[7]), AND(L[0], L[1]))),
        AND(maj3_f(L[5], L[6], L[7]), AND(L[0], L[1])),
    )
    check(
        "F_8",
        8,
        f8,
        lambda e: maj3_val(e[0] & e[1], maj3_val(e[2], e[3], e[4]), maj3_val(e[5], e[6], e[7])),
        19,
    )

    f8d = OR(
        AND(maj3_f(L[2], L[3], L[4]), OR(maj3_f(L[5], L[6], L[7]), OR(L[0], L[1]))),
        AND(maj3_f(L[5], L[6], L[7]), OR(L[0], L[1])),
    )
    check(
        "F_8^d",
        8,
        f8d,
        lambda e: maj3_val(e[0] | e[1], maj3_val(e[2], e[3], e[4]), maj3_val(e[5], e[6], e[7])),
        19,
    )

    r9 = maj3_f(maj3_f(L[0], L[1], L[2]), maj3_f(L[3], L[4], L[5]), maj3_f(L[6], L[7], L[8]))
    check(
        "MAJ3_o_MAJ3",
        9,
        r9,
        lambda e: maj3_val(
            maj3_val(e[0], e[1], e[2]),
            maj3_val(e[3], e[4], e[5]),
            maj3_val(e[6], e[7], e[8]),
        ),
        25,
        6,
    )

    print("All 18 explicit optimal De Morgan formula truth tables verified.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
