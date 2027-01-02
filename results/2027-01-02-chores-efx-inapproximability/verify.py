#!/usr/bin/env python3
"""
Standalone zero-dependency exact algebraic verifier for:
  "Tighter alpha-EFX Inapproximability for Complement-Free Chores with Three Agents"

Verifies all three 3-agent counterexamples in exact quadratic fields
Q(sqrt(2)), Q(sqrt(37)), and Q(sqrt(3)) using only Python stdlib `fractions`
(zero floating-point arithmetic in any inequality or property check):

  1. Theorem 1 (Subadditive, m = 8 chores, 3 non-zero levels {1, sqrt(2), 2}):
       No alpha-EFX allocation for any alpha < sqrt(2) ~= 1.41421356.
  2. Theorem 2 (Weighted-Coverage / Submodular, m = 9 chores, 6 atoms):
       No alpha-EFX allocation for any alpha < (1 + sqrt(37)) / 6 ~= 1.18046042.
  3. Theorem 3 (Compact Weighted-Coverage / Submodular, m = 7 chores, 4 atoms):
       No alpha-EFX allocation for any alpha < 2 / sqrt(3) ~= 1.15470054.
"""

from fractions import Fraction
import sys
import time


class Quad:
    """Exact element a + b * sqrt(D) in Q(sqrt(D)), D > 0 non-square integer."""

    __slots__ = ("a", "b", "D")

    def __init__(self, a, b, D):
        self.a = Fraction(a)
        self.b = Fraction(b)
        self.D = int(D)

    def __add__(self, other):
        assert self.D == other.D
        return Quad(self.a + other.a, self.b + other.b, self.D)

    def __sub__(self, other):
        assert self.D == other.D
        return Quad(self.a - other.a, self.b - other.b, self.D)

    def __mul__(self, other):
        assert self.D == other.D
        return Quad(
            self.a * other.a + self.D * self.b * other.b,
            self.a * other.b + self.b * other.a,
            self.D,
        )

    def sign(self):
        """Exact sign in {-1, 0, +1} of a + b*sqrt(D)."""
        a, b, D = self.a, self.b, self.D
        if a == 0 and b == 0:
            return 0
        if a >= 0 and b >= 0:
            return 1
        if a <= 0 and b <= 0:
            return -1
        # Opposite signs: compare a^2 vs D * b^2
        diff = a * a - D * b * b
        assert diff != 0, "D must be non-square"
        if a > 0:
            return 1 if diff > 0 else -1
        else:
            return -1 if diff > 0 else 1

    def __eq__(self, other):
        return (self - other).sign() == 0

    def __lt__(self, other):
        return (self - other).sign() < 0

    def __le__(self, other):
        return (self - other).sign() <= 0

    def __gt__(self, other):
        return (self - other).sign() > 0

    def __ge__(self, other):
        return (self - other).sign() >= 0

    def __repr__(self):
        return f"({self.a} + {self.b}*sqrt({self.D}))"


# =============================================================================
# Construction 1: Subadditive Chores (m = 8, alpha < sqrt(2))
# Chores: 0,1 = A1,A2; 2,3 = B1,B2; 4,5 = C1,C2; 6 = x; 7 = y
# =============================================================================

def cost8(agent, mask):
    """Exact cost in Q(sqrt(2)) for Theorem 1 (m = 8)."""
    zero = Quad(0, 0, 2)
    one = Quad(1, 0, 2)
    rt2 = Quad(0, 1, 2)
    two = Quad(2, 0, 2)
    if mask == 0:
        return zero
    heavy = mask & 0b11000000
    if heavy != 0:
        # Contains x (bit 6 = 64) or y (bit 7 = 128)
        if mask == 64 or mask == 128:
            return rt2
        return two
    # Light-only subset S subseteq {0..5}
    cnt = [
        ((mask >> 0) & 1) + ((mask >> 1) & 1),
        ((mask >> 2) & 1) + ((mask >> 3) & 1),
        ((mask >> 4) & 1) + ((mask >> 5) & 1),
    ]
    nT = cnt[agent]
    nU = cnt[(agent + 1) % 3]
    nV = cnt[(agent + 2) % 3]
    if (nU == 2 and nV == 2) or (nT == 2 and nU >= 1 and nV >= 1):
        return two
    return one


# =============================================================================
# Construction 2: 6-Atom Weighted-Coverage / Submodular (m = 9, (1+sqrt(37))/6)
# Chores: 0,1 = A1,A2; 2,3 = B1,B2; 4,5 = C1,C2; 6 = x1; 7 = x2; 8 = y
# =============================================================================

def atoms9(agent):
    w1 = Quad(-5, 1, 37)       # sqrt(37) - 5 > 0
    w2 = Quad(31, -5, 37)      # 31 - 5*sqrt(37) > 0
    t = [0b000000011, 0b000001100, 0b000110000]
    x1, x2, y = 1 << 6, 1 << 7, 1 << 8
    own = t[agent]
    u = t[(agent + 1) % 3]
    v = t[(agent + 2) % 3]
    return [
        (y, w1),
        (x1, w1),
        (x2, w1),
        (u | x1 | x2, w1),
        (v | x1 | x2, w1),
        (own | y, w2),
    ]


def cost_wc(atoms, mask, D):
    total = Quad(0, 0, D)
    for atom_mask, w in atoms:
        if mask & atom_mask:
            total = total + w
    return total


# =============================================================================
# Construction 3: 4-Atom Weighted-Coverage / Submodular (m = 7, 2/sqrt(3))
# Chores: 0,1 = A1,A2; 2,3 = B1,B2; 4,5 = C1,C2; 6 = x
# =============================================================================

def atoms7(agent):
    w1 = Quad(2, -1, 3)        # 2 - sqrt(3) > 0
    w2 = Quad(-1, 1, 3)        # sqrt(3) - 1 > 0
    t = [0b0000011, 0b0001100, 0b0110000]
    x = 1 << 6
    own = t[agent]
    u = t[(agent + 1) % 3]
    v = t[(agent + 2) % 3]
    return [
        (u | x, w1),
        (v | x, w1),
        (own | u, w2),
        (own | v, w2),
    ]


# =============================================================================
# Generic Property & Exhaustive Allocation Verifiers
# =============================================================================

def verify_monotone(table, m):
    N = 1 << m
    for i in range(3):
        c = table[i]
        assert c[0].sign() == 0, f"Agent {i} not normalized"
        for s in range(N):
            for e in range(m):
                if not (s & (1 << e)):
                    assert c[s] <= c[s | (1 << e)], f"Monotonicity failed: i={i}, s={s}, e={e}"


def verify_subadditive(table, m):
    N = 1 << m
    for i in range(3):
        c = table[i]
        for s in range(N):
            for t in range(s, N):
                assert c[s | t] <= c[s] + c[t], f"Subadditivity failed: i={i}, s={s}, t={t}"


def verify_submodular(table, m):
    """Diminishing marginal returns: c(S u {a,b}) + c(S) <= c(S u {a}) + c(S u {b})."""
    N = 1 << m
    for i in range(3):
        c = table[i]
        for s in range(N):
            for a in range(m):
                if s & (1 << a):
                    continue
                sa = s | (1 << a)
                for b in range(a + 1, m):
                    if s & (1 << b):
                        continue
                    sb = s | (1 << b)
                    sab = sa | (1 << b)
                    assert c[sab] + c[s] <= c[sa] + c[sb], (
                        f"Submodularity failed: i={i}, s={s}, a={a}, b={b}"
                    )


def verify_no_alpha_efx(table, m, alpha, D):
    """
    Exhaustively check all 3^m complete allocations (X_0, X_1, X_2).
    For every allocation, verify there exists (i, j, e in X_i) such that:
      c_i(X_i \\ {e}) > 0   AND   c_i(X_i \\ {e}) >= alpha * c_i(X_j).
    Thus for every beta < alpha, c_i(X_i \\ {e}) > beta * c_i(X_j),
    so no beta-EFX allocation exists.
    """
    zero = Quad(0, 0, D)
    # Precompute alpha * c_i(S) for fast exact comparison
    scaled = [[alpha * val for val in table[i]] for i in range(3)]

    total_allocs = 3 ** m
    n_fail = 0
    n_tight = 0

    def dfs(idx, m0, m1, m2):
        nonlocal n_fail, n_tight
        if idx == m:
            bundles = (m0, m1, m2)
            found_strict = False
            found_ge = False
            for i in range(3):
                bi = bundles[i]
                if bi == 0:
                    continue
                ci = table[i]
                si = scaled[i]
                # Test every chore e in X_i
                tmp = bi
                while tmp:
                    lsb = tmp & -tmp
                    sub = bi ^ lsb
                    c_sub = ci[sub]
                    if c_sub > zero:
                        for j in range(3):
                            if j == i:
                                continue
                            rhs = si[bundles[j]]
                            if c_sub >= rhs:
                                found_ge = True
                                if c_sub > rhs:
                                    found_strict = True
                                    return
                    tmp ^= lsb
            if not found_ge:
                n_fail += 1
            elif not found_strict:
                n_tight += 1
            return
        bit = 1 << idx
        dfs(idx + 1, m0 | bit, m1, m2)
        dfs(idx + 1, m0, m1 | bit, m2)
        dfs(idx + 1, m0, m1, m2 | bit)

    dfs(0, 0, 0, 0)
    assert n_fail == 0, f"Found {n_fail} allocations violating alpha={alpha}"
    return total_allocs, n_tight


def main():
    t0 = time.time()
    print("=== Exact Algebraic Verification (Q(sqrt(D)), zero floating-point) ===")

    # 1. Theorem 1: Subadditive (m = 8, alpha < sqrt(2))
    print("\n[1/3] Theorem 1: Subadditive Chores (m = 8, alpha < sqrt(2))")
    table8 = [[cost8(i, s) for s in range(1 << 8)] for i in range(3)]
    verify_monotone(table8, 8)
    verify_subadditive(table8, 8)
    alpha8 = Quad(0, 1, 2)  # sqrt(2)
    tot8, tight8 = verify_no_alpha_efx(table8, 8, alpha8, 2)
    print(f"  Monotone & Subadditive: PASS (all 3 * 256^2 pairs)")
    print(f"  Nonexistence for alpha < sqrt(2): PASS ({tot8}/{tot8} allocations refuted, {tight8} tight at alpha = sqrt(2))")

    # 2. Theorem 2: Weighted-Coverage / Submodular (m = 9, alpha < (1 + sqrt(37))/6)
    print("\n[2/3] Theorem 2: 6-Atom Weighted-Coverage Chores (m = 9, alpha < (1+sqrt(37))/6)")
    w1_9 = Quad(-5, 1, 37)
    w2_9 = Quad(31, -5, 37)
    assert w1_9 > Quad(0, 0, 37) and w2_9 > Quad(0, 0, 37), "Weights must be strictly positive"
    assert Quad(5, 0, 37) * w1_9 + w2_9 == Quad(6, 0, 37), "Weight normalization identity"
    table9 = [[cost_wc(atoms9(i), s, 37) for s in range(1 << 9)] for i in range(3)]
    verify_monotone(table9, 9)
    verify_submodular(table9, 9)
    alpha9 = Quad(Fraction(1, 6), Fraction(1, 6), 37)  # (1 + sqrt(37)) / 6
    tot9, tight9 = verify_no_alpha_efx(table9, 9, alpha9, 37)
    print(f"  Positive weights (w1 = sqrt(37)-5, w2 = 31-5*sqrt(37)), Monotone & Submodular: PASS")
    print(f"  Nonexistence for alpha < (1+sqrt(37))/6: PASS ({tot9}/{tot9} allocations refuted, {tight9} tight)")

    # 3. Theorem 3: Compact 4-Atom Weighted-Coverage / Submodular (m = 7, alpha < 2/sqrt(3))
    print("\n[3/3] Theorem 3: 4-Atom Weighted-Coverage Chores (m = 7, alpha < 2/sqrt(3))")
    w1_7 = Quad(2, -1, 3)
    w2_7 = Quad(-1, 1, 3)
    assert w1_7 > Quad(0, 0, 3) and w2_7 > Quad(0, 0, 3), "Weights must be strictly positive"
    table7 = [[cost_wc(atoms7(i), s, 3) for s in range(1 << 7)] for i in range(3)]
    verify_monotone(table7, 7)
    verify_submodular(table7, 7)
    alpha7 = Quad(0, Fraction(2, 3), 3)  # 2 / sqrt(3) = (2/3) * sqrt(3)
    tot7, tight7 = verify_no_alpha_efx(table7, 7, alpha7, 3)
    print(f"  Positive weights (w1 = 2-sqrt(3), w2 = sqrt(3)-1), Monotone & Submodular: PASS")
    print(f"  Nonexistence for alpha < 2/sqrt(3): PASS ({tot7}/{tot7} allocations refuted, {tight7} tight)")

    elapsed = time.time() - t0
    print(f"\nALL CHECKS PASSED in {elapsed:.2f}s (zero floating-point arithmetic).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
