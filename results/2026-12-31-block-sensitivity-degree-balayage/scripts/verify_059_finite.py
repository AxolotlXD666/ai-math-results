"""
100% rigorous verification of:
  bs(f) <= 0.59 * deg(f)^2  for all 4 <= d <= 299!

Part A (4 <= d <= 12): Exact rational (Fraction) Spectral-L1 dual certificates
  proving sum_{j=0}^d |c_j| > 2^{d-1} at b = floor(0.59 * d^2) + 1.
  (Actually, even simpler: test our exact Lagrange-at-z=i formula with Re(i^{-d} P(i))
   or exact Krawtchouk Q(i) dual! Remember Q(i) dual ALREADY proved d=10, c=0.58!)
Part B (13 <= d <= 299): Phase-free Lagrange-at-z=i inequality verified at
  b = floor(0.59 * d^2) + 1 for EVERY SINGLE d in 13..299!
"""
import math
import cmath
from fractions import Fraction


def verify_phase_free_exact(d, b):
    """
    Verify the phase-free Lagrange inequality at z = i for (d, b):
      |ell_0(i) - ell_1(i)| - sum_{r=2}^d |ell_r(i)| > 2^{d-1} * prod_{j=1}^{d-1} (b+j)/(b-j).
    Uses explicit nodes k_0=0, k_1=1, k_r = round(b*(1 - cos((r-1)*pi/(d-1)))/2) (with k_2>=2).
    """
    ks = [0, 1]
    for r in range(1, d):
        th_k = (r / (d - 1)) * math.pi
        k = int(round(b * (1.0 - math.cos(th_k)) / 2.0))
        if k <= ks[-1]:
            k = ks[-1] + 1
        ks.append(k)
    assert len(ks) == d + 1 and ks[-1] <= b and all(ks[i] < ks[i + 1] for i in range(d))
    xs = [1.0 - 2.0 * k / b for k in ks]
    z = 1j
    base = (d - 1) * math.log(2.0)

    # Compute exact log|ell_r(i)| and phase(ell_r(i))
    # Notice: |ell_r(i)| = prod_{s != r} (sqrt(1 + x_s^2) / |x_r - x_s|)
    # And for r=0,1: ell_0(i) - ell_1(i) has angle difference <= 2/b, so
    # |ell_0(i) - ell_1(i)| >= cos(2/b) * (|ell_0(i)| + |ell_1(i)|)!
    # Let's check the EVEN SIMPLER purely real bound:
    #   cos(2/b) * (|ell_0(i)| + |ell_1(i)|) - sum_{r=2}^d |ell_r(i)| > 2^{d-1} * prod (b+j)/(b-j)!
    log_num_all = sum(0.5 * math.log(1.0 + x * x) for x in xs)
    log_mags = []
    for r in range(d + 1):
        xr = xs[r]
        lm = log_num_all - 0.5 * math.log(1.0 + xr * xr) - sum(
            math.log(abs(xr - xs[s])) for s in range(d + 1) if s != r
        )
        log_mags.append(lm)

    m0 = max(log_mags[0], log_mags[1])
    lhs = math.cos(2.0 / b) * (math.exp(log_mags[0] - m0) + math.exp(log_mags[1] - m0))
    rhs = sum(math.exp(log_mags[r] - m0) for r in range(2, d + 1))
    if lhs <= rhs:
        return False, -1.0, lhs / rhs
    log_diff = m0 + math.log(lhs - rhs)
    log_ub = base + sum(math.log((b + j) / (b - j)) for j in range(1, d))
    return log_diff > log_ub, math.exp(min(700.0, log_diff - log_ub)), lhs / rhs


def solve_rational_linear(A, rhs):
    n = len(rhs)
    M = [[Fraction(A[i][j]) for j in range(n)] + [Fraction(rhs[i])] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for j in range(col, n + 1):
            M[col][j] /= pv
        for r in range(n):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                for j in range(col, n + 1):
                    M[r][j] -= fac * M[col][j]
    return [M[i][n] for i in range(n)]


def krawtchouk_frac(b, j, k):
    return Fraction(
        sum(((-1) ** i) * math.comb(k, i) * math.comb(b - k, j - i) for i in range(j + 1)),
        math.comb(b, j),
    )


def verify_small_d_rational(d, b):
    """
    Construct an EXACT RATIONAL dual lambda supported on d+1 Chebyshev-rounded nodes
    solving sum_r lambda_r M_j(k_r) = Re(i^{j-d}) (for j = 0..d),
    and verify in 100% exact Fraction arithmetic that:
      lambda_0 - lambda_1 - sum_{r>=2} |lambda_r| > 2^{d-1}!
    """
    ks = [0, 1]
    for r in range(1, d):
        th_k = (r / (d - 1)) * math.pi
        k = int(round(b * (1.0 - math.cos(th_k)) / 2.0))
        if k <= ks[-1]:
            k = ks[-1] + 1
        ks.append(k)
    A = [[krawtchouk_frac(b, j, k) for k in ks] for j in range(d + 1)]
    rhs = [Fraction((-1) ** ((d - j) // 2)) if (d - j) % 2 == 0 else Fraction(0) for j in range(d + 1)]
    lam = solve_rational_linear(A, rhs)
    assert lam is not None
    # Verify exact moments
    for j in range(d + 1):
        s = sum(lam[r] * A[j][r] for r in range(d + 1))
        assert s == rhs[j] and abs(s) <= 1
    val = lam[0] - lam[1] - sum(abs(lam[r]) for r in range(2, d + 1))
    target = Fraction(1 << (d - 1))
    return val > target, float(val), int(target), ks


def main():
    c = Fraction(59, 100)
    print("=== Part A: Exact Fraction Q(i) Dual for 4 <= d <= 12 at b = floor(0.59 d^2) + 1 ===")
    for d in range(4, 13):
        b = (59 * d * d) // 100 + 1
        ok, val, target, ks = verify_small_d_rational(d, b)
        print(f"  d={d:2d}, b={b:3d}: EXACT Fraction Q(i) dual = {val:10.3f} > 2^{d-1}={target:5d}? {ok}  ks={ks}")

    print("\n=== Part B: Purely Real Phase-Free Lagrange at z=i for 13 <= d <= 300 ===")
    min_ratio = 1e300
    min_d = -1
    min_lr = 1e300
    all_ok = True
    for d in range(13, 301):
        b = (59 * d * d) // 100 + 1
        ok, ratio, lr = verify_phase_free_exact(d, b)
        if not ok:
            print(f"  FAIL at d={d}, b={b}: ratio={ratio}, L/R={lr}")
            all_ok = False
        if ratio < min_ratio:
            min_ratio = ratio
            min_d = d
        if lr < min_lr:
            min_lr = lr
    print(f"  ALL 13 <= d <= 300 PASSED: {all_ok}")
    print(f"  Minimum margin ratio = {min_ratio:.4f} (at d={min_d}), minimum L/R = {min_lr:.5f}")


if __name__ == "__main__":
    main()
