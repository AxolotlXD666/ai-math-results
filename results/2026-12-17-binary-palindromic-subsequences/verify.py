#!/usr/bin/env python3
"""Independent finite checks for the binary palindromic-subsequence theorem.

  SP(w)   = number of distinct non-empty palindromic subsequences of w
  M(n)    = max_{|w|=n} SP(w)
  A(K)    = sum_{k=0..K} F_{floor(k/2)+2}   (F_1 = F_2 = 1)
  ALT(w)  = w is alternating          CD(w) = w = h + rev(h), h alternating non-empty

Checks, for n = 1..MAXN:
  * M(n) = A(n-1)
  * the number of words attaining M(n) is 2 (n odd) / 4 (n even)
  * a word attains M(n) iff it is ALT or CD
Also validates the SP dynamic program against brute-force enumeration for n <= 12.

Usage: python3 verify.py [MAXN]      (default 16; pass 20 for the full run, 1,048,576 words at n = 20)
"""
import sys

def sp(w: str) -> int:
    """Distinct non-empty palindromic subsequences, O(n^2)."""
    n = len(w)
    if n == 0:
        return 0
    bits = [int(c) for c in w]
    nxt = [[n, n] for _ in range(n + 1)]
    for i in range(n - 1, -1, -1):
        nxt[i][0], nxt[i][1] = nxt[i + 1]
        nxt[i][bits[i]] = i
    prv = [[-1, -1] for _ in range(n)]
    for j in range(n):
        if j:
            prv[j][0], prv[j][1] = prv[j - 1]
        prv[j][bits[j]] = j
    dp = [[0] * n for _ in range(n)]
    for i in range(n - 1, -1, -1):
        dp[i][i] = 1
        for j in range(i + 1, n):
            if bits[i] == bits[j]:
                c = bits[i]
                k = nxt[i + 1][c]          # first c at or after i+1 (could be j itself)
                inner = dp[i + 1][j - 1] if i + 1 <= j - 1 else 0
                if k == j:                   # no c strictly inside (i, j)
                    dp[i][j] = 2 * inner + 2
                else:
                    p = prv[j - 1][c]        # last c strictly inside
                    if k == p:
                        dp[i][j] = 2 * inner + 1
                    else:
                        dp[i][j] = 2 * inner - (dp[k + 1][p - 1] if k + 1 <= p - 1 else 0)
            else:
                dp[i][j] = dp[i + 1][j] + dp[i][j - 1] - (dp[i + 1][j - 1] if i + 1 <= j - 1 else 0)
    return dp[0][n - 1]

def sp_bruteforce(w: str) -> int:
    n, seen = len(w), set()
    for mask in range(1, 1 << n):
        t = "".join(w[i] for i in range(n) if mask >> i & 1)
        if t == t[::-1]:
            seen.add(t)
    return len(seen)

def fib(k: int) -> int:
    a, b = 1, 1
    for _ in range(k - 1):
        a, b = b, a + b
    return a

def A(K: int) -> int:
    return sum(fib(k // 2 + 2) for k in range(K + 1)) if K >= 0 else 0

def ALT(w: str) -> bool:
    return all(w[i] != w[i + 1] for i in range(len(w) - 1))

def CD(w: str) -> bool:
    n = len(w)
    return (n % 2 == 0 and w == w[::-1]
            and [i for i in range(n - 1) if w[i] == w[i + 1]] == [n // 2 - 1])

def main() -> None:
    maxn = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    for n in range(1, 13):
        for x in range(1 << n):
            w = bin(x)[2:].zfill(n)
            assert sp(w) == sp_bruteforce(w), (n, w)
    print("DP vs brute force: OK for n <= 12")
    for n in range(1, maxn + 1):
        best, cnt, ok = 0, 0, True
        for x in range(1 << n):
            w = bin(x)[2:].zfill(n)
            v = sp(w)
            if v > best:
                best, cnt = v, 1
            elif v == best:
                cnt += 1
        for x in range(1 << n):
            w = bin(x)[2:].zfill(n)
            if (sp(w) == best) != (ALT(w) or CD(w)):
                ok = False
                break
        exp_cnt = 2 if n % 2 else 4
        print(f"n={n:2d}  M(n)={best:4d}  A(n-1)={A(n - 1):4d}  #max={cnt:2d} (expected {exp_cnt})  maximizer=ALT or CD: {ok}")
        assert best == A(n - 1) and cnt == exp_cnt and ok

if __name__ == "__main__":
    main()
