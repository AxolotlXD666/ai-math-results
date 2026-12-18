#!/usr/bin/env python3
import sys
from functools import lru_cache

def sp(w: str) -> int:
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
                k = nxt[i + 1][c]
                inner = dp[i + 1][j - 1] if i + 1 <= j - 1 else 0
                if k == j:
                    dp[i][j] = 2 * inner + 2
                else:
                    p = prv[j - 1][c]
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

@lru_cache(maxsize=None)
def cvec(w: str) -> tuple:
    n = len(w)
    if n == 0:
        return ()
    out = [0] * n
    for c in "01":
        f = w.find(c)
        if f < 0:
            continue
        l = w.rfind(c)
        out[f] += 1
        if f < l:
            out[l] += 1
            inner = w[f + 1:l]
            if inner:
                cv = cvec(inner)
                for j, v in enumerate(cv):
                    out[f + 1 + j] += v
    return tuple(out)

def main() -> None:
    maxn = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    for n in range(1, 13):
        for x in range(1 << n):
            w = bin(x)[2:].zfill(n)
            brute = sp_bruteforce(w)
            assert sp(w) == brute, (n, w)
            assert sum(cvec(w)) == brute, ("sum C_k = SP", n, w)
    print("DP vs brute force and sum_k C_k = SP: OK for n <= 12")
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
            cv = cvec(w)
            for k in range(n):
                b = fib(min(k, n - 1 - k) + 2)
                assert cv[k] <= b, ("anchor bound", n, w, k, cv[k], b)
            full = all(cv[k] == fib(min(k, n - 1 - k) + 2) for k in range(n))
            assert full == (ALT(w) or CD(w)), ("saturation classification", n, w, full)
        exp_cnt = 2 if n % 2 else 4
        print(f"n={n:2d}  M(n)={best:4d}  A(n-1)={A(n - 1):4d}  #max={cnt:2d} (expected {exp_cnt})  maximizer=ALT or CD: {ok}")
        assert best == A(n - 1) and cnt == exp_cnt and ok
    print("Anchor bound and saturation classification: OK for n <= %d" % maxn)

if __name__ == "__main__":
    main()
