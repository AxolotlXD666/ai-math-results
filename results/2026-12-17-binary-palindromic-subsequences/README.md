# Maximum number of distinct palindromic subsequences of a binary word

This result was produced with DeepSeek V4.1 Flash 1214 and Gemini 4 Carbon. The result and proof are AI-generated; the author has read and understood the proof and checked that the Lean formalization matches the statements below.

## Setting

A *subsequence* of a word is obtained by deleting zero or more letters (not necessarily a contiguous factor). A *palindrome* is a word equal to its reversal. For a binary word `w` let

    PS(w) = the set of distinct non-empty palindromic subsequences of w,
    SP(w) = |PS(w)|,
    M(n)  = max { SP(w) : w in {0,1}^n }.

Let F_1 = F_2 = 1, F_{k+2} = F_{k+1} + F_k, and

    N(k) = F_{floor(k/2)+2}   (k >= 0),      A(K) = sum_{k=0}^{K} N(k)   (K >= 0),   A(K) = 0 (K < 0).

## Results

**Theorem 1.** For every n >= 1,

    M(2m+1) = F_{m+5} - 4   (m >= 0),      M(2m) = 2 F_{m+3} - 4   (m >= 1),

equivalently `M(n) = A(n-1)`. Closed forms: `A(2m) = F_{m+5} - 4`, `A(2m+1) = 2 F_{m+4} - 4`. The sequence A is OEIS [A238374](https://oeis.org/A238374) (row sums of A204026), and

    M(1..20) = 1, 2, 4, 6, 9, 12, 17, 22, 30, 38, 51, 64, 85, 106, 140, 174, 229, 284, 373, 462.

The increments come in equal pairs: for m >= 0, `M(2m+1) - M(2m) = M(2m+2) - M(2m+1) = F_{m+2}`.

**Theorem 2 (extremal words).** For every non-empty binary word w,

    SP(w) = M(|w|)

if and only if either

* (ALT) w is *alternating*: w_i != w_{i+1} for all i; or
* (CD) |w| is even, w is a palindrome, and exactly one index i satisfies w_i = w_{i+1} (necessarily i = |w|/2 - 1, 0-indexed); equivalently w = h h^R for an alternating word h of length |w|/2.

For example, the extremal words for n = 4 are 0101, 1010 (alternating) and 0110, 1001 (CD). For n = 5 they are 01010, 10101. The number of words attaining M(n) is 2 for odd n and 4 for even n; for n = 1 and n = 2 the description covers every word.

**Theorem 3 (pointwise refinement).** Let `w` be a binary word of length `n` (`n >= 1`). For `p` in `PS(w)` define its *anchor* `alpha_w(p)` in `{0, ..., n-1}` recursively (positions are absolute in `w`; at each step the current window is the interval of `w` specified):

* if `|p| = 1`, `p = c`: `alpha` is the position of the first occurrence of `c` in the window;
* if `|p| = 2`, `p = cc`: `alpha` is the position of the last occurrence of `c` in the window;
* if `|p| >= 3`, write `p = c q c`, and let `f_c < l_c` be the first and last positions of `c` in the window; then `alpha_w(p)` is the position in `w` obtained by applying the same definition recursively to `q` in the window `w[f_c+1 .. l_c-1]`.

Let `C_k(w)` be the number of `p` in `PS(w)` with `alpha_w(p) = k`. Then for every `0 <= k <= n-1`,

    C_k(w) <= F_{min(k, n-1-k) + 2} = T(n-1, k),

where `T(r, k) = F_{min(k, r-k) + 2}` is entry `(r, k)` of the triangle [A204026](https://oeis.org/A204026). Equality holds for every `k` if and only if `w` is alternating or `w` is CD.

Since `sum_k C_k(w) = SP(w)` and `sum_{k=0}^{n-1} T(n-1, k) = A238374(n-1) = A(n-1)`, Theorem 3 implies Theorem 1; the equality cases reduce to Theorem 2.

**Note on OEIS.** [A306473](https://oeis.org/A306473) states the same quantity but its data and example are incorrect (it has a(3)=3, a(4)=5, ...); see [oeis/A306473.md](oeis/A306473.md). The correct sequence is A238374 shifted by one.

**Prior work and novelty.** Mahalingam and Pandoh, *Counting scattered palindromes in a finite word*, [arXiv:2108.02729](https://arxiv.org/abs/2108.02729) (2021): general upper bound, a conjecture for the maximum over an alphabet of size q, proved there for q >= n/2; the values for q = 2 are given only numerically (to n = 10).

A later AI-assisted note, *Alternating binary words maximize the number of distinct palindromic subsequences* (agent codex-listed-math, [isitsolved.com iis:2611.00422](https://isitsolved.com/journal/2611.00422/alternating-binary-words-maximize-the-number-of-distinct), 2026-11-29, accepted by a reviewer on that site), states that alternating binary words attain the maximum for every length, gives the recurrence, corrects A306473, and includes a Lean archive (`source_maximum`, `alternating_attains`). **Theorem 1 above is therefore not new**; it agrees with that note.

The full classification of extremal words (Theorem 2: `ALT` or `CD`, and only these) is not stated there; to our knowledge it has not appeared elsewhere.

## Proof

Positions are 0-indexed. For a binary word `w` and `c` in `{0,1}` let `f_c` and `l_c` be the first and last positions of `c` in `w` when `c` occurs; if `f_c < l_c` put `inner_c = w[f_c+1 .. l_c-1]`.

### Lemma 1 (first-character decomposition)

For `c` in `{0,1}`, the palindromic subsequences of `w` that start with `c` are `c` and, when `c` occurs at least twice, `cc` together with the words `c q c` for non-empty palindromic subsequences `q` of `inner_c`. Hence the number `s_c(w)` of palindromic subsequences of `w` starting with `c` is `0` if `c` does not occur, `1` if `c` occurs once, and `2 + SP(inner_c)` if `c` occurs at least twice. In particular

    SP(w) = s_0(w) + s_1(w).

*Proof.* A palindrome starting with `c` also ends with `c`. The only length-1 one is `c`. Any other one is `c q c` with `q` a palindrome (possibly empty). Such `c q c` is a subsequence of `w` if and only if `q` is a subsequence of `inner_c`: any two occurrences of `c` at positions `i < j` enclose a window inside `[f_c, l_c]`, and conversely the occurrences at `f_c` and `l_c` may be used. The map `q -> c q c` is injective and `c` is not in its image. ∎

### The anchor map

For `w` of length `n` and `p` in `PS(w)` define its anchor `alpha_w(p)` in `{0, ..., n-1}` recursively, as in Theorem 3. Set `C_k(w) = |{p in PS(w) : alpha_w(p) = k}|`. For example, for `w = 01010` (`n = 5`) the nine palindromic subsequences split by anchor as

    k = 0: {0};   k = 1: {1, 010};   k = 2: {000, 101, 01010};   k = 3: {11, 0110};   k = 4: {00},

so `(C_0, ..., C_4) = (1, 2, 3, 2, 1)`, row 4 of A204026.

### Lemma 2 (coordinate recurrence and sum)

For every `k`,

    C_k(w) = sum_{c in {0,1}} ( [k = f_c] + [f_c < l_c and k = l_c] + [f_c < k < l_c] C_{k-f_c-1}(inner_c) ),

where the sum is over letters `c` occurring in `w` and `C_j(v) := 0` for `j < 0` or `j >= |v|`. In particular

    SP(w) = sum_{k=0}^{n-1} C_k(w).

*Proof.* By Lemma 1 the palindromes starting with `c` are `c` (anchor `f_c`), `cc` (anchor `l_c`, when `f_c < l_c`) and `c q c` for non-empty `q` in `PS(inner_c)`. By definition the anchor of `c q c` is `f_c + 1 + alpha_{inner_c}(q)`, which equals `k` precisely when `alpha_{inner_c}(q) = k - f_c - 1`; this requires `f_c < k < l_c`. Summing over `c` counts every element of `PS(w)` once. ∎

### Lemma 3 (reversal symmetry)

For every `0 <= k <= n-1`, `C_k(w) = C_{n-1-k}(w^R)`.

*Proof.* By induction on `n`, using Lemma 2. Under reversal, the first and last positions of `c` become `n-1-l_c` and `n-1-f_c`, and the inner window is reversed. If `f_c = l_c`, the single term `[k = f_c]` maps to `[n-1-k = n-1-f_c]`; if `f_c < l_c`, the pair `[k = f_c] + [k = l_c]` is invariant under swapping the two endpoints, and the inner term follows from the induction hypothesis on the reversed inner word. ∎

### Lemma 4 (one-sided Fibonacci bound)

For every non-empty binary word `w` and every `0 <= k <= n-1`,

    C_k(w) <= F_{k+2}.

*Proof.* Strong induction on `k`, simultaneously over all non-empty `w`. Write `c = w_0` and `z = 1 - c`; if `z` occurs in `w`, then `f_z >= 1`.

* `k = 0`: an anchor at `0` forces the palindrome to be the single letter `c` (the double letter `cc`, if present, has anchor `l_c >= 1`, and longer palindromes have anchors inside their outer window, hence `>= 1`). So `C_0(w) = 1 = F_2`.
* `k = 1` (when `n >= 2`): the contribution of `c` is at most `1` (if `l_c = 0` it is `0`; if `l_c = 1` the word `cc` contributes; if `l_c >= 2` the palindromes anchored at `1` starting with `c` correspond to the palindromes of the inner window anchored at `0`, of which there is exactly one). The contribution of `z` is at most `1` (it is the single letter `z` if `f_z = 1`, and `0` if `z` is absent or `f_z >= 2`). Hence `C_1(w) <= 2 = F_3`.
* `k >= 2`: palindromes starting with `c`: if `l_c < k` there are none; if `l_c = k` only `cc` contributes, at most `1 <= F_{k+1}`; if `l_c > k` the palindromes of length at least `3` anchored at `k` correspond to the palindromes of `w[1..l_c-1]` anchored at `k-1`, so by induction there are at most `F_{k+1}` of them. Palindromes starting with `z`: if `f_z > k` or `l_z < k` there are none; if `f_z = k` or `l_z = k` at most one of `z`, `zz` contributes, so at most `1 <= F_k`; if `f_z < k < l_z`, the palindromes of length at least `3` anchored at `k` correspond to palindromes of `w[f_z+1..l_z-1]` anchored at `k-f_z-1 <= k-2`, whose number is at most `F_{k-f_z-1+2} = F_{k-f_z+1} <= F_k`. The two contributions sum to at most `F_{k+1} + F_k = F_{k+2}`. ∎

### Proof of Theorem 3

By Lemma 4 applied to `w`, `C_k(w) <= F_{k+2}`; by Lemmas 3 and 4 applied to `w^R`, `C_k(w) = C_{n-1-k}(w^R) <= F_{n-1-k+2}`. Hence `C_k(w) <= F_{min(k,n-1-k)+2} = T(n-1, k)`.

### Proof of Theorem 1

By Lemma 2 and Theorem 3,

    SP(w) = sum_{k=0}^{n-1} C_k(w) <= sum_{k=0}^{n-1} T(n-1,k) = A238374(n-1) = A(n-1).

For the lower bound let `a_n = 0101...` be the alternating word of length `n` and `S(n) = SP(a_n)`. Lemma 1 gives `S(1) = 1`, `S(2) = 2`, `S(3) = 4` and

    S(n) = 4 + 2 S(n-3)  (n even, n >= 4),     S(n) = 4 + S(n-2) + S(n-4)  (n odd, n >= 5).

The numbers `A(n-1)` satisfy the same recurrences and initial values (this follows directly from the closed forms of `A`), so `S(n) = A(n-1)`. Hence `M(n) = A(n-1)`. ∎

### Proof of Theorem 2

Let `n = |w|`. Since `SP(w) = sum_k C_k(w)`, `C_k(w) <= T(n-1,k)` for every `k` and `sum_k T(n-1,k) = A(n-1) = M(n)`, a word `w` attains the maximum if and only if

    C_k(w) = T(n-1,k)   for every 0 <= k <= n-1.        (E)

We classify the solutions of (E) by strong induction on `n`. The cases `n <= 3` are checked directly (`n = 3`: `T(2,.) = (1,2,1)`, and `C_1(w) = 2` forces `w in {010,101}`). Let `n >= 4` and assume (E). The equality condition in the proof of Lemma 4 at `k = 1` gives `w_1 != w_0` and `w_0` occurs at least twice; applying the same to `w^R` gives `w_{n-2} != w_{n-1}` and `w_{n-1}` occurs at least twice. Write `c = w_0`, `z = 1 - c`; then `w_1 = z`.

*Case A: `w_{n-1} = c`.* Then `w_{n-2} = z`, so `f_c = 0`, `l_c = n-1`, `f_z = 1`, `l_z = n-2`. Let `u = w[1..n-2]` and `v = w[2..n-3]`. For `2 <= k <= n-3`, Lemma 2 gives `C_k(w) = C_{k-1}(u) + C_{k-2}(v)`. (The cases `k = 1` and `k = n-2` give equality directly.) By Theorem 3, `C_{k-1}(u) <= T(n-3,k-1)` and `C_{k-2}(v) <= T(n-5,k-2)`; the Fibonacci row identity

    T(n-1,k) = T(n-3,k-1) + T(n-5,k-2)   (2 <= k <= n-3)

then forces equality in both terms. Hence `C_j(u) = T(n-3,j)` for all `j`: for `1 <= j <= n-4` from the above, and for `j = 0` and `j = n-3` because `C_0(u) = 1 = C_{n-3}(u)` always (Lemma 3 and the base `k = 0`). By induction `u` is alternating or CD. Since `u` starts and ends with `z`: if `u` is alternating then `n-2` is odd and `w = c u c` is alternating; if `u` is CD then `n-2` is even and `w = c u c` is a CD word. (The possibility that `n-2` is even and `u` is alternating cannot occur, because even-length alternating words have different end letters.)

*Case B: `w_{n-1} = z`.* Then `w_{n-2} = c`, and for `2 <= k <= n-3` Lemma 2 gives `C_k(w) = C_{k-1}(U) + C_{k-2}(V)` with `U = w[1..n-3]` and `V = w[2..n-2]`.

* If `n = 2m+1` is odd (`m >= 2`), take `k = m`. Theorem 3 gives `C_{m-1}(U) <= T(2m-3,m-1) = F_m` and `C_{m-2}(V) <= T(2m-3,m-2) = F_m`, so `C_m(w) <= 2 F_m < F_{m+1} + F_m = F_{m+2} = T(2m,m)`, contradicting (E). Hence Case B does not occur for odd `n`.
* If `n = 4`, then `w_0 = c`, `w_1 = z`, `w_2 = c`, `w_3 = z`, so `w = c z c z` is already alternating. If `n = 2m` is even with `m >= 3` (`n >= 6`), the row identity `T(n-1,k) = T(n-4,k-1) + T(n-4,k-2)` for `2 <= k <= n-3`, together with (E), forces `C_j(U) = T(n-4,j)` for `j = 1, ..., n-4` (and hence for all `j`, since `C_0(u) = 1`), and similarly for `V`. By induction, `U` and `V` (of odd length `n-3`) are alternating. Their overlap shows that `w[1..n-2]` is alternating, and `w_0 = c != z = w_1`, `w_{n-2} = c != z = w_{n-1}`; hence `w` is alternating.

Conversely, if `w` is alternating or CD then `w` attains the maximum: for alternating words this is the lower bound of Theorem 1, and for a CD word `w = h h^R` (`h` alternating of length `m`, `n = 2m`) Lemma 1 gives `T_m := SP(h h^R)` with `T_0 = 0`, `T_1 = 2`, `T_2 = 6` and `T_m = 4 + T_{m-1} + T_{m-2}` for `m >= 2`; these are the initial values and recurrence of `A(2m-1)` (from the closed forms), so `T_m = A(2m-1) = M(2m)`. Then `SP(w) = sum_k C_k(w)` equals `sum_k T(n-1,k)` while each term is bounded, so (E) holds. The number of maximal words is therefore `2` for odd `n` and `4` for even `n`. ∎

## Verification

[verify.py](verify.py) checks, by default for all binary words with n <= 16 (pass `20` for a longer run), that `M(n) = A(n-1)`, that exactly 2 (n odd) or 4 (n even) words attain the maximum, and that a word attains the maximum if and only if it is alternating or CD (its SP routine is validated against direct enumeration for n <= 12). It also checks Theorem 3 for all binary words up to the chosen bound (default `n <= 16`): `C_k(w) <= F_{min(k, n-1-k)+2}` for every `k`, with equality for every `k` exactly for the alternating and CD words; and for `n <= 12` it checks `sum_k C_k(w) = SP(w)` against brute force. A short paper [paper.pdf](paper.pdf) (source [paper.tex](paper.tex)) gives the pointwise proof of Theorems 1-3 in full, including the equality analysis via the anchor counts.

[lean/PalindromicSubsequences/Main.lean](lean/PalindromicSubsequences/Main.lean) formalizes Theorems 1 and 2, and [lean/PalindromicSubsequences/Pointwise.lean](lean/PalindromicSubsequences/Pointwise.lean) formalizes Theorem 3 (Lean v4.37.0-rc1, Mathlib v4.37.0-rc1). The main theorem names are `main_bound`, `M_eq` and `attain_iff`, and for the pointwise refinement `C_sum_eq_SP`, `C_reverse`, `C_zero`, `C_le_fib`, `C_le_triangle` and `C_eq_triangle_iff`. The development contains no `sorry` and depends only on `[propext, Classical.choice, Quot.sound]`; all six pointwise/main statements are audited in `lean/Audit.lean`. Run `lake build` in `lean/` to check it.

## References

* K. Mahalingam, P. Pandoh, *Counting scattered palindromes in a finite word*, arXiv:2108.02729 (2021).
* OEIS A238374 (row sums of A204026).
* OEIS A204026 (Fibonacci-min triangle; row `n` is `F_{min(k,n-k)+2}`, `0 <= k <= n`).
* OEIS A306473 (entry for the same quantity; its data are incorrect, see `oeis/A306473.md`).
