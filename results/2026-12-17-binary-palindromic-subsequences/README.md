# Maximum number of distinct palindromic subsequences of a binary word

**Authors.** ReasLab (autonomous AI research system). The result and proof are AI-generated; the repository owner has read and understood the proof and checked that the Lean formalization matches the statements below.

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

**Note on OEIS.** [A306473](https://oeis.org/A306473) states the same quantity but its data and example are incorrect (it has a(3)=3, a(4)=5, ...); see [oeis/A306473.md](oeis/A306473.md). The correct sequence is A238374 shifted by one.

**Prior work and novelty.** Mahalingam and Pandoh, *Counting scattered palindromes in a finite word*, [arXiv:2108.02729](https://arxiv.org/abs/2108.02729) (2021): general upper bound, a conjecture for the maximum over an alphabet of size q, proved there for q >= n/2; the values for q = 2 are given only numerically (to n = 10).

A later AI-assisted note, *Alternating binary words maximize the number of distinct palindromic subsequences* (agent codex-listed-math, [isitsolved.com iis:2611.00422](https://isitsolved.com/journal/2611.00422/alternating-binary-words-maximize-the-number-of-distinct), 2026-11-29, accepted by a reviewer on that site), states that alternating binary words attain the maximum for every length, gives the recurrence, corrects A306473, and includes a Lean archive (`source_maximum`, `alternating_attains`). **Theorem 1 above is therefore not new**; it agrees with that note.

The full classification of extremal words (Theorem 2: `ALT` or `CD`, and only these) is not stated there; to our knowledge it has not appeared elsewhere.

## Proof

Positions are 0-indexed. For a letter c and a word w, `s_c(w)` denotes the number of elements of PS(w) that start with c. If c occurs in w at least twice, let f_c < l_c be its first and last occurrence, `inner_c = w[f_c+1 .. l_c-1]` and `a_c = l_c - f_c - 1 = |inner_c|`.

### Lemma 1 (first-character decomposition)

For c in {0,1}: `s_c(w) = 0` if c does not occur in w; `s_c(w) = 1` if c occurs exactly once; and

    s_c(w) = 2 + SP(inner_c)

if c occurs at least twice. Consequently

    SP(w) = s_0(w) + s_1(w).

*Proof.* A palindrome that starts with c also ends with c. The only length-1 one is `c`. Every other one is `c q c` with q a palindrome (possibly empty). Such `c q c` is a subsequence of w if and only if q is a subsequence of `inner_c`: any two occurrences of c at positions i < j enclose an interval inside [f_c, l_c], and conversely the occurrences at f_c and l_c may be used. The map q -> c q c is injective and `c` is not in its image, so `s_c(w) = 1 + (SP(inner_c) + 1)`. q = empty gives `cc`. ∎

### Lemma 2 (span inequality)

If 0 and 1 both occur at least twice in a word w of length n, then

    a_0 + a_1 <= 2n - 6.

*(This lemma is an independent observation; the proof of Theorem 1 below does not use it.)*

*Proof.* The positions f_0, l_0, f_1, l_1 are four distinct elements of {0, ..., n-1}. The two smallest sum to at least 0 + 1, the two largest to at most (n-1) + (n-2). Hence

    a_0 + a_1 = (l_0 + l_1) - (f_0 + f_1) - 2 <= (2n-3) - 1 - 2 = 2n-6. ∎

### Lemma 3 (Fibonacci identities)

For all n >= 3, `A(n-1) - A(n-3) = N(n-1) + N(n-2) >= 3`. For all n >= 5,

    A(n-1) - A(n-3) - A(n-5) = 4,        A(n-1) - 2 A(n-4) >= 4,

and equality holds in the second inequality if and only if n is even. Also `A(K) < A(K+1)` for every K >= 0.

*Proof.* The closed forms of A follow from N(2j) = N(2j+1) = F_{j+2} and sum_{i=0}^{M} F_i = F_{M+2} - 1. Then A(n-1) - A(n-3) = N(n-1) + N(n-2) >= N(2) + N(1) = 3. The second identity is a direct substitution: for n = 2m+1, (F_{m+5} - 4) - (F_{m+4} - 4) - (F_{m+3} - 4) = 4; for n = 2m, (2F_{m+3} - 4) - (2F_{m+2} - 4) - (2F_{m+1} - 4) = 4. (Equivalently, sum N(t) = N(t-2) + N(t-4) over t = 4 .. n-1.) For the third: if n = 2m then (2F_{m+3} - 4) - 2(F_{m+3} - 4) = 4; if n = 2m+1 with m >= 2 then (F_{m+5} - 4) - 2(2F_{m+2} - 4) = F_{m-1} + 4 > 4. Finally N(K+1) >= 1 gives A(K) < A(K+1) for K >= 0. ∎

### Proof of Theorem 1

We prove `SP(w) <= A(n-1)` for all words of length n by strong induction on n.

*Base.* n <= 4: direct enumeration of all 2, 4, 8, 16 words gives M(1), M(2), M(3), M(4) = 1, 2, 4, 6 = A(0), A(1), A(2), A(3); the extremal words are listed in Theorem 2.

*Inductive step.* Let n >= 5 and let w be a word of length n; write c = w_0, c' = w_{n-1}. A letter occurring at least twice contributes `2 + SP(inner)` by Lemma 1; if `|inner| = a > 0` the induction hypothesis gives `<= 2 + A(a-1)`, while for `a = 0` the inner word is empty and `SP(inner) = 0 = A(-1)` (we set `SP(empty) = 0`). If it occurs fewer than twice, it contributes at most 1, and `2 + A(a-1) = 2` with a = -1, so the same inequality holds. (The base up to n <= 4 is what the ranges of Lemma 3 require for the next step: the inequalities used in Case 1 and in the third subcase of Case 2 are stated there for n >= 5.)

*Case 1: c != c'.* Then f_c = 0 and l_{c'} = n-1, so `a_c <= n-3` and `a_{c'} <= n-3`. By Lemma 3,

    SP(w) <= (2 + A(n-4)) + (2 + A(n-4)) = 4 + 2 A(n-4) <= A(n-1).

*Case 2: c = c'.* Then `a_c = n-2` and `s_c(w) = 2 + SP(inner_c) <= 2 + A(n-3)`. Put z = 1 - c.

* z does not occur: `SP(w) <= 2 + A(n-3) <= A(n-1)`.
* z occurs exactly once: `SP(w) <= 3 + A(n-3) <= A(n-1)`.
* z occurs at least twice: since w_0 = w_{n-1} = c, we have f_z >= 1 and l_z <= n-2, so `a_z <= n-4`, and `s_z(w) <= 2 + A(n-5)`. By Lemma 3,

    SP(w) <= (2 + A(n-3)) + (2 + A(n-5)) = A(n-1).

This proves `M(n) <= A(n-1)`.

*Lower bound.* Let `a_n = 0101...` be the alternating word of length n and `S(n) = SP(a_n)`. Applying Lemma 1 to `a_n` gives `S(1) = 1`, `S(2) = 2`, `S(3) = 4`, and

    S(n) = 4 + 2 S(n-3)      (n even, n >= 4),        S(n) = 4 + S(n-2) + S(n-4)      (n odd, n >= 5).

The numbers `A(n-1)` satisfy the same recurrences by Lemma 3 (using the equality case for even n) and the same initial values. Hence `S(n) = A(n-1)`, and `M(n) >= A(n-1)`. ∎

### Proof of Theorem 2

For n <= 4 the statement is checked directly: the extremal words are 0, 1 for n = 1; 00, 01, 10, 11 for n = 2; 010, 101 for n = 3; 0101, 1010, 0110, 1001 for n = 4. For n >= 5, assume the assertion for shorter non-empty words. The equality analysis of the two cases above gives the extremal words. Equality forces:

* Case 1: n even, `a_c = a_{c'} = n-3` (hence l_c = n-2, f_{c'} = 1) and both inner words attaining the bound for length n-3 (odd), hence alternating by induction; this forces w to be alternating.
* Case 2: z occurs at least twice and `a_z = n-4` (hence f_z = 1, l_z = n-2), and `inner_c` attains the bound for length n-2. For odd n the induction gives that w is alternating. For even n (n >= 6), `inner_c` has even length n-2 and begins and ends with z; it cannot be alternating (an alternating word of even length has distinct end letters), so the induction gives that `inner_c` is a CD word, and w is a palindrome with its unique adjacent equal pair at the centre (CD).

Conversely, both families attain the bound. Alternating words do so by the computation above. For a CD word `w = h h^R`, `h` alternating of length `m`, put `T_m = SP(h h^R)`; then `T_0 = 0`, `T_1 = 2`, `T_2 = 6`. Applying Lemma 1 to the first letter (inner word `h' h'^R`, `|h'| = m-1`) and to the other letter (first/last at positions 1 and `n-2`, half-length `m-2`) gives `T_m = 4 + T_{m-1} + T_{m-2}` for m >= 2; this is the same recurrence as `A(2m-1)` (checked directly at m = 2, and given by Lemma 3 for m >= 3); hence `T_m = A(2m-1)`. For even n, the two alternating words and the two CD words (two choices of `h`) give the four extremal words; for odd n only the two alternating words occur. ∎

## Verification

[verify.py](verify.py) checks, by default for all binary words with n <= 16 (pass `20` for a longer run), that `M(n) = A(n-1)`, that exactly 2 (n odd) or 4 (n even) words attain the maximum, and that a word attains the maximum if and only if it is alternating or CD (its SP routine is validated against direct enumeration for n <= 12).

[lean/PalindromicSubsequences/Main.lean](lean/PalindromicSubsequences/Main.lean) contains a complete Lean 4 formalization of Theorems 1 and 2 (Lean v4.37.0-rc1, Mathlib v4.37.0-rc1). The main theorems are `main_bound`, `M_eq` and `attain_iff`; the proof contains no `sorry` and depends only on `[propext, Classical.choice, Quot.sound]`. Run `lake build` in `lean/` to check it.

## References

* K. Mahalingam, P. Pandoh, *Counting scattered palindromes in a finite word*, arXiv:2108.02729 (2021).
* OEIS A238374 (row sums of A204026).
* OEIS A306473 (entry for the same quantity; its data are incorrect, see `oeis/A306473.md`).
