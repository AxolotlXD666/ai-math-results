# Factor Period Profiles of $\nu_2$-Toeplitz Words

This result was produced with DeepSeek V4.1 Flash 1214 and Gemini Neon. The result and proof are AI-generated; the author has read and understood the proof and checked that the Lean 4 formalization matches the statements below.

## Setting

Let $\nu_2(n) = \max\{t \ge 0 : 2^t \mid n\}$ denote the $2$-adic valuation of a positive integer $n$. Given a function $f : \mathbb{Z}_{\ge 0} \to \Sigma$, the associated $\nu_2$-Toeplitz word is the infinite sequence $c_f = (c_f(j))_{j \ge 1}$ defined by
$$
c_f(j) = f(\nu_2(j)) \qquad (j \ge 1).
$$
For an integer $p \ge 1$, a factor $c_f(i) c_f(i+1) \cdots c_f(i+\ell-1)$ of length $\ell$ has period $p$ if $c_f(i+k) = c_f(i+k+p)$ for all $0 \le k < \ell - p$. The factor period profile $L_f(p)$ is the supremum of all lengths $\ell$ of factors of $c_f$ having period $p$.

Write $p = 2^t m$ with $t = \nu_2(p)$ and $m$ odd, and define the difference set $B_t = \{u \ge 1 : f(t+u) \neq f(t)\}$ and the scaled mismatch set $M_t(m) = \{y \ge 1 : c_f(2^t y) \neq c_f(2^t y + p)\}$.

## Main Results

- **Scaled Mismatch Criterion and Gap Framework.** Every mismatch $c_f(j) \neq c_f(j+p)$ occurs at a multiple $j = 2^t y$ with $y \in M_t(m)$, and $y \in M_t(m)$ if and only if either $y$ is even with $\nu_2(y) \in B_t$, or $y$ is odd with $\nu_2(y+m) \in B_t$. Whenever $G \ge 1$ is the maximum gap between consecutive elements of $M_t(m) \cup \{0\}$, the profile satisfies $L_f(p) = p + 2^t G - 1$.
- **Theorem 1 (Full difference set, $B_t = \mathbb{Z}_{\ge 1}$).** If $f(t+u) \neq f(t)$ for all $u \ge 1$, then $M_t(m) = \mathbb{Z}_{\ge 1}$, $G = 1$, and
$$
L_f(p) = p + 2^t - 1.
$$
In particular, this holds for every injective $f$ and every $p \ge 1$, including the ruler (Zimin) word $f(s) = s + 1$.
- **Theorem 2 (Odd difference set, $B_t = 2\mathbb{Z}_{\ge 0} + 1$).** If $B_t$ is the set of all odd positive integers, then $G = 3$ for every odd $m \ge 1$ (proved via a $3$-block covering upper bound and an explicit witness table modulo $16$), and
$$
L_f(p) = p + 3 \cdot 2^t - 1.
$$
In particular, this holds for the period-doubling word $f(s) = s \bmod 2$ and every $p \ge 1$.
- **Theorem 3 (Degenerate case, $B_t = \varnothing$).** If $f(t+u) = f(t)$ for all $u \ge 1$, then $c_f(j + 2^t) = c_f(j)$ for all $j \ge 1$; the entire word is $2^t$-periodic and $L_f(p) = \infty$.
- **Theorem 4 (Counterexample boundary, $f_3(s) = s \bmod 3$).** For $f_3(s) = s \bmod 3$, we have $\nu_2(2) = \nu_2(6) = 1$, yet $L_{f_3}(2) = 7$ and $L_{f_3}(6) = 9$, so $L_{f_3}(2) - 2 = 5 \neq 3 = L_{f_3}(6) - 6$. Consequently, $L_f(p) - p$ need not depend only on $\nu_2(p)$ in general.

## Papers and Proofs

- Full publication-ready English paper: [paper.pdf](paper.pdf) (LaTeX source [paper.tex](paper.tex), bibliography [references.bib](references.bib)).
- Complete Chinese mathematical manuscript aligned section-by-section with `paper.tex`: [PROOF.md](PROOF.md).

## Lean 4 Formalization and Verification

The main theorems and supporting lemmas are formalized in Lean 4 (`leanprover/lean4:v4.37.0-rc1`, Mathlib `v4.37.0-rc1`) under `lean/`:

- `lean/Problems/P94.lean`: defines `nu2`, `c`, `Bset`, `Mset`, `PeriodAt`, and `HasPeriodLen`, and proves 96 theorems with 0 `sorry` and 0 `native_decide`, including `nu2_add_trichotomy`, `Mset_iff`, `period_bound_of_gap`, `period_exists_of_witness`, `theorem1`, `theorem2`, `theorem3_period`, `CE_L2_eq_7`, `CE_L6_eq_9`, and `CE_no_uniform_g`.
- `lean/Audit.lean`: prints kernel axioms for all six exported main theorems, confirming exclusive dependence on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

To verify locally:

```bash
cd lean && lake build && lake env lean Audit.lean
python3 ../verify.py
```

[verify.py](verify.py) is a standalone zero-dependency Python 3 script that independently checks the $2$-adic trichotomy, scaled mismatch criterion, closed-form profiles for $f(s) = s + 1$ and $f(s) = s \bmod 2$, the modulo-$16$ witness table, the degenerate $2^t$-periodic case, the counterexample $f_3(s) = s \bmod 3$ with explicit witnesses, and small-set numerical support for the open $m$-independence characterization.
