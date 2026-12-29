# Minimal Absent Words of Generalized Period-Doubling Words

This result was developed through iterative AI-assisted mathematical proof construction, independent verification, and Lean 4 formalization. The human owner has reviewed the proof structure and verified that the Lean 4 formalization matches the mathematical statements below.

## Setting

Fix an integer $k \ge 2$. Let $\nu_k(x)$ denote the $k$-adic valuation of a positive integer $x$ (the largest $e \ge 0$ with $k^e \mid x$). The *generalized period-doubling word* $p_k = (p_k(n))_{n \ge 0} \in \{0,1\}^{\mathbb{N}}$ is defined by
$$
p_k(n) = \nu_k(n + 1) \bmod 2 \qquad (n \ge 0).
$$
When $k = 2$, $p_2$ is the classical period-doubling word (OEIS [A096268](https://oeis.org/A096268)). A finite word $u \in \{0,1\}^L$ ($L \ge 2$) is a *minimal absent word* (MAW) of $p_k$ if $u$ does not occur as a contiguous factor of $p_k$, while both $u[1..]$ and $u[..L-2]$ do occur. Let $\mathcal{M}_L$ denote the set of minimal absent words of $p_k$ of length $L$ (with $\mathcal{M}_1 = \varnothing$).

For $\beta \in \{0,1\}^m$ ($m \ge 1$), define the lift $\sigma_k(\beta) \in \{0,1\}^{1 + k(m-1)}$ by $\sigma_k(\beta)[jk] = 1 - \beta[j]$ for $0 \le j < m$ and $\sigma_k(\beta)[t] = 0$ whenever $k \nmid t$. For $t \ge 1$, let $\mathrm{core}_k(t) = t / k^{\nu_k(t)}$ be the $k$-free core of $t$.

## Main Results

**Theorem 1.1 (Structural classification).** For every $k \ge 2$ and $L \ge 2$, the set $\mathcal{M}_L$ consists of the following three families:
1. $0^{2k} \in \mathcal{M}_{2k}$ when $L = 2k$;
2. $10^{L-2}1 \in \mathcal{M}_L$ when $2 \le L \le 2k$ and $L \neq k + 1$;
3. $\mathcal{M}_L = \{\sigma_k(\beta) : \beta \in \mathcal{M}_{q+1},\ \beta \neq 1^{q+1}\}$ when $L \equiv 1 \pmod k$ and $L \ge k + 1$, where $q = (L - 1)/k$;
4. $\mathcal{M}_L = \varnothing$ for all other lengths $L$.

Families (1) and (2) coincide in length only at $L = 2k$ (giving the two distinct words $0^{2k}$ and $10^{2k-2}1$), and family (3) is disjoint in length from both (1) and (2).

**Theorem 1.2 (Closed-form cardinality).** For every $k \ge 2$, $|\mathcal{M}_2| = 1$ (with $\mathcal{M}_2 = \{11\}$), and for all $L \ge 3$,
$$
|\mathcal{M}_L| = \phi_k\bigl(\mathrm{core}_k(L - 1)\bigr), \qquad
\phi_k(j) = \begin{cases}
2, & j = 2k - 1, \\
1, & 2 \le j \le 2k - 2, \\
0, & j = 1 \text{ or } j > 2k - 1.
\end{cases}
$$

**Corollary 1.3 (Classical case $k = 2$).** For $p_2$, $|\mathcal{M}_2| = 1$, $|\mathcal{M}_L| = 2$ whenever $L = 3 \cdot 2^e + 1$ ($e \ge 0$), and $\mathcal{M}_L = \varnothing$ for all other lengths.

## Papers and Proofs

- Full publication-ready English paper: [paper.pdf](paper.pdf) (LaTeX source [paper.tex](paper.tex), bibliography [references.bib](references.bib)).
- Complete Chinese mathematical manuscript aligned section-by-section with `paper.tex`: [PROOF.md](PROOF.md).

## Lean 4 Formalization and Verification

All main theorems and supporting lemmas are formalized in Lean 4 (`leanprover/lean4:v4.37.0-rc1`, Mathlib) under `lean/`:

- `lean/Problems/P93.lean`: block law, zero-run characterization, bidirectional column projection criterion (`P93.col_criterion_iff`), three-family structural classification (`P93.maw_three_families`), lifted-family bijection and cardinality recurrence (`P93.mawset_lift_iff`, `P93.mawset_ncard_lift`), and general-$k$ closed-form count (`P93.closed_form_general`). Contains zero `sorry` and zero `native_decide`.
- `lean/Audit.lean`: prints kernel axioms for the exported main theorems, confirming exclusive dependence on `[propext, Classical.choice, Quot.sound]`.

To verify locally:

```bash
cd lean && lake build && lake env lean Audit.lean
python3 ../verify.py
```

[verify.py](verify.py) is a standalone, zero-dependency Python 3 script that cross-checks the block law, $1$-positions, zero runs, exhaustive column projection criterion, three-family structure with window saturation, closed-form counts ($2 \le k \le 9$, $L \le 60$), and large-length spot checks up to $L = 161$ ($W = 1.2 \times 10^6$).
