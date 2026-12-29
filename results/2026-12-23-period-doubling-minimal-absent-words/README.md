# Minimal Absent Words of the Period-Doubling Word

This result was developed with DeepSeek V4.1 Flash 1214 and Gemini Neon, and formalized in Lean 4/Mathlib. The human owner has reviewed the proof structure and verified that the Lean 4 formalization matches the mathematical statements below.

## Setting

The *period-doubling word* $w = w(0)w(1)w(2)\cdots \in \{0,1\}^{\mathbb{N}}$ is defined by
$$
w(2n) = 0, \qquad w(2n+1) = 1 - w(n) \qquad (n \ge 0),
$$
equivalently as the fixed point of the morphism $0 \mapsto 01$, $1 \mapsto 00$ starting from $0$ (OEIS [A096268](https://oeis.org/A096268)), or via $w(n) = \nu_2(n+1) \bmod 2$. Let $\mathrm{Fact}(w)$ be the set of finite contiguous factors of $w$. A binary word $u$ of length $L \ge 1$ is a *minimal absent word* (MAW) of $w$ if $u \notin \mathrm{Fact}(w)$ while both proper factors obtained by deleting its first or last letter belong to $\mathrm{Fact}(w)$. Write $\mathcal{M}_L$ for the set of MAWs of $w$ of length $L$, $\mathcal{M} = \bigcup_{L \ge 1} \mathcal{M}_L$, $\bar{x}$ for the bitwise complement of $x$, and $\iota(x) = x_0 0 x_1 0 \cdots 0 x_{m-1}$ for the zero-interleaving map.

## Main Results

**Theorem 1.1.** Set $L_k = 3 \cdot 2^{k-1} + 1$ for $k \ge 1$, so that $(L_k)_{k \ge 1} = (4, 7, 13, 25, 49, 97, \dots)$. Then:
1. **(Length set)** $\mathcal{M}_L \ne \varnothing$ if and only if $L \in \{2\} \cup \{L_k : k \ge 1\}$.
2. **(Exact counts)** $|\mathcal{M}_2| = 1$ and $|\mathcal{M}_{L_k}| = 2$ for every $k \ge 1$. Consequently, $|\{u \in \mathcal{M} : |u| \le L_k\}| = 2k + 1$.
3. **(Explicit recurrence)** $\mathcal{M}_2 = \{11\}$, $\mathcal{M}_4 = \{0000, 1001\}$, and for every $k \ge 2$,
$$
\mathcal{M}_{L_k} = \iota\bigl(\overline{\mathcal{M}_{L_{k-1}}}\bigr).
$$

In particular, $|\mathcal{M}| = \infty$. The first four nonempty levels are $\mathcal{M}_2 = \{11\}$, $\mathcal{M}_4 = \{0000, 1001\}$, $\mathcal{M}_7 = \{0010100, 1010101\}$, and $\mathcal{M}_{13} = \{0010001000100, 1010001000101\}$.

## Papers and Proofs

- Full publication-ready English paper: [paper.pdf](paper.pdf) (LaTeX source [paper.tex](paper.tex), bibliography [references.bib](references.bib)).
- Complete Chinese mathematical manuscript aligned section-by-section with `paper.tex`: [PROOF.md](PROOF.md).

## Lean 4 Formalization and Verification

Theorem 1.1 is formalized in Lean 4/Mathlib under `lean/`:

- `lean/Problems/P87.lean`: specializes the generalized period-doubling development in `lean/Problems/P93.lean` to $k = 2$, exporting `P87.maw_length_set`, `P87.maw_card_two`, `P87.maw_card_Lk`, `P87.maw_recursion`, `P87.maw_recursion_iota`, `P87.maw_two_set`, `P87.maw_four_set`, and `P87.maw_lengths_unbounded`.
- `lean/Audit.lean`: prints kernel axioms for the four main exported theorems (`P87.maw_length_set`, `P87.maw_card_two`, `P87.maw_card_Lk`, `P87.maw_recursion`), confirming 0 `sorry`, 0 `native_decide`, and exclusive dependence on `[propext, Classical.choice, Quot.sound]`.

To verify locally:

```bash
cd lean && lake build Problems.P87 && lake env lean Audit.lean
python3 ../verify.py
```

[verify.py](verify.py) is a standalone, zero-dependency Python 3 script that exhaustively verifies the even-odd factor dichotomy for all $2^L$ binary words with $1 \le L \le 16$, checks zero runs up to $10^6$ letters, verifies the base factor sets $\mathrm{Fact}_2, \mathrm{Fact}_3, \mathrm{Fact}_4$ and $\mathcal{M}_4$, and confirms the length set, counts, reduction recurrence, and window stability for all $L \le 100$.
