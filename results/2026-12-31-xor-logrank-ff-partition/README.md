# Finite-Field Affine Partitions Refuting Single-Step Greedy Potentials for the XOR Log-Rank Conjecture

During the research and preparation of this work, the author used AI assistance (Gemini Carbon). The human author has read and understood the proof ideas, audited the main arguments, and verified that the Lean 4 formalization matches the mathematical statements below.

## Main Results

Let $f : \mathbb{F}_2^n \to \{\pm 1\}$ be a Boolean function with Fourier sparsity $s = |\operatorname{supp}(\widehat{f})|$ and spectral $L_1$ norm $L = \|\widehat{f}\|_1 \le \sqrt{s}$. The best known upper bound on the minimum monochromatic affine subspace codimension (and XOR communication complexity) has been stuck at $\widetilde{O}(\sqrt{s})$ for over a decade (Tsang--Wong--Xie--Zhang, FOCS 2013; Shpilka--Tal--Volk, 2014).

1. **Exact Hyperplane $L_1$-Drop Identity:** For every nonzero $\alpha \in \mathbb{F}_2^n$,
   $$
   \frac{\|\widehat{f_0}\|_1 + \|\widehat{f_1}\|_1}{2} = \|\widehat{f}\|_1 - \Delta(\alpha),
   \qquad
   \Delta(\alpha) := \sum_{\{\beta, \beta \oplus \alpha\}} \min\bigl(|\widehat{f}(\beta)|,\, |\widehat{f}(\beta \oplus \alpha)|\bigr).
   $$
2. **Exact Finite-Field Affine Partition:** Over $F = \mathbb{F}_{2^d}$ with $\operatorname{Tr}(\lambda) = 1$ and $H = \ker(\operatorname{Tr})$, the $2^d$ codimension-$d$ affine subspaces
   $$
   V_a := \bigl\{(a(v + \lambda), v) : v \in H\bigr\} \subseteq F \times H \cong \mathbb{F}_2^{2d-1} \qquad (a \in F)
   $$
   form an exact disjoint partition of $\mathbb{F}_2^{2d-1}$ such that every nonzero frequency $\alpha \in \mathbb{F}_2^{2d-1}$ lies in $V_a^\perp$ for **either $0$ or exactly $2$** values of $a \in F$.
3. **Quantitative $O(\sqrt{s})$ Barrier for Single-Step Hyperplane Progress Lemmas:** Sharpening the $O(s^{5/6})$ folding barrier of Hatami--Hosseini--Lovett--Ostuni (ICALP 2024) to $O(\sqrt{s})$, defining $f_d(u, v, y) := (-1)^{y_{u(v+\lambda)^{-1}}}$ and the hybrid function $F_{d,2}(u, v, y) := \sum_{a \in F} \mathbf{1}_{V_a}(u, v)\,\mathrm{AND}_2(y^{(a)}_1, y^{(a)}_2)$ (with $y \in \{0,1\}$ and $\mathrm{AND}_2(y_1, y_2) = 1 - 2 y_1 y_2$) yields $s = \Theta(4^d)$, $L = \Theta(2^d) = \Theta(\sqrt{s})$, $\|\widehat{F_{d,2}}\|_\infty = 1/2$, and $\operatorname{codim}_{\min}(F_{d,2}) = d + 1 = O(\log s)$ (full monochromatic partition codimension $d+2$), yet under **every** single hyperplane restriction $\langle \alpha, \cdot \rangle = b$:
   - $L$ drops by at most $3/2$ (rate $O(1/\sqrt{s})$),
   - $s$ drops by at most $\frac{9}{2}\cdot 2^d = O(\sqrt{s})$, and
   - $\|\widehat{F_{d,2}}\|_\infty$ grows by at most $2^{-d-1} = O(1/\sqrt{s})$.
   This rules out any uniform single-step progress lemma guaranteeing $\Delta L = \omega(1)$, $\Delta s = \omega(\sqrt{s})$, or relative $\|\widehat{f}\|_\infty$ growth $\omega(1/\sqrt{s})$.

## Papers and Proofs

- Full English paper: [paper.pdf](paper.pdf) (LaTeX source [paper.tex](paper.tex), bibliography [references.bib](references.bib)).
- Complete Chinese proof manuscript: [PROOF.md](PROOF.md).

## Lean 4 Formalization and Verification

All 13 algebraic, Walsh--Fourier bridge, and counterexample theorems (including `abs_fdHat_eq_fdSpecAbs` and `fd_walsh_hyperplane_l1_drop_le_one`, 858 LOC) are formally verified in Lean 4 (`v4.37.0-rc1` + Mathlib) under `lean/XorLogrankPartition.lean` and audited by `lean/Audit.lean` (0 `sorry`, `[propext, Classical.choice, Quot.sound]` only). `verify.py` additionally checks exact truth-table FWHT spectra and single-sided hyperplane folding on $f_1, f_2, f_3, F_{1,2}, F_{2,2}$.

```bash
cd lean && lake build && lake env lean Audit.lean
python3 ../verify.py
```
