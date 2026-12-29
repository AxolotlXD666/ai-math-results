# Exact General DAG Boolean Circuit Complexity and the Wire-Split Reuse Spectrum

This result was produced with Gemini Carbon and Gemini Neon. The human owner has reviewed the proof structure and verified that the standalone Lean 4 formalization matches the mathematical statements below.

## Setting

We study exact gate complexity $C_{\mathcal{B}, R}(f)$ for fan-in-$2$ directed acyclic Boolean circuits over the four bases $B_m \subseteq DM_0 \subseteq U_2 \subseteq B_2$, parameterized by the wire-split reuse budget $R(C) = \sum_{g} \max(\mathrm{out}_C(g) - 1, 0)$ interpolating continuously between formulas ($R = 0$) and unrestricted circuits ($R = \infty$).

## Main Results

- **Euler Wire-Split Identity and Universal $R$-Reuse Projection Lifting (Theorem 2, formalized in Lean 4):** Every dead-free circuit satisfies $s(C) + 1 = W_{\mathrm{in}}(C) + R(C)$, and for disjoint block composition with read-once $g$ on $m$ variables,
  $$
  C_{\mathcal{B}, R}(f \diamond g) \ge \min_{0 \le r \le R}\bigl(m \cdot C_{\mathcal{B}, r}(f) - (m-1)(r-1)\bigr).
  $$
- **Exact Unrestricted $U_2$-Complexity of Read-Once Trees (Theorem 1):** Every read-once tree $T$ with $m$ $\mathrm{MAJ}_3$-nodes, $x_\oplus$ $\mathrm{XOR}_2$-nodes, and $a$ $\{\mathrm{AND}_2, \mathrm{OR}_2\}$-nodes has exact complexity $C_{U_2}(T) = 4m + 3x_\oplus + a$, yielding $C_{U_2}(\mathrm{MAJ}_3^{\diamond h}) = 2(3^h - 1)$.
- **Exact Reuse Spectra and $DM_0$-vs-$U_2$ Separation (Theorems 3--4, Proposition 5.1):** An asymptotically sharp factor-$2$ separation between $DM_0$ and $U_2$ on $G_m = \mathrm{XOR}_2 \diamond h_m$, exact two-phase piecewise-linear $U_2$ spectrum on $H_{6m} = \mathrm{MAJ}_3 \diamond G_m$ via $R=1$ cherry-triangle rigidity, and exact $B_2$ right-XOR/$\mathrm{IP}_4$ additivity for outer functions depending essentially on all inputs.

## Papers and Proofs

- Full English paper: [paper.pdf](paper.pdf) (LaTeX source [paper.tex](paper.tex), bibliography [references.bib](references.bib)).
- Complete Chinese proof manuscript: [PROOF.md](PROOF.md).

## Lean 4 Formalization and Verification

The foundational circuit model, dead-free reduction, Euler wire-split identity, $1$-/$2$-/$3$-gate restriction drop lemmas, and universal $R$-reuse projection lifting theorem (7 exported theorems) are formalized in standalone Lean 4 (`leanprover/lean4:v4.37.0-rc1`, zero external dependencies) under `lean/`:

- `lean/DagReuseSpectrum/CircuitDefs.lean`, `CircuitSimplify.lean`, and `lean/DagReuseSpectrum.lean`.
- `lean/Audit.lean`: prints kernel axioms for all 7 exported theorems, confirming 0 `sorry` and exclusive dependence on `[propext, Classical.choice, Quot.sound]`.

Theorems 1, 3, 4, and Proposition 5.1 are proved combinatorially in `paper.tex` and `PROOF.md` and checked on small instances by `verify.py`.

To verify locally:

```bash
cd lean && lake build && lake env lean Audit.lean
python3 ../verify.py
```
