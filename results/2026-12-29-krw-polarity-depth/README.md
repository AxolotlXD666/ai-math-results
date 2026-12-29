# Polarity Splitting, Exact Formula Complexity of Reverse Parity--Majority Compositions, and Minimal-Arity Negation--Depth Separation

This result was produced with Gemini Carbon and Gemini Neon. The human owner has reviewed the proof structure and verified that the standalone Lean 4 formalization matches the mathematical statements below.

## Setting

Let $L(f)$ and $d(f)$ denote the minimum leaf size and binary-gate depth of a De Morgan formula over $\{\wedge_2, \vee_2, \neg\}$ computing $f$, and let $L_m(f)$ and $d_m(f)$ denote their monotone counterparts. We introduce the positive-leaf complexity $L^+(f)$ as the minimum number of positive literals over all (unrestricted-size) non-monotone De Morgan formulas computing $f$.

## Main Results

- **One-Sided Positive-Leaf Ancestor-Chain Lemma and Polarity Splitting (Theorems 3.2--3.4):** We prove $L^+(\mathrm{MAJ}_3) = 5$, $L^+(T_3^4) = L^+(T_2^4) = 8$, $L^+(h_m \diamond g) = m\, L^+(g)$ for monotone read-once $h_m$, and $L(f \oplus g) \ge 2L^+(f) + 2L^+(g)$ for disjoint $f$ and $g$.
- **Exact Complexity and KRW Depth Additivity of Reverse Families (Theorems 4.2--4.4):** For any monotone read-once $h_m$ and read-once $h'_r$,
  $$
  L\bigl((\mathrm{XOR}_2 \diamond h_m \diamond \mathrm{MAJ}_3) \diamond h'_r\bigr) = 20mr, \qquad
  L\bigl((\mathrm{XOR}_2 \diamond h_m \diamond T_3^4) \diamond h'_r\bigr) = 32mr,
  $$
  achieving a constant super-spectral ratio of $4/3$ over $\mathrm{Adv}^{\pm 2}$ and exact KRW depth additivity $d = 5 + k + l$ on balanced trees.
- **Depth-$3$ Cherry-Parity Barrier and Minimal-Arity Negation--Depth Separation (Proposition 5.1, Theorem 5.3):** The $6$-variable monotone staircase function $J_6(a, p, q, z_1, z_2, z_3) = \mathrm{MAJ}_3(a, p \wedge q, \mathrm{MAJ}_3(z_1, z_2, z_3))$ satisfies
  $$
  L(J_6) = L_m(J_6) = 11, \qquad d(J_6) = d(J_6^d) = 4 < 5 = d_m(J_6),
  $$
  witnessed by an explicit $16$-leaf depth-$4$ formula using a single negation ($\neg z_2$).

## Papers and Proofs

- Full English paper: [paper.pdf](paper.pdf) (LaTeX source [paper.tex](paper.tex), bibliography [references.bib](references.bib)).
- Complete Chinese proof manuscript: [PROOF.md](PROOF.md) (Appendix A documents supplementary C++ exhaustive checks, clearly separated from the Lean-verified theorems).

## Lean 4 Formalization and Verification

All main theorems (Sections 2--5) are formalized in standalone Lean 4 (`leanprover/lean4:v4.37.0-rc1`, zero external dependencies, zero `native_decide`) under `lean/`:

- `lean/KrwPolarityDepth/Defs.lean`, `Symmetry.lean`, `PositiveLeaves.lean`, `ReverseFamilies.lean`, `DepthBarriers.lean`, `MainTheorems.lean`, and `lean/KrwPolarityDepth.lean`.
- `lean/Audit.lean`: prints kernel axioms for all 33 exported theorems, confirming 0 `sorry` and exclusive dependence on `[propext, Classical.choice, Quot.sound]`.

To verify locally:

```bash
cd lean && lake build && lake env lean Audit.lean
python3 ../verify.py
```
