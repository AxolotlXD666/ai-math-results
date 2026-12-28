# Exact De Morgan Formula Sizes of Composed Three-Variable Majority Functions

This result was developed through iterative AI-assisted mathematical proof construction, independent combinatorial restructuring, and standalone Lean 4 formalization. The human owner has reviewed the proof structure and verified that the Lean 4 formalization matches the mathematical statements below.

## Setting

Let $L(f)$ denote the minimum number of leaves of a standard (constant-free) De Morgan formula over $\{\wedge_2, \vee_2, \neg\}$ computing a nonconstant Boolean function $f$, and let $d(f)$ denote the minimum binary-gate depth (where unary $\neg$ gates are pushed to the leaves and do not contribute to depth). By the Karchmer–Wigderson theorem, $d(f) = D^{\mathrm{KW}}(f)$. For disjoint block composition $(f \diamond g)(X^{(1)},\dots,X^{(n)}) := f(g(X^{(1)}),\dots,g(X^{(n)}))$, the general (negative-weight) quantum adversary bound satisfies $L(f) \ge \mathrm{Adv}^{\pm}(f)^2$ and $\mathrm{Adv}^{\pm}(f \diamond g) = \mathrm{Adv}^{\pm}(f)\,\mathrm{Adv}^{\pm}(g)$, while $L(\mathrm{MAJ}_3) = 5 > 4 = \mathrm{Adv}^{\pm}(\mathrm{MAJ}_3)^2$. In general, exact multiplicativity fails (e.g., $L(\mathrm{PARITY}_3) = 10$ whereas Yablonskii's 1954 construction gives $L(\mathrm{PARITY}_9) \le 88 < 10^2$). For $\mathrm{MAJ}_3 \diamond \mathrm{MAJ}_3$, the best prior lower bounds were the adversary bound $L \ge 16$ (Laplante–Lee–Szegedy 2006) and Ueno's monotone lower bound $L_m \ge 20$ (STACS 2009 / *Theor. Comput. Sci.* 2012), with the non-monotone De Morgan value left open; Theorem 1.3 closes both to the exact value $25$.

## Main Results

**Theorem 1.1 (Exact size of $\mathrm{MAJ}_3 \diamond \mathrm{XOR}_2$ and $5/4$ super-spectral preservation).** Let $M_\oplus := \mathrm{MAJ}_3 \diamond \mathrm{XOR}_2$. Then $L(M_\oplus) = 20 > 16 = \mathrm{Adv}^{\pm}(M_\oplus)^2$. More generally, for every $m \ge 1$ and every read-once De Morgan function $h_m$ depending essentially on all $m$ variables, $G_m := \mathrm{XOR}_2 \diamond h_m$ and $H_{6m} := \mathrm{MAJ}_3 \diamond G_m = M_\oplus \diamond h_m$ satisfy
$$
L(G_m) = 4m, \qquad L(H_{6m}) = 20m = L(\mathrm{MAJ}_3)\,L(G_m), \qquad \frac{L(H_{6m})}{\mathrm{Adv}^{\pm}(H_{6m})^2} = \frac{5}{4}.
$$

**Corollary 1.2 (Exact size and depth of $\mathrm{MAJ}_3 \diamond \mathrm{IP}_4$).** For $H_{12} := \mathrm{MAJ}_3 \diamond \mathrm{IP}_4$ (where $\mathrm{IP}_4 = \mathrm{XOR}_2 \diamond \mathrm{AND}_2$),
$$
L(H_{12}) = 40 > 32 = \mathrm{Adv}^{\pm}(H_{12})^2, \qquad d(H_{12}) = D^{\mathrm{KW}}(H_{12}) = 6.
$$

**Theorem 1.3 (Exact size of $\mathrm{MAJ}_3 \diamond \mathrm{MAJ}_3$ and $25/16$ super-spectral amplification).** Let $R := \mathrm{MAJ}_3 \diamond \mathrm{MAJ}_3$. Then $L(R) = 25 > 16 = \mathrm{Adv}^{\pm}(R)^2$. More generally, for every $m \ge 1$ and every read-once De Morgan function $h_m$ depending essentially on all $m$ variables, $\widetilde{H}_{9m} := R \diamond h_m$ satisfies
$$
L(\widetilde{H}_{9m}) = 25m = L(\mathrm{MAJ}_3)^2 L(h_m), \qquad \frac{L(\widetilde{H}_{9m})}{\mathrm{Adv}^{\pm}(\widetilde{H}_{9m})^2} = \left(\frac{5}{4}\right)^2 = \frac{25}{16}.
$$

All intermediate exact values are also established purely combinatorially without computer enumeration: $L(Q_\tau) = 8$, $L(M_5) = 14$, $L(J_4) = 6$, $L(J_5) = 9$, $L(J_6) = L(J_6^d) = 11$, $L(J_7^{\wedge\wedge}) = L(J_7^{\wedge\vee}) = 13$, $L(K_7) = 17$, and $L(F_8) = L(F_8^d) = 19$.

## Papers and Proofs

- Full publication-ready English paper: [paper.pdf](paper.pdf) (LaTeX source [paper.tex](paper.tex), bibliography [references.bib](references.bib)).
- Complete Chinese mathematical manuscript aligned section-by-section with `paper.tex`: [PROOF.md](PROOF.md).

## Lean 4 Formalization and Verification

The main formula-size theorems, the exact binary-gate depth theorem for $\mathrm{MAJ}_3 \diamond \mathrm{IP}_4$, and the Lean versions of the required combinatorial lemmas are formalized in **standalone Lean 4** (`leanprover/lean4:v4.37.0-rc1`, zero external dependencies / no Mathlib) under `lean/` (external theorems on $\mathrm{Adv}^{\pm}$ and $D^{\mathrm{KW}}(f) = d(f)$ are cited from the literature and not formalized here):

- `lean/Maj3FormulaSize/Defs.lean`, `Symmetry.lean`: standard formulas, size, depth, syntactic restriction, NPN/duality symmetries, projection restriction (`comp_readOnce_formula_size`).
- `lean/Maj3FormulaSize/Positions.lean`: tree path geometry, origin-map calculus, exposed-leaf bound, Subbotovskaya sibling elimination, single-occurrence ancestor-chain decomposition, block-level sibling disjointness.
- `lean/Maj3FormulaSize/Ladder.lean`: base sizes, independent-slot bound, ladder exact sizes ($J_4, J_5, J_6, J_6^d, J_7^{\wedge\wedge}, J_7^{\wedge\vee}$), and optimal $J_6$ three-leaf subtree rigidity.
- `lean/Maj3FormulaSize/XorMaj.lean`: $Q_\tau$ 8-leaf rigidity, pure combinatorial $L(M_5) = 14$, Theorem 1.1 (`maj3_comp_xor2_formula_size`, `H6m_exact_size`), and Corollary 1.2 (`maj3_comp_ip4_formula_size`, `maj3_comp_ip4_formula_depth`).
- `lean/Maj3FormulaSize/PropAB.lean`: $K_7$ single-occurrence bounds and exact size $17$, $F_8/F_8^d$ exact size $19$ and uniform absorption-direction rigidity.
- `lean/Maj3FormulaSize/MajMaj.lean`, `MainTheorems.lean`: Theorem 1.3 (`maj3_comp_maj3_formula_size`, `H9m_exact_size`) and `Gm_exact_size`.
- `lean/Audit.lean`: prints kernel axioms for all 28 exported theorems, confirming 0 `sorry` and exclusive dependence on `[propext, Classical.choice, Quot.sound]`.

To verify locally:

```bash
cd lean && lake build && lake env lean Audit.lean
python3 ../verify.py
```

[verify.py](verify.py) independently evaluates every explicit optimal upper-bound formula over its complete truth table ($2^n$ inputs, up to $n = 12$ for $\mathrm{MAJ}_3 \diamond \mathrm{IP}_4$) and checks exact leaf counts and binary-gate depths.
