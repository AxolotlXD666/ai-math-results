# Tighter $\alpha$-EFX Inapproximability for Complement-Free Chores with Three Agents

Three explicit three-agent counterexamples tightening the $\alpha$-EFX inapproximability lower bounds for monotone complement-free (subadditive and submodular / weighted-coverage) chores, beating both three-agent records of Christoforidis (`arXiv:2605.21448`, 2026):

| Cost Class | Prior 3-Agent SOTA (`arXiv:2605.21448`) | This Work | Chores ($m$) | Gap $\alpha - 1$ Gain |
| :--- | :--- | :--- | :--- | :--- |
| Monotone Subadditive | $2^{1/3} \approx 1.25992$ ($m = 6$) | **$\sqrt{2} \approx 1.41421$** (3 non-zero levels) | 8 | **+59.4%** |
| Monotone Submodular (Weighted Coverage) | $20/19 \approx 1.05263$ ($m = 6$, 6 atoms) | **$\frac{1+\sqrt{37}}{6} \approx 1.18046$** (6 atoms) | 9 | **3.43x** |
| Compact 4-Atom Submodular (Weighted Coverage) | $20/19 \approx 1.05263$ ($m = 6$, 6 atoms) | **$\frac{2}{\sqrt{3}} \approx 1.15470$** (compact 4-atom construction) | 7 | **2.94x** |

By a uniform linear perturbation $c_i^\varepsilon(S) = c_i(S) + \varepsilon |S|$, for every fixed $\alpha < \alpha^*$ there exists $\varepsilon_0(\alpha) > 0$ such that for all $0 < \varepsilon < \varepsilon_0(\alpha)$ the strictly monotone perturbed instance admits no $\alpha$-$\mathrm{EFX}$ (equivalently, no $\alpha$-$\mathrm{EFX}_+$) allocation (note that $\varepsilon_0$ depends on $\alpha$, and adding $\varepsilon|S|$ introduces singleton coverage atoms).

## Verification

- **Lean 4 (100% end-to-end, zero `sorry`, zero `native_decide`)**:
  - Source: `lean/ChoresEfxInapprox.lean` (Lean `v4.37.0-rc1` + Mathlib)
  - Axiom audit: `lean/Audit.lean` confirms all 6 audited theorems depend only on `[propext, Classical.choice, Quot.sound]`:
    - `ChoresEfxInapprox.strictly_monotone_perturbation`
    - `ChoresEfxInapprox.strictly_monotone_alphaEFX_transfer`
    - `ChoresEfxInapprox.weightedCoverage_submodular`
    - `ChoresEfxInapprox.no_alphaEFX_subadditive_sqrt2`
    - `ChoresEfxInapprox.no_alphaEFX_submodular_sqrt37`
    - `ChoresEfxInapprox.no_alphaEFX_submodular_4atom_sqrt3`
- **Standalone Exact Algebraic Verifier (zero dependencies, zero floating-point)**:
  ```bash
  python3 verify.py
  ```
  Independently verifies normalization, monotonicity, subadditivity/submodularity, and all $3^7 = 2{,}187$, $3^8 = 6{,}561$, and $3^9 = 19{,}683$ allocations in exact quadratic fields $\mathbb{Q}(\sqrt{2})$, $\mathbb{Q}(\sqrt{37})$, and $\mathbb{Q}(\sqrt{3})$.

## Files

- `paper.tex`, `references.bib`, `paper.pdf` — Formal manuscript
- `PROOF.md` — Chinese proof summary and exposition
- `lean/ChoresEfxInapprox.lean`, `lean/Audit.lean`, `lean/lakefile.toml`, `lean/lean-toolchain`, `lean/lake-manifest.json` — Lean 4 formalization
- `verify.py` — Independent exact algebraic verifier
- `result.json` — Structured result metadata
