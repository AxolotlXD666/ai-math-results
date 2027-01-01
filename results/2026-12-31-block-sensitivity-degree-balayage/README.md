# A Half-Quadratic Upper Bound $\mathrm{bs}(f) \le \frac{1}{2}\deg(f)^2$ via Fourier $L_1$ Granularity and Degree-2 Balayage-Chebyshev Interpolation

During the research and preparation of this work, the author used AI assistance (Gemini Carbon). The human author has read and understood the proof ideas, audited the main arguments, and verified that the Lean 4 formalization matches the mathematical statements below.

## Setting

For a total Boolean function $f : \{0,1\}^n \to \{0,1\}$, let $\mathrm{bs}(f)$ denote its block sensitivity and $\deg(f)$ its real polynomial degree. Classical quadratic upper bounds $\mathrm{bs}(f) \le c\,\deg(f)^2$ improved from $c = 2$ (Nisan--Szegedy, 1994) to $c = 1$ (Tal, 2013) and $c = 3/5 = 0.60$ for $\deg(f) \ge 4$ (Correia, 2026). Every method relying only on the real-axis boundedness $|P(x_k)| \le 1$ of the symmetrized univariate polynomial $P$ on the Hamming grid encounters a sharp Chebyshev extremal barrier at $c_{\mathrm{Cheb}} \approx 0.58206$.

## Main Results

Exploiting the Boolean-specific Fourier granularity $2^{d-1}\widehat{g}(S) \in \mathbb{Z}$, we establish $\|\widehat{g}\|_1 \le 2^{d-1}$ and the global complex unit-disk bound $|P(z)| \le C(b,d)\,2^{d-1}$ ($|z| \le 1$). Combining this with mixed real--complex Lagrange interpolation and the exact degree-2 Balayage-Chebyshev polynomial ($\alpha = 3 - 2\sqrt{2}$) yields:

- $\mathrm{bs}(f) \le \frac{9}{16}\,\deg(f)^2 = 0.5625\,\deg(f)^2$ for all $\deg(f) \ge 4$,
- $\mathrm{bs}(f) \le \frac{11}{20}\,\deg(f)^2 = 0.55\,\deg(f)^2$ for all $\deg(f) \ge 7$,
- $\mathrm{bs}(f) \le \frac{53}{100}\,\deg(f)^2 = 0.53\,\deg(f)^2$ for all $\deg(f) \ge 10$,
- **Half-Quadratic Theorem:** $\mathrm{bs}(f) \le \frac{1}{2}\,\deg(f)^2 = 0.50\,\deg(f)^2$ for all $\deg(f) \ge 129$ (and also $\deg(f) = 128$), cutting Tal's bound in half and Nisan--Szegedy's bound by a factor of four.

For the analytic Wigner-semicircle degree-4 Balayage extension pushing the bound to $0.49\,\deg(f)^2$ ($d \ge 398$) and numerical investigation of the spectral-$L_1$ asymptotic floor, see the companion entry **M07** (`2026-12-31-block-sensitivity-wigner-balayage`). Note also contemporaneous December 2026 working papers by Eriksson (asymptotic $0.5436$ and $0.49$) and Dsouza (low-degree Lean bounds $B_4 \le 9, \dots, B_{10} \le 52$).

## Papers and Proofs

- Full English paper: [paper.pdf](paper.pdf) (LaTeX source [paper.tex](paper.tex), bibliography [references.bib](references.bib)).
- Complete Chinese proof manuscript: [PROOF.md](PROOF.md).

## Lean 4 Formalization and Verification

All core Fourier, Krawtchouk, degree-2 Balayage, and mixed-Lagrange foundation theorems (26 theorems across 3 modules) are formally verified in Lean 4 (`leanprover/lean4:v4.37.0-rc1`, with Mathlib `v4.37.0-rc1`) under `lean/`; the finite-degree ranges and the zero-magic-constant infinite tail $d \ge 5500$ are certified by Python interval-arithmetic (`mpmath.iv`) and IEEE-754 scripts under `scripts/`.

- `lean/BlockSensitivityDegreeBalayage/BooleanFourierL1.lean` (7 theorems),
- `lean/BlockSensitivityDegreeBalayage/BlockSensitivityDeg.lean` (10 theorems, including exact rational refutations for $d = 4, 5, 6, 7$),
- `lean/BlockSensitivityDegreeBalayage/Balayage050.lean` (9 theorems, including exact degree-2 Balayage identities and `mixed_lagrange_refutation`),
- `lean/Audit.lean`: audits all 26 exported theorems (0 `sorry`, `[propext, Classical.choice, Quot.sound]` only).

To verify locally:

```bash
cd lean && lake build && lake env lean Audit.lean
python3 ../verify.py
```
