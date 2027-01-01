# Wigner-Semicircle Degree-4 Balayage-Chebyshev Bound ($\mathrm{bs}(f) \le 0.49\,\deg(f)^2$) and Numerical Study of the Spectral-$L_1$ Floor

During the research and preparation of this work, the author used AI assistance (Gemini Carbon). The human author has read and understood the proof ideas, audited the main arguments, and verified that the Lean 4 formalization matches the mathematical statements below.

## Setting

In companion entry **M06**, single-pair ($\pm i$) degree-2 Balayage-Chebyshev interpolation establishes $\mathrm{bs}(f) \le \frac{1}{2}\,\deg(f)^2$ ($d \ge 129$). Single-pair balayage reaches a ceiling around $0.496\,\deg(f)^2$. Note also the contemporaneous December 2026 working paper by Eriksson reporting asymptotic $\limsup \mathrm{bs}(f)/d^2 \le 0.49$; our contribution here is an explicit analytic Wigner-semicircle degree-4 quadruplet Balayage-Chebyshev construction with an explicit finite-degree threshold ($d \ge 398$) and a discrete Parseval $L_1/H^\infty$ norm equivalence alongside a numerical study of the spectral-$L_1$ relaxation's asymptotic floor.

## Main Results

- **Wigner-Semicircle Bound (Theorem 1.1):** For every total Boolean function $f : \{0,1\}^n \to \{0,1\}$ with $\deg(f) \ge 398$,
  $$
  \mathrm{bs}(f) \le \frac{49}{100}\,\deg(f)^2 = 0.49\,\deg(f)^2
  $$
  (and $\mathrm{bs}(f) \le 0.49\,\deg(f)^2 + 1576$ for all $\deg(f) \ge 1$). The construction places symmetric complex quadruplets $\{e^{\pm i\phi_s}, -e^{\pm i\phi_s}\}$ at the Wigner semicircle quantiles on $[\frac{\pi}{2}-\Delta, \frac{\pi}{2}+\Delta]$ ($\Delta = 0.575$, $\varepsilon = 0.1180$), using exact real-coefficient degree-4 balayage factors $B_s(w) = 1 - \frac{2\cos 2\psi_s}{R_s^2} w^2 + \frac{1}{R_s^4} w^4$ and the closed-form semicircle logarithmic potential $u^2 - \frac{1}{2} - \log 2$.
- **Discrete Parseval $L_1/H^\infty$ Norm Equivalence (Proposition 1.2) & Numerical Floor Conjecture (Conjecture 1.3):** Via discrete Parseval on the $(d+1)$-th roots of unity,
  $$
  \max_{|z|=1} |P(z)| \le \sum_{j=0}^d |a_j| \le \sqrt{d+1}\, \max_{|z|=1} |P(z)|.
  $$
  Discretized LP solutions of the associated superharmonic obstacle problem provide numerical evidence for a conjectured spectral-$L_1$ asymptotic floor near $c^*_{L_1} \approx 0.4848$ (not proved analytically here).

## Papers and Proofs

- Full English paper: [paper.pdf](paper.pdf) (LaTeX source [paper.tex](paper.tex), bibliography [references.bib](references.bib)).
- Complete Chinese proof manuscript: [PROOF.md](PROOF.md).

## Lean 4 Formalization and Verification

All core $L_1/H^\infty$ norm-equivalence, degree-4 quadruplet Balayage factorization, real-coefficient, Poisson removal, and Wigner semicircle CDF theorems (12 audited theorems across `Balayage049` and its dependencies) are formally verified in Lean 4 (`leanprover/lean4:v4.37.0-rc1`, with Mathlib `v4.37.0-rc1`) under `lean/`; the finite-degree ranges ($398 \le d \le 6999$) and the infinite tail ($d \ge 7000$) are certified by Python scripts under `scripts/`.

To verify locally:

```bash
cd lean && lake build && lake env lean Audit.lean
python3 ../verify.py
```
