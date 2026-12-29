# Super-Spectral Exponential De Morgan Formula Lower Bounds for Balanced Recursive Majority-of-3

During the research and preparation of this work, the author used AI assistance (Gemini Carbon and Gemini Neon). The human author has read and understood the proof ideas, audited the main arguments, and verified that the standalone Lean 4 formalization matches the mathematical statements below.

## Setting

Let $L(f)$ and $L_m(f)$ denote the minimum leaf size of a standard (constant-free) De Morgan formula over $\{\wedge_2, \vee_2, \neg\}$ and a monotone formula over $\{\wedge_2, \vee_2\}$, respectively, computing a non-constant Boolean function $f$. Let $d(f)$ denote the minimum binary-gate depth (equal to the deterministic Karchmer--Wigderson communication depth $D^{\mathrm{KW}}(f)$). For the $h$-level balanced recursive majority-of-3 function $\mathrm{BRecMAJ}_3^h := \mathrm{MAJ}_3^{\diamond h}$ on $N = 3^h$ variables, the squared general quantum adversary bound is $\mathrm{Adv}^{\pm}(\mathrm{BRecMAJ}_3^h)^2 = 4^h = N^{\log_3 4}$, while naive substitution yields $L(\mathrm{BRecMAJ}_3^h) \le 5^h$.

## Main Results

- **Universal $9/2$ Composition Lower Bound (Theorem 1.1):** For every non-constant Boolean function $f : \{0,1\}^n \to \{0,1\}$,
  $$
  L(f \diamond \mathrm{MAJ}_3) \ge \frac{9}{2}\, L(f),
  $$
  and when $f$ is monotone, $L_m(f \diamond \mathrm{MAJ}_3) \ge \frac{9}{2}\, L_m(f)$. The proof introduces a block-restriction shrinkage calculus closed on a five-type family of three-variable block distributions (`FULL`, `COND`, `SINGLE`, `CONST`, `EMPTY`).
- **Exact Sharpness of $2/9$ Shrinkage (Theorem 1.2):** Explicit monotone read-once formulas $T_k$ of size $3k$ attain the $2/9$ shrinkage constant exactly (formalized in Lean 4); additional non-degenerate families $M_k$ and multi-level nested families $A^{(h)}$ are proved in the paper and checked in `verify.py`.
- **Super-Spectral Exponential Lower Bounds for $\mathrm{BRecMAJ}_3^h$ (Theorem 1.3):** For all $h \ge 1$,
  $$
  L_m(\mathrm{BRecMAJ}_3^h) \ge L(\mathrm{BRecMAJ}_3^h) \ge 5 \cdot \left(\frac{9}{2}\right)^{h-1} = \frac{10}{9}\, N^{\log_3(9/2)} \approx \frac{10}{9}\, N^{1.36907},
  $$
  breaking the $4^h$ spectral barrier exponentially, yielding $L(\mathrm{BRecMAJ}_3^2) \ge 23$, $L(\mathrm{BRecMAJ}_3^3) \ge 104$, unconditional super-spectral depth $d(\mathrm{BRecMAJ}_3^3) \ge 7 > 6$, and $d(\mathrm{BRecMAJ}_3^h) - 2h \to \infty$ (Remark 6.1 records the conditional constant sharpening when seeded with an external bound $L(\mathrm{BRecMAJ}_3^2) \ge 25$).

## Papers and Proofs

- Full English paper: [paper.pdf](paper.pdf) (LaTeX source [paper.tex](paper.tex), bibliography [references.bib](references.bib)).
- Complete Chinese proof manuscript: [PROOF.md](PROOF.md).

## Lean 4 Formalization and Verification

Theorems 1.1, 1.2(1), and 1.3 are formalized in standalone Lean 4 (`leanprover/lean4:v4.37.0-rc1`, zero external dependencies) under `lean/`:

- `lean/RecMaj3Shrinkage/Defs.lean`, `LocalMin.lean`, `BlockDist.lean`, `Shrinkage.lean`, `Sharpness.lean`, `BRecMaj3.lean`, and `lean/RecMaj3Shrinkage.lean`.
- `lean/Audit.lean`: prints kernel axioms for all 27 exported theorems, confirming 0 `sorry` and exclusive dependence on `[propext, Classical.choice, Quot.sound]`.

To verify locally:

```bash
cd lean && lake build && lake env lean Audit.lean
python3 ../verify.py
```
