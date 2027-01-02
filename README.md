# AI Mathematics Results

This repository contains mathematical manuscripts, proof artifacts, independent verification scripts, and Lean 4 formalizations produced with AI models. The human author has read and understood the proof ideas, audited the main arguments, and verified that each Lean 4 formalization matches the theorem statements given in the corresponding paper and README.

All entries in this collection carry machine-checked Lean 4 formalizations verified in continuous integration (zero `sorry`, zero `native_decide`, and standard kernel axioms `propext`, `Classical.choice`, and `Quot.sound` only). Where a manuscript also includes supplementary combinatorial theorems or finite exhaustive checks not yet formalized in Lean, each paper and directory states that boundary explicitly. If any error or gap is found in unformalized portions or exposition, we will record and fix it promptly.

This repository is intended as an open archive for independent inspection rather than a peer-reviewed publication. We defer to the mathematical and theoretical computer science community on matters of credit, precedence, and concurrent work.

## Navigating the collection

The current catalogue contains 16 self-contained results organized into four research families (`Number Theory`, `Algorithmic Game Theory & Fair Division`, `Boolean Function & Circuit Complexity`, and `Combinatorics on Words`):

- Each entry lives under [`results/<date>-<slug>/`](results/) with a uniform layout: `paper.pdf`, `paper.tex`, and `references.bib` (English manuscript), `PROOF.md` (detailed Chinese proof manuscript, where provided), `verify.py` (standalone Python 3 check), `result.json` (machine-readable metadata), and `lean/` (standalone Lean 4 project with `Audit.lean`).
- Every `results/*/lean` project and accompanying `verify.py` script is built and audited automatically by [GitHub Actions](.github/workflows/lean.yml).

### Number Theory

| ID | Result | Main Statement | AI Models | Artifacts |
| :--- | :--- | :--- | :--- | :--- |
| **M11** | [Four New Narrow Admissible `k`-Tuple Upper Bounds (`k = 1473, 3096, 3097, 3098`)](results/2027-01-02-narrow-admissible-ktuples/) | Two base constructions yielding four explicit admissible `k`-tuples strictly improving MIT Polymath8 database entries (Engelsma, entry date 2013-06-27): `H(1473) ≤ 12060` (`-6`), `H(3096) ≤ 27562` (`-4`), `H(3097) ≤ 27570` (`-4`), and `H(3098) ≤ 27578` (`-2`), formally verified end-to-end in pure Lean 4 (`8` theorems, zero Mathlib, zero `sorry` / `native_decide`). | Gemini Carbon | [Paper](results/2027-01-02-narrow-admissible-ktuples/paper.pdf) · [Lean 4](results/2027-01-02-narrow-admissible-ktuples/lean/) |

### Algorithmic Game Theory & Fair Division

| ID | Result | Main Statement | AI Models | Artifacts |
| :--- | :--- | :--- | :--- | :--- |
| **M10** | [Tighter `α`-EFX Inapproximability for Complement-Free Chores with Three Agents](results/2027-01-02-chores-efx-inapproximability/) | Explicit 3-agent counterexamples breaking both three-agent bounds of Christoforidis (`arXiv:2605.21448`): monotone subadditive `α < √2 ≈ 1.41421` (`m = 8`, 3 non-zero levels `{1, √2, 2}`, `+59.4%` gap over `2^(1/3)`), 6-atom weighted-coverage / submodular `α < (1 + √37)/6 ≈ 1.18046` (`m = 9`, `3.43×` gap over `20/19`), compact 4-atom submodular `α < 2/√3 ≈ 1.15470` (`m = 7`), plus fixed-`α` strictly monotone `EFX₀ = EFX₊` perturbation transfer (`6` Lean theorems, zero `sorry` / `native_decide`). | Gemini Carbon | [Paper](results/2027-01-02-chores-efx-inapproximability/paper.pdf) · [Lean 4](results/2027-01-02-chores-efx-inapproximability/lean/) |

### Boolean Function & Circuit Complexity

| ID | Result | Main Statement | AI Models | Artifacts |
| :--- | :--- | :--- | :--- | :--- |
| **M01** | [Exact De Morgan Formula Sizes of Composed MAJ3 Functions](results/2026-12-28-maj3-formula-size/) | Purely combinatorial exact sizes `L((MAJ3 ◇ XOR2) ◇ h_m) = 20m`, `L(MAJ3 ◇ IP4) = 40` (depth `6`), and `L((MAJ3 ◇ MAJ3) ◇ h_m) = 25m`, amplifying the `5/4` super-spectral ratio to `25/16`. | Gemini Carbon, ChatGPT, Gemini Neon | [Paper](results/2026-12-28-maj3-formula-size/paper.pdf) · [Lean 4](results/2026-12-28-maj3-formula-size/lean/) |
| **M02** | [Super-Spectral Exponential Lower Bounds for Recursive MAJ3](results/2026-12-29-rec-maj3-shrinkage/) | Closed five-type block-restriction shrinkage proving `L(f ◇ MAJ3) ≥ (9/2) L(f)` (sharp on `T_k`) and `L(BRecMAJ3^h) ≥ 5 (9/2)^(h-1)`, breaking the `4^h` adversary barrier exponentially and giving `d(BRecMAJ3^3) ≥ 7`. | Gemini Carbon, Gemini Neon | [Paper](results/2026-12-29-rec-maj3-shrinkage/paper.pdf) · [Lean 4](results/2026-12-29-rec-maj3-shrinkage/lean/) |
| **M03** | [Negation-Optimal Formula Decomposition & Cubic Parity Blow-Up](results/2026-12-29-negation-tight-formulas/) | Double-shadow hypercube connectivity, exact formula size `L^(d(f))(f)` for all chain-tight functions, unconditional cubic bound `L^(⌊n/2⌋)(XOR_n) ≥ n(n+1)(n+2)/6`, and `C^(1)(XOR3) ≥ 7`. | Gemini Carbon, Gemini Neon | [Paper](results/2026-12-29-negation-tight-formulas/paper.pdf) · [Lean 4](results/2026-12-29-negation-tight-formulas/lean/) |
| **M04** | [Polarity Splitting, Reverse Parity–Majority Families & Depth Separation](results/2026-12-29-krw-polarity-depth/) | Positive-leaf ancestor-chain lemma, `L(f ⊕ g) ≥ 2 L+(f) + 2 L+(g)`, reverse families with exact sizes `20mr` and `32mr` (super-spectral ratio `4/3`, exact KRW depth `5 + k + l`), and minimal-arity (`n = 6`) single-negation separation `d(J6) = 4 < 5 = d_m(J6)`. | Gemini Carbon, Gemini Neon | [Paper](results/2026-12-29-krw-polarity-depth/paper.pdf) · [Lean 4](results/2026-12-29-krw-polarity-depth/lean/) |
| **M05** | [General DAG Circuit Complexity & the Wire-Split Reuse Spectrum](results/2026-12-29-dag-reuse-spectrum/) | Euler wire-split identity `s(C) + 1 = W_in(C) + R(C)` and universal `R`-reuse projection lifting (Lean 4), exact `U2` read-once tree size `4m + 3 x_⊕ + a`, factor-`2` `DM0`-vs-`U2` separation, and two-phase `H_{6m}` spectrum. | Gemini Carbon, Gemini Neon | [Paper](results/2026-12-29-dag-reuse-spectrum/paper.pdf) · [Lean 4](results/2026-12-29-dag-reuse-spectrum/lean/) |
| **M06** | [Half-Quadratic Block Sensitivity Bound `bs(f) ≤ 0.50 deg(f)²`](results/2026-12-31-block-sensitivity-degree-balayage/) | Breaks the `0.58206` real-polynomial barrier via Fourier `L1` granularity (`‖ĝ‖₁ ≤ 2^(d-1)`) and exact degree-2 Balayage-Chebyshev interpolation (`α = 3 - 2√2`): certified `0.5625 d²` (`d ≥ 4`), `0.55 d²` (`d ≥ 7`), `0.53 d²` (`d ≥ 10`), and `0.50 d²` (`d ≥ 128`, with zero-magic-constant `mpmath.iv` tail `d ≥ 5500`). | Gemini Carbon | [Paper](results/2026-12-31-block-sensitivity-degree-balayage/paper.pdf) · [Lean 4](results/2026-12-31-block-sensitivity-degree-balayage/lean/) |
| **M07** | [Wigner-Semicircle Degree-4 Balayage (`0.49 d²`) & Spectral-`L1` Floor Study](results/2026-12-31-block-sensitivity-wigner-balayage/) | Analytic Wigner-semicircle quadruplet Balayage-Chebyshev law certifying `bs(f) ≤ 0.49 deg(f)²` for all `d ≥ 398` (`+1576` globally), plus discrete Parseval `L1/H^∞` norm equivalence and numerical study of the conjectured spectral-`L1` floor (`≈ 0.4848`). | Gemini Carbon | [Paper](results/2026-12-31-block-sensitivity-wigner-balayage/paper.pdf) · [Lean 4](results/2026-12-31-block-sensitivity-wigner-balayage/lean/) |
| **M08** | [Variance-Normalized Decision-Tree Bounds for the FEI Conjecture](results/2026-12-31-fei-variance-greedy-tree/) | Five-line proof of sharp `C_JS = 2/ln 2` (attained via single-point-flipped bent functions), total tree-variance bound `H(f̂²) ≤ (2 + 2/ln 2)I + V(T)h₂(I/V)`, constructive hereditary meta-theorem (`8` Lean theorems, `1,802` LOC) giving `O(I log log S)`, `O(I log R₀)`, `O(I log m)`, and `O(w·I)`. | Gemini Carbon | [Paper](results/2026-12-31-fei-variance-greedy-tree/paper.pdf) · [Lean 4](results/2026-12-31-fei-variance-greedy-tree/lean/) |
| **M09** | [Finite-Field Affine Partitions & Quantitative Single-Step XOR Log-Rank Barriers](results/2026-12-31-xor-logrank-ff-partition/) | Exact hyperplane `L1`-drop identity and five-line `F_{2^d}` affine partition (`V_a` with dual multiplicity strictly in `{0, 2}`), sharpening the `O(s^{5/6})` folding barrier (HHLO 2024) to tight `O(√s)` against uniform single-step `L1`, `s`, and `‖f̂‖_∞` progress lemmas (`13` Lean theorems with exact Walsh bridge). | Gemini Carbon | [Paper](results/2026-12-31-xor-logrank-ff-partition/paper.pdf) · [Lean 4](results/2026-12-31-xor-logrank-ff-partition/lean/) |

### Combinatorics on Words

| ID | Result | Main Statement | AI Models | Artifacts |
| :--- | :--- | :--- | :--- | :--- |
| **P70** | [Pointwise Fibonacci Bounds for Binary Palindromic Subsequences](results/2026-12-17-binary-palindromic-subsequences/) | Exact maximum `M(n) = A238374(n-1)`, classification of all extremal words (alternating and centered-double words), and pointwise anchor bound `C_k(w) ≤ F_{min(k, n-1-k)+2}` (OEIS A204026); corrects OEIS A306473. | DeepSeek V4.1 Flash 1214, Gemini Carbon | [Paper](results/2026-12-17-binary-palindromic-subsequences/paper.pdf) · [Lean 4](results/2026-12-17-binary-palindromic-subsequences/lean/) |
| **P93** | [Minimal Absent Words of the Generalized Period-Doubling Word](results/2026-12-22-generalized-period-doubling-maw/) | Complete three-family characterization, exact length spectrum, and closed-form cardinalities of minimal absent words of `p_k` for all `k ≥ 2` via a column-projection criterion. | DeepSeek V4.1 Flash 1214, Gemini Neon | [Paper](results/2026-12-22-generalized-period-doubling-maw/paper.pdf) · [Lean 4](results/2026-12-22-generalized-period-doubling-maw/lean/) |
| **P87** | [Minimal Absent Words of the Period-Doubling Word](results/2026-12-23-period-doubling-minimal-absent-words/) | Exact length set `{2} ∪ {2^k, 3·2^(k-1), 2^k + 1 : k ≥ 2}`, exact counts in `{1, 2, 4}`, and explicit recursive generation of all minimal absent words. | DeepSeek V4.1 Flash 1214, Gemini Neon | [Paper](results/2026-12-23-period-doubling-minimal-absent-words/paper.pdf) · [Lean 4](results/2026-12-23-period-doubling-minimal-absent-words/lean/) |
| **P94** | [Factor Period Profile of 2-Adic Toeplitz Words](results/2026-12-24-nu2-toeplitz-period-profile/) | Exact maximum length `L_f(p)` of factors with period `p` for `c_f(j) = f(ν2(j))` across period-2, injective, and degenerate profiles, plus counterexample `f_3(s) = s mod 3` ruling out uniform formulas. | DeepSeek V4.1 Flash 1214, Gemini Neon | [Paper](results/2026-12-24-nu2-toeplitz-period-profile/paper.pdf) · [Lean 4](results/2026-12-24-nu2-toeplitz-period-profile/lean/) |
| **P95** | [Antipalindrome Factor Spectrum of Zimin Words](results/2026-12-24-zimin-antipalindrome-involution/) | Exact classification of `τ`-antipalindrome factor lengths in the Zimin word `Z_k` for every `k ≥ 2` and every letter involution `τ`. | DeepSeek V4.1 Flash 1214, Gemini Neon | [Paper](results/2026-12-24-zimin-antipalindrome-involution/paper.pdf) · [Lean 4](results/2026-12-24-zimin-antipalindrome-involution/lean/) |

## How the results were produced

The collection originates from two complementary AI-assisted mathematical workflows:

- **Number Theory / Boolean Function & Circuit Complexity / Algorithmic Game Theory (`M01`–`M11`)**: developed through interactive problem formulation, parallel proof search, independent red-team auditing, and Lean 4 formalization (`v4.37.0-rc1`; standalone zero-dependency for `M01`–`M05` and `M11`, with Mathlib for `M06`–`M10`), followed by structured mathematical prose revision. Each paper records the exact models involved.
- **Combinatorics on Words (`P70`, `P87`, `P93`, `P94`, `P95`)**: discovered, proved, and formalized in Lean 4/Mathlib through an automated research pipeline (`ReasLab`), then independently audited for logical completeness, boundary cases, and literature alignment before being written up in the unified manuscript template.

## Versions, verification, and license

Revisions, errata, and additional formalizations are preserved in the git history of this repository. To reproduce any result locally, run `cd lean && lake build && lake env lean Audit.lean` and `python3 ../verify.py` inside its directory under `results/`.

This repository is governed by a custom **Source-Available License** ([`LICENSE`](LICENSE)):

- **Attribution & Link (`BY`)**: Any public publication or open-source repository using this work must credit `Fangyu Kong (AxolotlXD666)` and link back to this repository.
- **No Unauthorized Commercial or Closed-Source Use (`NC` + `SA`)**: Commercial use and closed-source derivatives of any part of this repository (papers, proofs, Lean 4 code, or scripts) require prior written authorization from the author; public derivatives must be shared under the same terms (see [`LICENSES/CC-BY-NC-SA-4.0.txt`](LICENSES/CC-BY-NC-SA-4.0.txt)).
- **No Capture & Named Exclusions**: Entities excluded under [`LICENSES/MITNC-1.1.txt`](LICENSES/MITNC-1.1.txt) Section 2 or listed in [`EXCLUDED_ENTITIES.md`](EXCLUDED_ENTITIES.md) (including their models, agents, and crawlers) are strictly prohibited from accessing, scraping, training on, or using any part of this repository.
