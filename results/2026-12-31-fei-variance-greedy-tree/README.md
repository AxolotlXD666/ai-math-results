# Variance-Normalized Decision-Tree Bounds for the Fourier Entropy–Influence Conjecture

During the research and preparation of this work, the author used AI assistance (Gemini Carbon). The human author has read and understood the proof ideas, audited the main arguments, and verified that the Lean 4 formalization matches the mathematical statements below.

## Main Results

Let $f : \{-1, +1\}^n \to \{-1, +1\}$ be a Boolean function with Fourier entropy $H(\widehat{f}^2) := \sum_S \widehat{f}(S)^2 \log_2(1/\widehat{f}(S)^2)$ and total influence $I(f) := \sum_S |S|\widehat{f}(S)^2$.

1. **Sharp JS–Influence Constant ($C_{\mathrm{JS}} = 2/\ln 2$):** A five-line pure-calculus proof shows $\mathrm{JS}(\widehat{f_0}^2 \,\|\, \widehat{f_1}^2) \le \frac{2}{\ln 2}\mathrm{Inf}_i(f)$ (sharp on Boolean functions via single-point-flipped bent functions), yielding the single-case variance-normalized bound
   $$
   H(\widehat{f}^2) - \frac{H(\widehat{f_0}^2) + H(\widehat{f_1}^2)}{2}
   \le \left(2 + \frac{2}{\ln 2}\right)\mathrm{Inf}_i(f) + \mathrm{Var}(f)\, h_2\!\left(\frac{\mathrm{Inf}_i(f)}{\mathrm{Var}(f)}\right).
   $$
2. **Total Tree-Variance FEI Bound (Theorem 1.1):** For every decision tree $T$ computing $f$ with total expected node variance $V(T) := \sum_{v \in T} \Pr[v]\,\mathrm{Var}(f_v) \le D_{\mathrm{avg}}(T)$,
   $$
   H(\widehat{f}^2) \le \left(2 + \frac{2}{\ln 2}\right) I(f) + V(T)\, h_2\!\left(\frac{I(f)}{V(T)}\right),
   $$
   asymptotically improving Wan--Wright--Wu (ITCS 2014) and Chakraborty et al. (TCS 2016) / Arunachalam et al. (ACM TOCT 2021) in the regime $I(f) \ll D_{\mathrm{avg}}(T)$.
3. **Hereditary Max-Influence Meta-Theorem (Theorem 1.2) & Applications:** Whenever every non-constant restriction $g$ of $f$ satisfies $\max_j \mathrm{Inf}_j(g) \ge \mathrm{Var}(g)/M$, there exists a valid threshold-greedy tree yielding $H(\widehat{f}^2) \le (\log_2 M + 2 + 3/\ln 2)\, I(f)$. With $\kappa_0 := 3 + 3/\ln 2 \approx 7.328$:
   - **Double-Log Decision Tree Size:** $H(\widehat{f}^2) \le (\log_2\log_2 S + \kappa_0)\, I(f)$ for decision trees with $S \ge 2$ leaves;
   - **Logarithmic Query Complexity:** $H(\widehat{f}^2) \le (\log_2 R_0(f) + \kappa_0)\, I(f)$ (and hence $O(I\log(2\mu))$ for $\mu \in \{D, R, Q, C, \deg, \mathrm{bs}, s\}$);
   - **Sharp Certificate Max-Influence & DNF/CNF Bounds:** A six-line Abel-summation proof shows $\max_j \mathrm{Inf}_j(g) \ge \frac{2}{2^w - 1}(1 - p)$ (exact on $\mathrm{AND}_w$), yielding $H(\widehat{f}^2) \le (\log_2 m + \kappa_0)\,I(f)$ for $m$-term DNFs/CNFs and $H(\widehat{f}^2) \le (\min(C_0, C_1) + \kappa_0)\,I(f) \le (w + \kappa_0)\,I(f)$ for width-$w$ DNFs/CNFs.

## Papers and Proofs

- Full English paper: [paper.pdf](paper.pdf) (LaTeX source [paper.tex](paper.tex), bibliography [references.bib](references.bib)).
- Complete Chinese proof manuscript: [PROOF.md](PROOF.md).

## Lean 4 Formalization and Verification

The entire end-to-end decision-tree FEI chain—8 audited theorems (`js_influence_phi_nonneg`, `binary_entropy_nat_le`, `hereditary_max_inf_fei_step`, `certificate_abel_weight_bound`, `variance_normalized_single_step`, `total_tree_variance_fei_bound`, `hereditary_max_inf_fei_bound`, `hereditary_max_inf_fei_theorem`, 1,802 LOC)—is formally verified in Lean 4 (`v4.37.0-rc1` + Mathlib) under `lean/FeiVarianceTree.lean` and audited by `lean/Audit.lean` (0 `sorry`, `[propext, Classical.choice, Quot.sound]` only).

```bash
cd lean && lake build && lake env lean Audit.lean
python3 ../verify.py
```
