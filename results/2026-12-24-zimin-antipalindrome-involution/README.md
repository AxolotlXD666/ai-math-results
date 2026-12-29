# Antipalindromic Factors of Zimin Words under Arbitrary Alphabet Involutions

This result was developed with DeepSeek V4.1 Flash 1214 and Gemini Neon, with a machine-checked Lean 4 formalization. The human owner has reviewed the proof structure and verified that the Lean 4 formalization matches the mathematical statements below.

## Setting

For each integer $k \ge 1$, let $A_k = \{c_1, \dots, c_k\}$ be an alphabet of size $k$, with $a = c_1$ and (for $k \ge 2$) $b = c_2$. The $k$-th Zimin word $Z_k \in A_k^+$ is defined recursively by
$$
Z_1 = c_1, \qquad Z_k = Z_{k-1} c_k Z_{k-1} \quad (k \ge 2),
$$
so $|Z_k| = 2^k - 1$. Given an involution $\tau : A_k \to A_k$ ($\tau^2 = \mathrm{id}$), a non-empty word $u = u_1 \cdots u_\ell \in A_k^+$ is a *strict $\tau$-antipalindrome* if every letter of $u$ is moved by $\tau$ ($\tau(u_t) \neq u_t$ for all $t$) and $u_t = \tau(u_{\ell+1-t})$ for all $1 \le t \le \ell$. Let $\operatorname{AP}_\tau(Z_k)$ denote the set of all contiguous factors of $Z_k$ that are strict $\tau$-antipalindromes.

## Main Results

**Theorem 1.2 (Classification for arbitrary involutions).** For every integer $k \ge 2$ and every involution $\tau : A_k \to A_k$,
$$
\operatorname{AP}_\tau(Z_k) =
\begin{cases}
\{a\,\tau(a),\ \tau(a)\,a\}, & \text{if } \tau(a) \neq a, \\
\varnothing, & \text{if } \tau(a) = a.
\end{cases}
$$

**Corollary 1.3 (Transposition of $a$ and $b$).** For every $k \ge 2$, if $\tau$ exchanges $a = c_1$ with $b = c_2$ and fixes $c_3, \dots, c_k$, then
$$
\operatorname{AP}_\tau(Z_k) = \{ab, ba\}, \qquad |\operatorname{AP}_\tau(Z_k)| = 2.
$$

The proof uses the $2$-adic ruler description $(Z_k)_j = c_{1 + \nu_2(j)}$ ($1 \le j \le 2^k - 1$) to derive two arithmetic obstructions: $a$ occurs precisely at odd positions (so $a$ and non-$a$ letters alternate), and any two even positions at distance $2$ have distinct $2$-adic valuations (so no non-$a$ letter recurs at distance $2$). Together these exclude all strict $\tau$-antipalindromic factors of length $\ge 4$, leaving only length-$2$ factors.

## Papers and Proofs

- Full publication-ready English paper: [paper.pdf](paper.pdf) (LaTeX source [paper.tex](paper.tex), bibliography [references.bib](references.bib)).
- Complete Chinese mathematical manuscript aligned section-by-section with `paper.tex`: [PROOF.md](PROOF.md).

## Lean 4 Formalization and Verification

The main classification theorem and all supporting lemmas are formalized in **Lean 4 / Mathlib** (`leanprover/lean4:v4.37.0-rc1`) under `lean/`:

- `lean/Problems/P94.lean`: $2$-adic valuation `nu2` and its basic arithmetic properties.
- `lean/Problems/P95.lean`: Zimin word `zimin`, ruler identity (`zimin_getElem?`), parity alternation (`entry_adj_alt`), distance-$2$ separation (`entry_dist2_ne`), length bound (`APAt_len_le_two`, `APAt_classify`), Theorem 1.2 (`main_classification`, `main_set`), and the $k = 2$ transposition instantiation (`corollary_ab`, `corollary_ab_exists`).
- `lean/Audit.lean`: prints kernel axioms for `P95.main_classification`, `P95.main_set`, `P95.corollary_ab`, and `P95.corollary_ab_exists`, confirming 0 `sorry`, 0 `native_decide`, and exclusive dependence on `[propext, Classical.choice, Quot.sound]`.

To verify locally:

```bash
cd lean && lake build && lake env lean Audit.lean
python3 ../verify.py
```

[verify.py](verify.py) is a standalone zero-dependency Python 3 script that checks the ruler identity, parity alternation, distance-$2$ separation, witness positions $j = 2^{r-1}$, and Corollary 1.3 for $k = 1 \text{ to } 10$, and exhaustively verifies Theorem 1.2 over all $350$ alphabet involutions on $A_k$ for $2 \le k \le 7$ with zero violations.
