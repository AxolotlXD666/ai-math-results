# Exact Monotone Decomposition, Double-Shadow Connectivity, and Cubic Parity Blow-Up at the Negation Threshold

This result was produced with Gemini Carbon and Gemini Neon. The human owner has reviewed the proof structure and verified that the standalone Lean 4 formalization matches the mathematical statements below.

## Setting

For a Boolean function $f : \{0,1\}^n \to \{0,1\}$, let $d(f)$ be the maximum number of $1 \to 0$ transitions along a monotone chain in the hypercube $Q_n$ (the formula inversion complexity $I_F(f) = d(f)$ of Morizumi, 2009). Let $L^{(t)}(f)$ denote the minimum leaf size of a formula over $\{\wedge, \vee, \neg\}$ computing $f$ using at most $t$ negation gates, and let $C^{(t)}(f)$ denote the minimum number of binary $\{\wedge, \vee\}$ gates in a DAG circuit computing $f$ using at most $t$ negation gates.

## Main Results

- **Double-Shadow Hypercube Connectivity (Theorem 1):** If upsets $A, B \subseteq Q_n$ ($B \neq \varnothing$, $0^n \notin B$) satisfy $\partial_2^- B \subseteq A$, then the induced subgraph $Q_n[A \setminus B]$ is connected of diameter at most $2n$.
- **Exact Negation-Optimal Formula Size for Chain-Tight Functions (Theorem 2):** Every chain-tight function $f$ (constant $k = d(f)$ drops across all maximal chains) admits a unique strict-shadow-separated monotone chain $\rho_0(f) \ge \delta_1(f) \ge \dots \ge \delta_k(f) \ge \rho_k(f)$ with
  $$
  L^{(d(f))}(f) = \sum_{j=0}^{k} L_m^*(\rho_j(f)) + \sum_{i=1}^{k} L_m^*(\delta_i(f)),
  $$
  independent of negation nesting depth.
- **Symmetric Functions and Unconditional Cubic Parity Blow-Up (Theorem 3):** For every symmetric function $f$, $L^{(d(f))}(f)$ equals the sum of monotone formula sizes of its transition thresholds. Combined with a self-contained pure-`Nat` Khrapchenko bound $L_m(T_r^n) \ge r(n-r+1)$, this gives
  $$
  L^{(\lfloor n/2 \rfloor)}(\mathrm{XOR}_n) \ge \frac{1}{6}\, n(n+1)(n+2),
  $$
  an $\Omega(n)$ blow-up over unrestricted parity formulas $L(\mathrm{XOR}_n) \le \frac{9}{8}n^2$ and over $O(n)$ negation-optimal DAG circuits.
- **Exact $1$-Negation DAG Circuits (Theorem 4):** Exact identities for all chain-tight functions with $d(f) = 1$, yielding $C^{(1)}(\mathrm{XOR}_3) \ge 7 > 6 = C_{U_2}(\mathrm{XOR}_3)$.

## Papers and Proofs

- Full English paper: [paper.pdf](paper.pdf) (LaTeX source [paper.tex](paper.tex), bibliography [references.bib](references.bib)).
- Complete Chinese proof manuscript: [PROOF.md](PROOF.md).

## Lean 4 Formalization and Verification

All four main theorems are formalized in standalone Lean 4 (`leanprover/lean4:v4.37.0-rc1`, zero external dependencies) under `lean/`:

- `lean/NegationTightFormulas/Hypercube.lean`, `DoubleShadow.lean`, `Formulas.lean`, `ChainTight.lean`, `Khrapchenko.lean`, `SymmetricParity.lean`, `OneNegCircuit.lean`, and `lean/NegationTightFormulas.lean`.
- `lean/Audit.lean`: prints kernel axioms for all 35 exported theorems, confirming 0 `sorry` and exclusive dependence on `[propext, Classical.choice, Quot.sound]`.

To verify locally:

```bash
cd lean && lake build && lake env lean Audit.lean
python3 ../verify.py
```
