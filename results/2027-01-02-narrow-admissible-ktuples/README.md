# Four New Narrow Admissible $k$-Tuple Upper Bounds ($k = 1473, 3096, 3097, 3098$)

## Summary

From two base constructions, we obtain and formally verify four explicit upper bounds on $H(k)$, the minimum diameter of an admissible $k$-tuple of integers, strictly improving four records attributed to Thomas J. Engelsma (MIT database entry date `2013-06-27`) in the MIT Polymath8 Narrow Admissible Tuples database (`math.mit.edu/~primegaps/`, last updated `2019-02-05`; snapshot excerpt in `data/mit_baseline_excerpt.txt`):

| $k$ | MIT Baseline (Engelsma, 2013-06-27) | New Bound | Improvement | Primes $\le k$ | Construction | Certificate |
| ---: | ---: | ---: | ---: | ---: | --- | --- |
| 1473 | 12066 | **12060** | $-6$ | 233 | Base 1 ($a_0 = 346, b = 346$) | `data/admissible_1473_12060.txt` |
| 3096 | 27566 | **27562** | $-4$ | 442 | Derived from Base 2 (`H3098[1:-1] - 8`) | `data/admissible_3096_27562.txt` |
| 3097 | 27574 | **27570** | $-4$ | 442 | Derived from Base 2 (`H3098[:-1]`) | `data/admissible_3097_27570.txt` |
| 3098 | 27580 | **27578** | $-2$ | 442 | Base 2 (reconstructible on `[1423, 15213)`, $y = 221$) | `data/admissible_3098_27578.txt` |

All four upper-bound theorems are **end-to-end formally verified in pure Lean 4** (`leanprover/lean4:v4.37.0-rc1`, zero Mathlib dependencies, zero `sorry`, zero `native_decide`, standard Lean 4 axioms only). Historical attribution and database priority are documented externally and are not part of the Lean statements.

## Key Method

- **Selective-Schinzel Active-Band Simulated Annealing** (`scripts/selective_schinzel_sa.cpp`): Building on hybrid Schinzel/Sutherland sieves, we lower the hard sieve prefix threshold to $y \approx k/14$ and run joint simulated annealing over the active prime band while retaining $r_p = 0$ as an explicit candidate bucket alongside low-occupancy buckets (size $\le \min + 6$). This discovers non-contiguous residue assignments (e.g., for $k=1473$ in half-coordinates $346 + H/2$, moving $p \in \{149, 157, 163\}$ to residues $30, 112, 34$ while keeping $p \in \{151, 167\}$ at $0 \pmod p$).
- **BitTree Arithmetic-Progression-Skip Formalization**: In Lean 4, we encode each half-coordinate tuple as a balanced 64-bit `BitTree` (`tree1473`: depth 7, 128 leaves, capacity 8192; `tree3098`: depth 8, 256 leaves, capacity 16384) and verify admissibility for every prime $p \in \mathbb{N}$ via: (i) a pure-Lean pigeonhole proof for $p > k$, (ii) evenness for $p = 2$, and (iii) an arithmetic-progression-skip scan `checkSkip` visiting $r, r+p, \dots \le L$ ($\lfloor(L-r)/p\rfloor + 1$ lookups per odd prime, totaling $10{,}623$ lookups for $k=1473$ and $25{,}609$ for $k=3098$), closed purely by `rfl` inside the Lean 4 kernel.

## Verification

```bash
python3 verify.py
cd lean && lake build && lake env lean Audit.lean
```
