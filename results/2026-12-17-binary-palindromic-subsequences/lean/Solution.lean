module

public import PalindromicSubsequences

public section

/-!
# Maximum Number of Distinct Palindromic Subsequences of a Binary Word (Solution)

Supplies complete, zero-`sorry`, zero-`native_decide` proofs for all six
headline theorems declared in `Challenge.lean`, importing the full development
from `PalindromicSubsequences`.
-/

namespace PalindromicSubsequences

theorem main_bound_thm (w : List Bool) : SP w ≤ A (w.length - 1) :=
  main_bound w

theorem M_eq_thm (n : Nat) (h : 1 ≤ n) : M n = A (n - 1) :=
  M_eq n h

theorem attain_iff_thm (w : List Bool) (hne : w ≠ []) :
    SP w = A (w.length - 1) ↔ Alt w ∨ CDp w :=
  attain_iff w hne

theorem C_sum_eq_SP_thm (w : List Bool) :
    (∑ k ∈ Finset.range w.length, C w k) = SP w :=
  C_sum_eq_SP w

theorem C_le_triangle_thm (w : List Bool) (k : Nat) (hk : k < w.length) :
    C w k ≤ T (w.length - 1) k :=
  C_le_triangle w k hk

theorem C_eq_triangle_iff_thm {w : List Bool} (hw : w ≠ []) :
    (∀ k < w.length, C w k = T (w.length - 1) k) ↔ Alt w ∨ CDp w :=
  C_eq_triangle_iff hw

end PalindromicSubsequences
