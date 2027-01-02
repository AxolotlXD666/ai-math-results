module

public import PalindromicSubsequences
public import Solution

public section

/-!
# Axiom Audit for `PalindromicSubsequences`

Verifies that all main theorems in `PalindromicSubsequences` and `Solution`
depend only on the three standard Lean 4 / Mathlib axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorryAx` and zero `Lean.ofReduceBool`.
-/

#print axioms PalindromicSubsequences.main_bound
#print axioms PalindromicSubsequences.M_eq
#print axioms PalindromicSubsequences.attain_iff
#print axioms PalindromicSubsequences.C_sum_eq_SP
#print axioms PalindromicSubsequences.C_le_triangle
#print axioms PalindromicSubsequences.C_eq_triangle_iff
#print axioms PalindromicSubsequences.main_bound_thm
#print axioms PalindromicSubsequences.M_eq_thm
#print axioms PalindromicSubsequences.attain_iff_thm
#print axioms PalindromicSubsequences.C_sum_eq_SP_thm
#print axioms PalindromicSubsequences.C_le_triangle_thm
#print axioms PalindromicSubsequences.C_eq_triangle_iff_thm
