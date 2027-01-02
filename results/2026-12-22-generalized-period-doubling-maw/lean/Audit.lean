module

public import Problems.P93
public import Solution

public section

/-!
# Axiom Audit for `Problems.P93`

Verifies that all main theorems in `Problems.P93` and `Solution` depend only on
the three standard Lean 4 / Mathlib axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorryAx` and zero `Lean.ofReduceBool`.
-/

#print axioms P93.maw_three_families
#print axioms P93.closed_form_general
#print axioms P93.mawset_lift_iff
#print axioms P93.mawset_ncard_lift
#print axioms P93.maw_three_families_thm
#print axioms P93.closed_form_general_thm
#print axioms P93.mawset_lift_iff_thm
#print axioms P93.mawset_ncard_lift_thm
