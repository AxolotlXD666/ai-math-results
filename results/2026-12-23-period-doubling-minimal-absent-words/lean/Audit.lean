module

public import Problems.P87
public import Solution

public section

/-!
# Axiom Audit for `Problems.P87`

Verifies that all main theorems in `Problems.P87` and `Solution` depend only on
the three standard Lean 4 / Mathlib axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorryAx` and zero `Lean.ofReduceBool`.
-/

#print axioms P87.maw_length_set
#print axioms P87.maw_card_two
#print axioms P87.maw_card_Lk
#print axioms P87.maw_recursion
#print axioms P87.maw_length_set_thm
#print axioms P87.maw_card_two_thm
#print axioms P87.maw_card_Lk_thm
#print axioms P87.maw_recursion_thm
