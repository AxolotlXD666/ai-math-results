module

public import Problems.P95
public import Solution

public section

/-!
# Axiom Audit for `Problems.P95`

Verifies that all main theorems in `Problems.P95` and `Solution` depend only on
the three standard Lean 4 / Mathlib axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorryAx` and zero `Lean.ofReduceBool`.
-/

#print axioms P95.main_classification
#print axioms P95.main_set
#print axioms P95.corollary_ab
#print axioms P95.corollary_ab_exists
#print axioms P95.main_classification_thm
#print axioms P95.main_set_thm
#print axioms P95.corollary_ab_thm
#print axioms P95.corollary_ab_exists_thm
