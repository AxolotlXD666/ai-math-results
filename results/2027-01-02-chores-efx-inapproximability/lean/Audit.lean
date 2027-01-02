module

public import Solution

public section

/-!
# Axiom Audit for `ChoresEfxInapprox`

Verifies that all five headline theorems in `Solution.lean` depend only on the
three standard Lean 4 / Mathlib axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorryAx` and zero `Lean.ofReduceBool`.
-/

#print axioms ChoresEfxInapprox.exists_no_alphaEFX_subadditive_sqrt2
#print axioms ChoresEfxInapprox.exists_no_alphaEFX_submodular_sqrt37
#print axioms ChoresEfxInapprox.exists_no_alphaEFX_submodular_4atom_sqrt3
#print axioms ChoresEfxInapprox.strictly_monotone_perturbation_thm
#print axioms ChoresEfxInapprox.strictly_monotone_alphaEFX_transfer_thm
