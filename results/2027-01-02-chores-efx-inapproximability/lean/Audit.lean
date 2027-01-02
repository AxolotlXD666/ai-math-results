import ChoresEfxInapprox

/-!
# Axiom Audit for `ChoresEfxInapprox`

Verifies that all main theorems depend only on the three standard Lean 4 / Mathlib axioms
(`propext`, `Classical.choice`, `Quot.sound`) — with zero `sorryAx` and zero `Lean.ofReduceBool`.
-/

#print axioms ChoresEfxInapprox.strictly_monotone_perturbation
#print axioms ChoresEfxInapprox.strictly_monotone_alphaEFX_transfer
#print axioms ChoresEfxInapprox.weightedCoverage_submodular
#print axioms ChoresEfxInapprox.no_alphaEFX_subadditive_sqrt2
#print axioms ChoresEfxInapprox.no_alphaEFX_submodular_sqrt37
#print axioms ChoresEfxInapprox.no_alphaEFX_submodular_4atom_sqrt3
