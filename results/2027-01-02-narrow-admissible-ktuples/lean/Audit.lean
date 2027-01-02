module

public import NarrowAdmissible
public import Solution

public section

/-!
# Axiom Audit for `NarrowAdmissible`

Verifies that all general theorems and all four upper-bound theorems depend only on
standard Lean 4 axioms (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`).
-/

#print axioms NarrowAdmissible.admissible_of_gt_length
#print axioms NarrowAdmissible.IsAdmissible.of_subset
#print axioms NarrowAdmissible.IsAdmissible.shift_sub
#print axioms NarrowAdmissible.admissible_of_bitTree_cert
#print axioms NarrowAdmissible.narrow_admissible_1473
#print axioms NarrowAdmissible.narrow_admissible_3098
#print axioms NarrowAdmissible.narrow_admissible_3097
#print axioms NarrowAdmissible.narrow_admissible_3096

#print axioms NarrowAdmissible.narrow_admissible_1473_thm
#print axioms NarrowAdmissible.narrow_admissible_3098_thm
#print axioms NarrowAdmissible.narrow_admissible_3097_thm
#print axioms NarrowAdmissible.narrow_admissible_3096_thm
