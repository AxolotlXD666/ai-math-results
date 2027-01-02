module

public import NegationTightFormulas
public import Solution

public section

/-!
# Axiom & Signature Audit for `NegationTightFormulas`

Verifies that every top-level theorem across Theorems 1–4 compiles with `0 sorry`,
`0 warnings`, zero external dependencies (no Mathlib), and depends ONLY on standard
Lean 4 kernel axioms (`propext`, `Quot.sound`, `Classical.choice`).
-/

open NegationTightFormulas

-- Theorem 1: Double-Shadow Hypercube Connectivity (Q_n)
#print axioms geodesic_shadow_to_maximal
#print axioms double_shadow_diameter_le_two_n
#print axioms double_shadow_connected

-- Formula Foundations & Morizumi Drop Lower Bound
#print axioms exists_constFree_of_nonconst
#print axioms drops_le_negCount
#print axioms chainTight_negCount_ge

-- Theorem 2: Strict-Shadow Monotone Chain Bijection & Exact Negation-Optimal Formula Size
#print axioms strict_shadow_delta_rho
#print axioms strict_shadow_rho_delta
#print axioms chainTight_eval_eq_canonAlt
#print axioms strictShadowChain_chainTight
#print axioms chainTight_upper_bound
#print axioms canonCost_not
#print axioms level_const_of_potential_add
#print axioms canonCost_or_le
#print axioms canonCost_and_le
#print axioms chainTight_formula_leafSize_ge
#print axioms chainTight_negBudget_formulaSize_eq

-- Pure-Nat Khrapchenko Theorem on Monotone Threshold Formulas
#print axioms khrapchenko_mono_formula
#print axioms khrapchenko_threshold_mono

-- Theorem 3: All Symmetric Functions, Unconditional Cubic Parity/XNOR Bounds, Exact-Weight, & Block Composition
#print axioms symmetric_chainTight
#print axioms symmetric_negBudget_formulaSize_eq
#print axioms parity_negBudget_formulaSize_eq
#print axioms xnor_negBudget_formulaSize_eq
#print axioms parity_negBudget_cubic_lower
#print axioms xnor_negBudget_cubic_lower
#print axioms exactWeight_negBudget_formulaSize_eq
#print axioms blockComp_chainTight
#print axioms blockComp_negBudget_formulaSize_eq

-- Theorem 4: Exact 1-Negation DAG Circuit Complexity & C^(1)(XOR_3) ≥ 7
#print axioms one_not_unique_negated_input
#print axioms one_not_circuit_exact_pure_neg
#print axioms one_not_circuit_exact_zero_zero
#print axioms one_not_circuit_exact_one_one
#print axioms one_not_circuit_ge_two_of_zero_one
#print axioms maj3_monoCircuitSize_ge_four
#print axioms pair_t1_maj3_ge_five
#print axioms pair_t3_maj3_ge_five
#print axioms xor3_one_not_circuit_ge_seven

-- Solution headline wrappers
#print axioms double_shadow_connected_thm
#print axioms double_shadow_diameter_le_two_n_thm
#print axioms chainTight_negBudget_formulaSize_eq_thm
#print axioms symmetric_negBudget_formulaSize_eq_thm
#print axioms khrapchenko_threshold_mono_thm
#print axioms parity_negBudget_cubic_lower_thm
#print axioms one_not_circuit_exact_zero_zero_thm
#print axioms xor3_one_not_circuit_ge_seven_thm
