module

public import RecMaj3Shrinkage
public import Solution

public section

/-!
# Axiom & Signature Audit for `RecMaj3Shrinkage`

Verifies that every core theorem compiles with 0 `sorry` and depends only on
standard Lean 4 kernel axioms (`propext`, `Quot.sound`, `Classical.choice`).
-/

open RecMaj3Shrinkage

-- Subbotovskaya Local Minimality (non-monotone and monotone)
#print axioms localMin_of_min_formula
#print axioms localMin_of_min_mono_formula

-- Lemma 1 (Universal 1/4-Shrinkage on Closed 5-Type Family) & Lemma 2 (Sharp 2/9-Shrinkage on FULL^n)
#print axioms sumRestrSize_le_quarter
#print axioms sumRestrSize_full_le

-- Theorem 1 (Universal 9/2 MAJ_3-Composition Lower Bound: Non-Monotone & Monotone)
#print axioms formulaSize_comp_maj3_ge
#print axioms monoFormulaSize_comp_maj3_ge

-- Theorem 2 (Exact Sharpness Witness Family T_k)
#print axioms Tk_size
#print axioms Tk_isMonotone
#print axioms Tk_localMin
#print axioms sharpness_Tk_exact

-- Theorem 3 (BRecMAJ_3^h Super-Spectral Exponential Lower Bounds & KW Depth)
#print axioms maj3_formulaSize
#print axioms maj3_monoFormulaSize
#print axioms brecMaj3_formulaSize_le
#print axioms brecMaj3_monoFormulaSize_le
#print axioms brecMaj3_formulaSize_ge
#print axioms brecMaj3_monoFormulaSize_ge
#print axioms brecMaj3_formulaSize_ge_closed
#print axioms brecMaj3_2_ge_23
#print axioms brecMaj3_3_ge_104
#print axioms brecMaj3_3_depth_ge_7
#print axioms brecMaj3_super_spectral
#print axioms brecMaj3_depth_super_linear
#print axioms brecMaj3_formulaSize_ge_from2
#print axioms brecMaj3_formulaSize_ge_from2_closed
#print axioms brecMaj3_3_ge_113
#print axioms brecMaj3_4_ge_509
#print axioms brecMaj3_5_ge_2291

-- Solution headline wrappers
#print axioms formulaSize_comp_maj3_ge_thm
#print axioms monoFormulaSize_comp_maj3_ge_thm
#print axioms sharpness_Tk_exact_thm
#print axioms brecMaj3_formulaSize_ge_thm
#print axioms brecMaj3_monoFormulaSize_ge_thm
#print axioms brecMaj3_3_depth_ge_7_thm
#print axioms brecMaj3_super_spectral_thm
#print axioms brecMaj3_depth_super_linear_thm
#print axioms brecMaj3_formulaSize_ge_from2_thm
