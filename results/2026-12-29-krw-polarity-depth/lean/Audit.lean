module

public import KrwPolarityDepth
public import Solution

public section

open KrwPolarityDepth

-- 1. One-Sided Positive-Leaf Ancestor Chain Lemma
#print axioms positive_leaf_ancestor_chain

-- 2. Exact Positive-Leaf Complexities
#print axioms L_plus_maj3
#print axioms L_plus_t34
#print axioms L_plus_t24
#print axioms L_plus_comp_monoReadOnce

-- 3. General Polarity-Split XOR Composition Theorems
#print axioms formulaSize_xor_ge_two_L_plus
#print axioms formulaSize_xor_eq
#print axioms formulaSize_comp_xor2_eq

-- 4. Reverse Parity–Majority & Parity–Threshold Families and Exact KRW Depths
#print axioms maj3_formula_size
#print axioms maj3_formula_depth
#print axioms thr3_4_formula_size
#print axioms thr3_4_formula_depth
#print axioms litXorMaj3_formula_size
#print axioms litXorMaj3_formula_depth
#print axioms readOnce_xor_maj3_formula_size
#print axioms xor2_comp_maj3_formula_size
#print axioms xor2_comp_maj3_formula_depth
#print axioms ip4_comp_maj3_formula_size
#print axioms ip4_comp_maj3_formula_depth
#print axioms revFamily_maj3_formula_size
#print axioms revFamily_thr3_4_formula_size
#print axioms revFamily_maj3_formula_depth
#print axioms revFamily_thr3_4_formula_depth

-- 5. Depth-3 Cherry-Parity Barrier & Minimal-Arity (n = 6) Negation-Depth Separation
#print axioms maj3OrAndOr_formula_size
#print axioms maj3OrAndOr_formula_depth
#print axioms j5_formula_size
#print axioms j6_formula_size
#print axioms j6_monoFormulaSize
#print axioms j6_formula_depth
#print axioms j6d_formula_depth
#print axioms j6_monoFormulaDepth
#print axioms j6_depth_lt_monoDepth
#print axioms j6_complete_profile

-- Solution headline wrappers
#print axioms positive_leaf_ancestor_chain_thm
#print axioms L_plus_maj3_thm
#print axioms L_plus_t34_thm
#print axioms formulaSize_xor_ge_two_L_plus_thm
#print axioms revFamily_maj3_formula_size_thm
#print axioms revFamily_thr3_4_formula_size_thm
#print axioms revFamily_thr3_4_formula_depth_thm
#print axioms j6_complete_profile_thm
