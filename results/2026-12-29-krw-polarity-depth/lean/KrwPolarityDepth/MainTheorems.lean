module

public import KrwPolarityDepth.DepthBarriers

@[expose] public section

namespace KrwPolarityDepth

/-!
# Main Theorems Summary

All headline theorems of the `krw-polarity-depth` suite re-exported in one module:

1. **One-Sided Positive-Leaf Ancestor Chain Lemma**: `positive_leaf_ancestor_chain`.
2. **Exact Positive-Leaf Complexities**: `L_plus_maj3`, `L_plus_t34`, `L_plus_t24`, `L_plus_comp_monoReadOnce`.
3. **General Polarity-Split XOR Composition**: `formulaSize_xor_ge_two_L_plus`, `formulaSize_xor_eq`,
   `formulaSize_comp_xor2_eq`.
4. **Reverse Parity–Majority & Parity–Threshold Families, Commutativity, & Exact KRW Depths**:
   `litXorMaj3_formula_size`, `litXorMaj3_formula_depth`, `readOnce_xor_maj3_formula_size`,
   `xor2_comp_maj3_formula_size`, `xor2_comp_maj3_formula_depth`,
   `ip4_comp_maj3_formula_size`, `ip4_comp_maj3_formula_depth`,
   `revFamily_maj3_formula_size`, `revFamily_thr3_4_formula_size`,
   `revFamily_maj3_formula_depth`, `revFamily_thr3_4_formula_depth`.
5. **Depth-3 Cherry-Parity Barrier & Minimal-Arity (`n = 6`) Negation–Depth Separation**:
   `maj3OrAndOr_formula_size`, `maj3OrAndOr_formula_depth`,
   `j5_formula_size`, `j6_formula_size`, `j6_monoFormulaSize`,
   `j6_formula_depth`, `j6d_formula_depth`, `j6_monoFormulaDepth`, `j6_depth_lt_monoDepth`.
-/

/-- Combined headline theorem for the minimal-arity (`n = 6`) negation–depth separation on `J_6`:
    `L(J_6) = L_m(J_6) = 11`, `d(J_6) = 4`, `d_m(J_6) = 5`, and `d(J_6) < d_m(J_6)`. -/
theorem j6_complete_profile :
    formulaSize j6 = 11 ∧
    monoFormulaSize j6 = 11 ∧
    formulaDepth j6 = 4 ∧
    monoFormulaDepth j6 = 5 ∧
    formulaDepth j6 < monoFormulaDepth j6 :=
  ⟨j6_formula_size, j6_monoFormulaSize, j6_formula_depth, j6_monoFormulaDepth, j6_depth_lt_monoDepth⟩

end KrwPolarityDepth
