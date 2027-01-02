module

public import Maj3FormulaSize

public section

/-!
# Exact De Morgan Formula Sizes of Composed Three-Variable Majority Functions (Solution)

Supplies complete, zero-`sorry`, zero-`native_decide` proofs for all eleven
headline theorems declared in `Challenge.lean`.
-/

namespace Maj3FormulaSize

theorem m5_formula_size_thm : formulaSize m5 = 14 :=
  m5_formula_size

theorem maj3_comp_xor2_formula_size_thm : formulaSize (comp maj3 xor2) = 20 :=
  maj3_comp_xor2_formula_size

theorem Gm_exact_size_thm {m : Nat} (hm : 0 < m)
    (h : (Fin m → Bool) → Bool) (hdep : DependsOnAll h) (hh : formulaSize h = m) :
    formulaSize (comp xor2 h) = 4 * m :=
  Gm_exact_size hm h hdep hh

theorem H6m_exact_size_thm {m : Nat} (hm : 0 < m)
    (h : (Fin m → Bool) → Bool) (hdep : DependsOnAll h) (hh : formulaSize h = m) :
    formulaSize (comp (comp maj3 xor2) h) = 20 * m :=
  H6m_exact_size hm h hdep hh

theorem maj3_comp_ip4_formula_size_thm : formulaSize (comp maj3 ip4) = 40 :=
  maj3_comp_ip4_formula_size

theorem maj3_comp_ip4_formula_depth_thm : formulaDepth (comp maj3 ip4) = 6 :=
  maj3_comp_ip4_formula_depth

theorem k7_formula_size_thm : formulaSize k7 = 17 :=
  k7_formula_size

theorem f8_formula_size_thm : formulaSize f8 = 19 :=
  f8_formula_size

theorem f8_min_rigidity_thm (T : Formula (Fin 8)) (hT : T.eval = f8) (hsz : T.size = 19) :
    T.varCount 0 = 2 ∧ T.varCount 1 = 2 ∧
    (∀ p ∈ T.leavesOf 0, T.absorbVal p = some false) ∧
    (∀ p ∈ T.leavesOf 1, T.absorbVal p = some false) :=
  f8_min_rigidity T hT hsz

theorem maj3_comp_maj3_formula_size_thm : formulaSize (comp maj3 maj3) = 25 :=
  maj3_comp_maj3_formula_size

theorem H9m_exact_size_thm {m : Nat} (hm : 0 < m)
    (h : (Fin m → Bool) → Bool) (hdep : DependsOnAll h) (hh : formulaSize h = m) :
    formulaSize (comp (comp maj3 maj3) h) = 25 * m :=
  H9m_exact_size hm h hdep hh

end Maj3FormulaSize
