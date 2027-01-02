module

public import RecMaj3Shrinkage

public section

/-!
# Super-Spectral Exponential De Morgan Formula Lower Bounds for Balanced Recursive Majority-of-3 (Solution)

Supplies complete, zero-`sorry`, zero-`native_decide` proofs for all nine
headline theorems declared in `Challenge.lean`.
-/

namespace RecMaj3Shrinkage

theorem formulaSize_comp_maj3_ge_thm {n : Nat} (f : (Fin n → Bool) → Bool)
    (hnc : ¬ IsConstant f) :
    9 * formulaSize f ≤ 2 * formulaSize (comp f maj3) :=
  formulaSize_comp_maj3_ge f hnc

theorem monoFormulaSize_comp_maj3_ge_thm {n : Nat} (f : (Fin n → Bool) → Bool)
    (hmono : IsMonotoneFn f) (hnc : ¬ IsConstant f) :
    9 * monoFormulaSize f ≤ 2 * monoFormulaSize (comp f maj3) :=
  monoFormulaSize_comp_maj3_ge f hmono hnc

theorem sharpness_Tk_exact_thm (k : Nat) (hk : 1 ≤ k) :
    9 * sumRestrSize (fun _ => .full) (Tk k hk) = 2 * 6 ^ k * (Tk k hk).size :=
  sharpness_Tk_exact k hk

theorem brecMaj3_formulaSize_ge_thm (h : Nat) (hh : 1 ≤ h) :
    5 * 9 ^ (h - 1) ≤ 2 ^ (h - 1) * formulaSize (brecMaj3 h) :=
  brecMaj3_formulaSize_ge h hh

theorem brecMaj3_monoFormulaSize_ge_thm (h : Nat) (hh : 1 ≤ h) :
    5 * 9 ^ (h - 1) ≤ 2 ^ (h - 1) * monoFormulaSize (brecMaj3 h) :=
  brecMaj3_monoFormulaSize_ge h hh

theorem brecMaj3_3_depth_ge_7_thm : 7 ≤ formulaDepth (brecMaj3 3) :=
  brecMaj3_3_depth_ge_7

theorem brecMaj3_super_spectral_thm : ∀ K : Nat, ∃ h : Nat, K * 4 ^ h < formulaSize (brecMaj3 h) :=
  brecMaj3_super_spectral

theorem brecMaj3_depth_super_linear_thm : ∀ C : Nat, ∃ h : Nat, 2 * h + C < formulaDepth (brecMaj3 h) :=
  brecMaj3_depth_super_linear

theorem brecMaj3_formulaSize_ge_from2_thm (h : Nat) (hh : 2 ≤ h)
    (h2 : 25 ≤ formulaSize (brecMaj3 2)) :
    25 * 9 ^ (h - 2) ≤ 2 ^ (h - 2) * formulaSize (brecMaj3 h) :=
  brecMaj3_formulaSize_ge_from2 h hh h2

end RecMaj3Shrinkage
