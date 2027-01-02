module

public import Maj3FormulaSize.XorMaj

@[expose] public section

namespace Maj3FormulaSize


theorem Gm_exact_size {m : Nat} (hm : 0 < m)
    (h : (Fin m → Bool) → Bool) (hdep : DependsOnAll h) (hh : formulaSize h = m) :
    formulaSize (comp xor2 h) = 4 * m := by
  have hnc : ¬ IsConstant xor2 := by
    rintro ⟨b, hb⟩; have h0 := hb (fun _ => false); have h1 := hb (fun i => i == 0)
    simp [xor2] at h0 h1; simp_all
  have heq := comp_readOnce_formula_size (n := 2) (m := m) (by omega) hm xor2 hnc h hdep hh
  rw [heq, xor2_formula_size]
  exact Nat.mul_comm m 4

end Maj3FormulaSize
