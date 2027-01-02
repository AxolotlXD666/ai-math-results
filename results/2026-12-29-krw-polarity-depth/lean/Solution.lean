module

public import KrwPolarityDepth

public section

/-!
# Polarity Splitting, Reverse Parity-Majority Compositions, and Negation-Depth Separation (Solution)

Supplies complete, zero-`sorry`, zero-`native_decide` proofs for all eight
headline theorems declared in `Challenge.lean`.
-/

namespace KrwPolarityDepth

theorem positive_leaf_ancestor_chain_thm {α : Type} [DecidableEq α]
    {f : (α → Bool) → Bool} (w : α) (T : Formula α) (hT : T.eval = f)
    (hpos : T.posCountVar w = 1) :
    ∃ (αFn βFn : (α → Bool) → Bool),
      (∀ env, f (Formula.updateEnv env w false) = false → f (Formula.updateEnv env w true) = true →
        αFn env = true ∧ βFn env = false) ∧
      (∀ env, f (Formula.updateEnv env w true) = false → αFn env = false) ∧
      (∀ env, f (Formula.updateEnv env w false) = true → βFn env = true) ∧
      1 + L_plus_star αFn + L_plus_star βFn ≤ T.posCount :=
  positive_leaf_ancestor_chain w T hT hpos

theorem L_plus_maj3_thm : L_plus maj3 = 5 :=
  L_plus_maj3

theorem L_plus_t34_thm : L_plus thr3_4 = 8 :=
  L_plus_t34

theorem formulaSize_xor_ge_two_L_plus_thm {n m : Nat} (hn : 0 < n) (hm : 0 < m)
    (f : (Fin n → Bool) → Bool) (hncf : ¬ IsConstant f)
    (g : (Fin m → Bool) → Bool) (hncg : ¬ IsConstant g) :
    2 * L_plus f + 2 * L_plus g ≤ formulaSize (xorComp f g) :=
  formulaSize_xor_ge_two_L_plus hn hm f hncf g hncg

theorem revFamily_maj3_formula_size_thm {m r : Nat} (hm : 0 < m) (hr : 0 < r)
    (h : (Fin m → Bool) → Bool) (hro : IsMonoReadOnce h)
    (h' : (Fin r → Bool) → Bool) (hro' : IsReadOnce h') :
    formulaSize (revFamily h maj3 h') = 20 * m * r :=
  revFamily_maj3_formula_size hm hr h hro h' hro'

theorem revFamily_thr3_4_formula_size_thm {m r : Nat} (hm : 0 < m) (hr : 0 < r)
    (h : (Fin m → Bool) → Bool) (hro : IsMonoReadOnce h)
    (h' : (Fin r → Bool) → Bool) (hro' : IsReadOnce h') :
    formulaSize (revFamily h thr3_4 h') = 32 * m * r :=
  revFamily_thr3_4_formula_size hm hr h hro h' hro'

theorem revFamily_thr3_4_formula_depth_thm {k l : Nat}
    (h : (Fin (2 ^ k) → Bool) → Bool) (hro : IsMonoReadOnce h) (hd : formulaDepth h ≤ k)
    (h' : (Fin (2 ^ l) → Bool) → Bool) (hro' : IsReadOnce h') (hd' : formulaDepth h' ≤ l) :
    formulaDepth (revFamily h thr3_4 h') = 5 + k + l :=
  revFamily_thr3_4_formula_depth h hro hd h' hro' hd'

theorem j6_complete_profile_thm :
    formulaSize j6 = 11 ∧
    monoFormulaSize j6 = 11 ∧
    formulaDepth j6 = 4 ∧
    monoFormulaDepth j6 = 5 ∧
    formulaDepth j6 < monoFormulaDepth j6 :=
  j6_complete_profile

end KrwPolarityDepth
