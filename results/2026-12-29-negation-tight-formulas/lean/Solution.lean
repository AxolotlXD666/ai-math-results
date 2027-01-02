module

public import NegationTightFormulas

public section

/-!
# Exact Monotone Decomposition, Double-Shadow Connectivity, and Cubic Parity Blow-Up (Solution)

Supplies complete, zero-`sorry`, zero-`native_decide` proofs for all eight
headline theorems declared in `Challenge.lean`.
-/

namespace NegationTightFormulas

theorem double_shadow_connected_thm {n : Nat} {A B : Vert n → Prop}
    (hA : IsUpset A) (hB : IsUpset B)
    (hBne : ∃ b : Vert n, B b) (hDS : DoubleShadow A B)
    {u v : Vert n} (hu : A u ∧ ¬ B u) (hv : A v ∧ ¬ B v) :
    ReachIn (fun w => A w ∧ ¬ B w) u v :=
  double_shadow_connected hA hB hBne hDS hu hv

theorem double_shadow_diameter_le_two_n_thm {n : Nat} {A B : Vert n → Prop}
    (hA : IsUpset A) (hB : IsUpset B)
    (hBne : ∃ b : Vert n, B b) (hDS : DoubleShadow A B)
    {u v : Vert n} (hu : A u ∧ ¬ B u) (hv : A v ∧ ¬ B v) :
    ∃ d : Nat, d ≤ 2 * n ∧ ReachLen (fun w => A w ∧ ¬ B w) u v d :=
  double_shadow_diameter_le_two_n hA hB hBne hDS hu hv

theorem chainTight_negBudget_formulaSize_eq_thm {n : Nat} {f : Vert n → Bool} {k : Nat}
    (hf : ChainTight f k) :
    formulaSizeNegBudget f k = canonCost f hf :=
  chainTight_negBudget_formulaSize_eq hf

theorem symmetric_negBudget_formulaSize_eq_thm {n : Nat} {f : Vert n → Bool} {w : Nat → Bool}
    (hsym : ∀ x : Vert n, f x = w (weight x)) :
    formulaSizeNegBudget f (prefixDrops w n) =
    ((transList n w).map (fun r => monoFormulaSize (threshold n r))).sum :=
  symmetric_negBudget_formulaSize_eq hsym

theorem khrapchenko_threshold_mono_thm (n r : Nat) (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    r * (n - r + 1) ≤ monoFormulaSize (threshold n r) :=
  khrapchenko_threshold_mono n r hr1 hrn

theorem parity_negBudget_cubic_lower_thm (n : Nat) :
    n * (n + 1) * (n + 2) ≤ 6 * formulaSizeNegBudget (xorN n) (n / 2) :=
  parity_negBudget_cubic_lower n

theorem one_not_circuit_exact_zero_zero_thm {n : Nat} {f : Vert n → Bool}
    (hf : ChainTight f 1) (h0 : f (zeroVert n) = false) (h1 : f (oneVert n) = false) :
    circuitSizeOneNot f = monoCircuitSizePair (rhoFn f hf 0) (deltaFn f hf 1) + 1 :=
  one_not_circuit_exact_zero_zero hf h0 h1

theorem xor3_one_not_circuit_ge_seven_thm :
    7 ≤ circuitSizeOneNot (xorN 3) :=
  xor3_one_not_circuit_ge_seven

end NegationTightFormulas
