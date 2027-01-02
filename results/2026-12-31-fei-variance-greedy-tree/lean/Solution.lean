module

public import FeiVarianceTree

public section

/-!
# Variance-Normalized Decision-Tree Bounds for the Fourier Entropy–Influence Conjecture (Solution)

Supplies complete, zero-`sorry`, zero-`native_decide` proofs for all 8 headline
theorems declared in `Challenge.lean` by delegating to `FeiVarianceTree`.
-/

namespace FeiVarianceTree

open Real Finset

theorem js_influence_phi_nonneg_thm {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    0 ≤ jsPhi t :=
  js_influence_phi_nonneg ht0 ht1

theorem binary_entropy_nat_le_thm {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    -(u * Real.log u + (1 - u) * Real.log (1 - u)) ≤ u * (1 - Real.log u) :=
  binary_entropy_nat_le hu0 hu1

theorem hereditary_max_inf_fei_step_thm {I V M : ℝ}
    (hI : 0 < I) (hIV : I < V) (hVM : V ≤ M * I) :
    (2 + 2 / Real.log 2) * I +
      V * (-(I / V * Real.log (I / V) + (1 - I / V) * Real.log (1 - I / V)) / Real.log 2)
    ≤ (Real.log M / Real.log 2 + 2 + 3 / Real.log 2) * I :=
  hereditary_max_inf_fei_step hI hIV hVM

theorem certificate_abel_weight_bound_thm (w m : ℕ) (_hm1 : 1 ≤ m) (hmw : m ≤ w) :
    ∑ k ∈ range m, Nat.choose w k ≤ (2 ^ w - 1) * Nat.choose (w - 1) (m - 1) :=
  certificate_abel_weight_bound w m _hm1 hmw

section EndToEndDecisionTreeFEI

theorem variance_normalized_single_step_thm {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (i : Fin n) :
    fourierEntropy f -
      (fourierEntropy (restrict f i false) + fourierEntropy (restrict f i true)) / 2 ≤
    (2 + 2 / Real.log 2) * Inf f i + Var f * h2 (Inf f i / Var f) :=
  variance_normalized_single_step hf i

theorem total_tree_variance_fei_bound_thm {n : ℕ} (T : DecisionTree n) (f : (Fin n → Bool) → ℝ)
    (hf : IsBoolean f) (hvalid : T.Valid) (hcomp : ∀ x, T.eval x = f x) :
    fourierEntropy f ≤
      (2 + 2 / Real.log 2) * totalInf f + treeTotalVar T f * h2 (totalInf f / treeTotalVar T f) :=
  total_tree_variance_fei_bound T f hf hvalid hcomp

theorem hereditary_max_inf_fei_bound_thm {n : ℕ} {M : ℝ} (hM : 1 ≤ M)
    (T : DecisionTree n) (f : (Fin n → Bool) → ℝ)
    (hf : IsBoolean f) (hvalid : T.Valid) (hcomp : ∀ x, T.eval x = f x)
    (hgreedy : T.IsGreedy M f) (hIpos : 0 < totalInf f) :
    fourierEntropy f ≤ (Real.log M / Real.log 2 + 2 + 3 / Real.log 2) * totalInf f :=
  hereditary_max_inf_fei_bound hM T f hf hvalid hcomp hgreedy hIpos

theorem hereditary_max_inf_fei_theorem_thm {n : ℕ} {M : ℝ} (hM : 1 ≤ M)
    (f : (Fin n → Bool) → ℝ) (hf : IsBoolean f) (hnonconst : 0 < Var f)
    (hhered : HereditaryMaxInf M f) :
    fourierEntropy f ≤ (Real.log M / Real.log 2 + 2 + 3 / Real.log 2) * totalInf f :=
  hereditary_max_inf_fei_theorem hM f hf hnonconst hhered

end EndToEndDecisionTreeFEI

end FeiVarianceTree
