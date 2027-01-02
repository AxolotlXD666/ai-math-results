module

public import Mathlib

@[expose] public section

/-!
# Variance-Normalized Decision-Tree Bounds for the Fourier Entropy–Influence Conjecture (Challenge)

Self-contained specification of the 8 headline theorems in `FeiVarianceTree`,
covering the sharp JS–influence constant `2 / ln 2`, the variance-normalized
single-step entropy bound, the total tree-variance FEI bound, and the complete
hereditary max-influence FEI meta-theorem.
-/

namespace FeiVarianceTree

open Real Finset

/-- Auxiliary function `φ(t) = (1-t)^2/2 - (1/2) ln(2/(1+t^2)) - (t^2/2) ln(2 t^2/(1+t^2))`
governing the exact sharp JS-to-influence constant `C_JS = 2 / ln 2`. -/
noncomputable def jsPhi (t : ℝ) : ℝ :=
  (1 - t) ^ 2 / 2 - (1 / 2) * Real.log (2 / (1 + t ^ 2)) -
    (t ^ 2 / 2) * Real.log (2 * t ^ 2 / (1 + t ^ 2))

theorem js_influence_phi_nonneg_thm {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    0 ≤ jsPhi t := by
  sorry

theorem binary_entropy_nat_le_thm {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    -(u * Real.log u + (1 - u) * Real.log (1 - u)) ≤ u * (1 - Real.log u) := by
  sorry

theorem hereditary_max_inf_fei_step_thm {I V M : ℝ}
    (hI : 0 < I) (hIV : I < V) (hVM : V ≤ M * I) :
    (2 + 2 / Real.log 2) * I +
      V * (-(I / V * Real.log (I / V) + (1 - I / V) * Real.log (1 - I / V)) / Real.log 2)
    ≤ (Real.log M / Real.log 2 + 2 + 3 / Real.log 2) * I := by
  sorry

theorem certificate_abel_weight_bound_thm (w m : ℕ) (_hm1 : 1 ≤ m) (hmw : m ≤ w) :
    ∑ k ∈ range m, Nat.choose w k ≤ (2 ^ w - 1) * Nat.choose (w - 1) (m - 1) := by
  sorry

section EndToEndDecisionTreeFEI

/-- Natural-log binary entropy `h_nat(u) = -(u ln u + (1 - u) ln(1 - u))` (with `0 ln 0 = 0`). -/
noncomputable def hNat (u : ℝ) : ℝ :=
  -(u * Real.log u + (1 - u) * Real.log (1 - u))

/-- Base-2 binary entropy `h_2(u) = h_nat(u) / ln 2`. -/
noncomputable def h2 (u : ℝ) : ℝ :=
  hNat u / Real.log 2

/-- Walsh character `χ_S(x) = ∏_{i ∈ S} (if x i then -1 else 1)`. -/
def chi {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, if x i then (-1 : ℝ) else 1

/-- Boolean function predicate: `f(x) ∈ {-1, +1}` for all `x`. -/
def IsBoolean {n : ℕ} (f : (Fin n → Bool) → ℝ) : Prop :=
  ∀ x, f x = 1 ∨ f x = -1

/-- Walsh–Fourier coefficient `f̂(S) = 2^{-n} ∑_x f(x) χ_S(x)`. -/
noncomputable def fHat {n : ℕ} (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, f x * chi S x

/-- Coordinate restriction `f|_{x_i = b}` (still on `Fin n → Bool`, ignoring coordinate `i`). -/
def restrict {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n) (b : Bool) : (Fin n → Bool) → ℝ :=
  fun x => f (Function.update x i b)

/-- Coordinate influence `Inf_i(f) = ∑_{S ∋ i} f̂(S)^2`. -/
noncomputable def Inf {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), (fHat f S) ^ 2

/-- Total influence `I(f) = ∑_{i=1}^n Inf_i(f)`. -/
noncomputable def totalInf {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ i : Fin n, Inf f i

/-- Variance `Var(f) = ∑_{S ≠ ∅} f̂(S)^2`. -/
noncomputable def Var {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅), (fHat f S) ^ 2

/-- Fourier entropy `H(f̂^2) = ∑_S -(f̂(S)^2 * ln(f̂(S)^2)) / ln 2`. -/
noncomputable def fourierEntropy {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  (∑ S : Finset (Fin n), -((fHat f S) ^ 2 * Real.log ((fHat f S) ^ 2))) / Real.log 2

theorem variance_normalized_single_step_thm {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (i : Fin n) :
    fourierEntropy f -
      (fourierEntropy (restrict f i false) + fourierEntropy (restrict f i true)) / 2 ≤
    (2 + 2 / Real.log 2) * Inf f i + Var f * h2 (Inf f i / Var f) := by
  sorry

/-- Binary decision trees over `Fin n`. -/
inductive DecisionTree (n : ℕ) where
  | leaf (val : Bool) : DecisionTree n
  | branch (i : Fin n) (left right : DecisionTree n) : DecisionTree n

/-- Evaluate a decision tree on `x : Fin n → Bool`, returning `+1` (`false`) or `-1` (`true`). -/
def DecisionTree.eval {n : ℕ} : DecisionTree n → (Fin n → Bool) → ℝ
  | .leaf b, _ => if b then -1 else 1
  | .branch i l r, x => if x i then r.eval x else l.eval x

/-- Total expected node variance `V(T, f) = ∑_{v ∈ T} Pr[v] * Var(f_v)` computed recursively. -/
noncomputable def treeTotalVar {n : ℕ} : DecisionTree n → ((Fin n → Bool) → ℝ) → ℝ
  | .leaf _, _ => 0
  | .branch i l r, f =>
      Var f + (treeTotalVar l (restrict f i false) + treeTotalVar r (restrict f i true)) / 2

/-- Predicate that coordinate `i` is never queried anywhere in `T`. -/
def DecisionTree.NoQuery {n : ℕ} (i : Fin n) : DecisionTree n → Prop
  | .leaf _ => True
  | .branch j l r => j ≠ i ∧ l.NoQuery i ∧ r.NoQuery i

/-- Predicate that no coordinate is queried more than once along any root-to-leaf path. -/
def DecisionTree.Valid {n : ℕ} : DecisionTree n → Prop
  | .leaf _ => True
  | .branch i l r => l.NoQuery i ∧ r.NoQuery i ∧ l.Valid ∧ r.Valid

theorem total_tree_variance_fei_bound_thm {n : ℕ} (T : DecisionTree n) (f : (Fin n → Bool) → ℝ)
    (hf : IsBoolean f) (hvalid : T.Valid) (hcomp : ∀ x, T.eval x = f x) :
    fourierEntropy f ≤
      (2 + 2 / Real.log 2) * totalInf f + treeTotalVar T f * h2 (totalInf f / treeTotalVar T f) := by
  sorry

/-- Predicate that a decision tree `T` queries a coordinate of influence at least `Var(f_v) / M`
at every internal node `v` (satisfied by the greedy max-influence tree under the hereditary
hypothesis `max_j Inf_j(g) ≥ Var(g) / M`). -/
def DecisionTree.IsGreedy {n : ℕ} (M : ℝ) : DecisionTree n → ((Fin n → Bool) → ℝ) → Prop
  | .leaf _, _ => True
  | .branch i l r, f =>
      Var f ≤ M * Inf f i ∧
      l.IsGreedy M (restrict f i false) ∧
      r.IsGreedy M (restrict f i true)

theorem hereditary_max_inf_fei_bound_thm {n : ℕ} {M : ℝ} (hM : 1 ≤ M)
    (T : DecisionTree n) (f : (Fin n → Bool) → ℝ)
    (hf : IsBoolean f) (hvalid : T.Valid) (hcomp : ∀ x, T.eval x = f x)
    (hgreedy : T.IsGreedy M f) (hIpos : 0 < totalInf f) :
    fourierEntropy f ≤ (Real.log M / Real.log 2 + 2 + 3 / Real.log 2) * totalInf f := by
  sorry

/-- Transitive closure of coordinate restrictions. -/
inductive IsRestriction {n : ℕ} : ((Fin n → Bool) → ℝ) → ((Fin n → Bool) → ℝ) → Prop where
  | refl (f) : IsRestriction f f
  | step {f g} (i : Fin n) (b : Bool) : IsRestriction f g → IsRestriction f (restrict g i b)

/-- Hereditary max-influence hypothesis: every non-constant restriction `g` of `f`
has a coordinate `i` with `Var g ≤ M * Inf g i`. -/
def HereditaryMaxInf {n : ℕ} (M : ℝ) (f : (Fin n → Bool) → ℝ) : Prop :=
  ∀ g, IsRestriction f g → 0 < Var g → ∃ i : Fin n, Var g ≤ M * Inf g i

theorem hereditary_max_inf_fei_theorem_thm {n : ℕ} {M : ℝ} (hM : 1 ≤ M)
    (f : (Fin n → Bool) → ℝ) (hf : IsBoolean f) (hnonconst : 0 < Var f)
    (hhered : HereditaryMaxInf M f) :
    fourierEntropy f ≤ (Real.log M / Real.log 2 + 2 + 3 / Real.log 2) * totalInf f := by
  sorry

end EndToEndDecisionTreeFEI

end FeiVarianceTree
