module

public import Mathlib

@[expose] public section

/-!
# Finite-Field Affine Partitions Refuting Single-Step Greedy Potentials for XOR Log-Rank (Challenge)

Self-contained specification of the 13 headline theorems in `XorLogrankPartition`,
covering the exact hyperplane `L₁`-drop identity, the finite-field affine partition
`V_a` with exact multiplicity 0 or 2 in `V_a^⊥`, the explicit counterexample `f_d`,
its exact sparsity and spectral `L₁` norm, the Walsh–Fourier bridge, and the
single-step hyperplane `L₁`-drop upper bound `≤ 1`.
-/

namespace XorLogrankPartition

theorem hyperplane_l1_drop_pointwise_thm (u v : ℝ) :
    |u + v| + |u - v| = 2 * (|u| + |v| - min |u| |v|) := by
  sorry

theorem hyperplane_l1_drop_sum_thm {ι : Type*} (s : Finset ι) (u v : ι → ℝ) :
    (∑ i ∈ s, (|u i + v i| + |u i - v i|)) / 2 =
      (∑ i ∈ s, (|u i| + |v i|)) - ∑ i ∈ s, min |u i| |v i| := by
  sorry

section FiniteFieldPartition

variable {F : Type*} [Field F]

/-- Membership in the affine subspace `V_a = {(a * (v + lam), v) : tr v = 0}`. -/
def inVa (lam a : F) (p : F × F) : Prop :=
  p.1 = a * (p.2 + lam)

theorem v_add_lam_ne_zero_thm (tr : F →+ ZMod 2) (lam v : F)
    (hlam : tr lam = 1) (hv : tr v = 0) : v + lam ≠ 0 := by
  sorry

theorem affine_partition_cover_unique_thm (tr : F →+ ZMod 2) (lam : F) (hlam : tr lam = 1)
    (u v : F) (hv : tr v = 0) :
    ∃! a : F, inVa lam a (u, v) := by
  sorry

theorem affine_partition_disjoint_thm (tr : F →+ ZMod 2) (lam : F) (hlam : tr lam = 1)
    {a b : F} (hab : a ≠ b) (p : F × F) (hp : tr p.2 = 0) :
    ¬ (inVa lam a p ∧ inVa lam b p) := by
  sorry

theorem perp_solution_pair_thm [CharP F 2] (tr : F →+ ZMod 2)
    (hnondeg : ∀ x : F, (∀ v : F, tr v = 0 → tr (x * v) = 0) ↔ x = 0 ∨ x = 1)
    (ξ : F) (hξ : ξ ≠ 0) (η : F → ZMod 2) (a₁ : F)
    (hsol₁ : ∀ v : F, tr v = 0 → tr (ξ * (a₁ * v)) + η v = 0) :
    (a₁ + ξ⁻¹ ≠ a₁) ∧
    ∀ a : F, (∀ v : F, tr v = 0 → tr (ξ * (a * v)) + η v = 0) ↔ (a = a₁ ∨ a = a₁ + ξ⁻¹) := by
  sorry

end FiniteFieldPartition

section EndToEndCounterexample

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- Sign character `(-1)^z : ZMod 2 → ℝ`. -/
def zmodSign (z : ZMod 2) : ℝ :=
  if z = 0 then 1 else -1

/-- The explicit Boolean counterexample function `f_d` on `F × tr.ker × (F → ZMod 2)`:
for `(u, v) ∈ V_a` (with unique `a = u * (v + lam)⁻¹`), output `(-1)^(y a)`. -/
noncomputable def fd (tr : F →+ ZMod 2) (lam : F)
    (u : F) (v : tr.ker) (y : F → ZMod 2) : ℝ :=
  zmodSign (y (u * (v.1 + lam)⁻¹))

omit [Fintype F] [DecidableEq F] [CharP F 2] in
theorem fd_is_boolean_thm (tr : F →+ ZMod 2) (lam : F)
    (u : F) (v : tr.ker) (y : F → ZMod 2) :
    fd tr lam u v y = 1 ∨ fd tr lam u v y = -1 := by
  sorry

omit [Fintype F] [DecidableEq F] [CharP F 2] in
theorem fd_monochromatic_on_Va_thm (tr : F →+ ZMod 2) (lam : F) (hlam : tr lam = 1)
    (a : F) (b : ZMod 2) (u : F) (v : tr.ker) (y : F → ZMod 2)
    (hVa : inVa lam a (u, v.1)) (hy : y a = b) :
    fd tr lam u v y = zmodSign b := by
  sorry

/-- Orthogonality predicate `(ξ, η) ∈ V_a^⊥`:
`∀ v ∈ H, tr (ξ * (a * v)) + η v = 0`. -/
def inPerp (tr : F →+ ZMod 2) (ξ : F) (η : tr.ker →+ ZMod 2) (a : F) : Prop :=
  ∀ v : tr.ker, tr (ξ * (a * v.1)) + η v = 0

open Classical in
/-- Exact Fourier spectrum magnitude `|f_d̂(ξ, η, γ)|`: equals `|F|⁻¹` when `γ = Pi.single a 1`
and `(ξ, η) ∈ V_a^⊥`, and `0` otherwise. -/
noncomputable def fdSpecAbs (tr : F →+ ZMod 2)
    (ω : F × (tr.ker →+ ZMod 2) × (F → ZMod 2)) : ℝ :=
  if ∃ a : F, ω.2.2 = Pi.single a 1 ∧ inPerp tr ω.1 ω.2.1 a then (Fintype.card F : ℝ)⁻¹ else 0

open Classical in
theorem fd_sparsity_thm (tr : F →+ ZMod 2) [Fintype (tr.ker →+ ZMod 2)] :
    (Finset.univ.filter (fun ω => fdSpecAbs tr ω ≠ 0)).card = (Fintype.card F) ^ 2 := by
  sorry

open Classical in
theorem fd_l1_norm_thm (tr : F →+ ZMod 2) [Fintype (tr.ker →+ ZMod 2)] :
    ∑ ω : F × (tr.ker →+ ZMod 2) × (F → ZMod 2), fdSpecAbs tr ω =
      (Fintype.card F : ℝ) := by
  sorry

open Classical in
theorem fd_hyperplane_l1_drop_le_one_thm (tr : F →+ ZMod 2) [Fintype (tr.ker →+ ZMod 2)]
    (hnondeg : ∀ x : F, (∀ v : F, tr v = 0 → tr (x * v) = 0) ↔ x = 0 ∨ x = 1)
    (α : F × (tr.ker →+ ZMod 2) × (F → ZMod 2)) (hα : α ≠ 0) :
    (∑ ω : F × (tr.ker →+ ZMod 2) × (F → ZMod 2),
      min (fdSpecAbs tr ω) (fdSpecAbs tr (ω + α))) / 2 ≤ 1 := by
  sorry

/-- Exact Walsh–Fourier coefficient of `f_d` at frequency `ω = (ξ, η, γ)`:
`f_d̂(ξ, η, γ) = (|F| * |H| * |F → ZMod 2|)⁻¹ * ∑_{u, v, y} fd(u, v, y) * (-1)^(tr(ξ u) + η v + ∑_b γ b * y b)`. -/
noncomputable def fdHat (tr : F →+ ZMod 2) (lam : F)
    (ω : F × (tr.ker →+ ZMod 2) × (F → ZMod 2)) : ℝ :=
  ((Fintype.card F * Fintype.card tr.ker * Fintype.card (F → ZMod 2) : ℕ) : ℝ)⁻¹ *
    ∑ u : F, ∑ v : tr.ker, ∑ y : F → ZMod 2,
      fd tr lam u v y * zmodSign (tr (ω.1 * u) + ω.2.1 v + ∑ b : F, ω.2.2 b * y b)

open Classical in
theorem abs_fdHat_eq_fdSpecAbs_thm (tr : F →+ ZMod 2) (lam : F) (hlam : tr lam = 1)
    (ω : F × (tr.ker →+ ZMod 2) × (F → ZMod 2)) :
    |fdHat tr lam ω| = fdSpecAbs tr ω := by
  sorry

open Classical in
theorem fd_walsh_hyperplane_l1_drop_le_one_thm (tr : F →+ ZMod 2) (lam : F) (hlam : tr lam = 1)
    [Fintype (tr.ker →+ ZMod 2)]
    (hnondeg : ∀ x : F, (∀ v : F, tr v = 0 → tr (x * v) = 0) ↔ x = 0 ∨ x = 1)
    (α : F × (tr.ker →+ ZMod 2) × (F → ZMod 2)) (hα : α ≠ 0) :
    (∑ ω : F × (tr.ker →+ ZMod 2) × (F → ZMod 2),
      min |fdHat tr lam ω| |fdHat tr lam (ω + α)|) / 2 ≤ 1 := by
  sorry

end EndToEndCounterexample

end XorLogrankPartition
