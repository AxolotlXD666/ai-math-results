module

public import XorLogrankPartition

public section

/-!
# Finite-Field Affine Partitions Refuting Single-Step Greedy Potentials for XOR Log-Rank (Solution)

Supplies complete, zero-`sorry`, zero-`native_decide` proofs for all 13 headline
theorems declared in `Challenge.lean` by delegating to `XorLogrankPartition`.
-/

namespace XorLogrankPartition

theorem hyperplane_l1_drop_pointwise_thm (u v : ℝ) :
    |u + v| + |u - v| = 2 * (|u| + |v| - min |u| |v|) :=
  hyperplane_l1_drop_pointwise u v

theorem hyperplane_l1_drop_sum_thm {ι : Type*} (s : Finset ι) (u v : ι → ℝ) :
    (∑ i ∈ s, (|u i + v i| + |u i - v i|)) / 2 =
      (∑ i ∈ s, (|u i| + |v i|)) - ∑ i ∈ s, min |u i| |v i| :=
  hyperplane_l1_drop_sum s u v

section FiniteFieldPartition

variable {F : Type*} [Field F]

theorem v_add_lam_ne_zero_thm (tr : F →+ ZMod 2) (lam v : F)
    (hlam : tr lam = 1) (hv : tr v = 0) : v + lam ≠ 0 :=
  v_add_lam_ne_zero tr lam v hlam hv

theorem affine_partition_cover_unique_thm (tr : F →+ ZMod 2) (lam : F) (hlam : tr lam = 1)
    (u v : F) (hv : tr v = 0) :
    ∃! a : F, inVa lam a (u, v) :=
  affine_partition_cover_unique tr lam hlam u v hv

theorem affine_partition_disjoint_thm (tr : F →+ ZMod 2) (lam : F) (hlam : tr lam = 1)
    {a b : F} (hab : a ≠ b) (p : F × F) (hp : tr p.2 = 0) :
    ¬ (inVa lam a p ∧ inVa lam b p) :=
  affine_partition_disjoint tr lam hlam hab p hp

theorem perp_solution_pair_thm [CharP F 2] (tr : F →+ ZMod 2)
    (hnondeg : ∀ x : F, (∀ v : F, tr v = 0 → tr (x * v) = 0) ↔ x = 0 ∨ x = 1)
    (ξ : F) (hξ : ξ ≠ 0) (η : F → ZMod 2) (a₁ : F)
    (hsol₁ : ∀ v : F, tr v = 0 → tr (ξ * (a₁ * v)) + η v = 0) :
    (a₁ + ξ⁻¹ ≠ a₁) ∧
    ∀ a : F, (∀ v : F, tr v = 0 → tr (ξ * (a * v)) + η v = 0) ↔ (a = a₁ ∨ a = a₁ + ξ⁻¹) :=
  perp_solution_pair tr hnondeg ξ hξ η a₁ hsol₁

end FiniteFieldPartition

section EndToEndCounterexample

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

omit [Fintype F] [DecidableEq F] [CharP F 2] in
theorem fd_is_boolean_thm (tr : F →+ ZMod 2) (lam : F)
    (u : F) (v : tr.ker) (y : F → ZMod 2) :
    fd tr lam u v y = 1 ∨ fd tr lam u v y = -1 :=
  fd_is_boolean tr lam u v y

omit [Fintype F] [DecidableEq F] [CharP F 2] in
theorem fd_monochromatic_on_Va_thm (tr : F →+ ZMod 2) (lam : F) (hlam : tr lam = 1)
    (a : F) (b : ZMod 2) (u : F) (v : tr.ker) (y : F → ZMod 2)
    (hVa : inVa lam a (u, v.1)) (hy : y a = b) :
    fd tr lam u v y = zmodSign b :=
  fd_monochromatic_on_Va tr lam hlam a b u v y hVa hy

open Classical in
theorem fd_sparsity_thm (tr : F →+ ZMod 2) [Fintype (tr.ker →+ ZMod 2)] :
    (Finset.univ.filter (fun ω => fdSpecAbs tr ω ≠ 0)).card = (Fintype.card F) ^ 2 :=
  fd_sparsity tr

open Classical in
theorem fd_l1_norm_thm (tr : F →+ ZMod 2) [Fintype (tr.ker →+ ZMod 2)] :
    ∑ ω : F × (tr.ker →+ ZMod 2) × (F → ZMod 2), fdSpecAbs tr ω =
      (Fintype.card F : ℝ) :=
  fd_l1_norm tr

open Classical in
theorem fd_hyperplane_l1_drop_le_one_thm (tr : F →+ ZMod 2) [Fintype (tr.ker →+ ZMod 2)]
    (hnondeg : ∀ x : F, (∀ v : F, tr v = 0 → tr (x * v) = 0) ↔ x = 0 ∨ x = 1)
    (α : F × (tr.ker →+ ZMod 2) × (F → ZMod 2)) (hα : α ≠ 0) :
    (∑ ω : F × (tr.ker →+ ZMod 2) × (F → ZMod 2),
      min (fdSpecAbs tr ω) (fdSpecAbs tr (ω + α))) / 2 ≤ 1 :=
  fd_hyperplane_l1_drop_le_one tr hnondeg α hα

open Classical in
theorem abs_fdHat_eq_fdSpecAbs_thm (tr : F →+ ZMod 2) (lam : F) (hlam : tr lam = 1)
    (ω : F × (tr.ker →+ ZMod 2) × (F → ZMod 2)) :
    |fdHat tr lam ω| = fdSpecAbs tr ω :=
  abs_fdHat_eq_fdSpecAbs tr lam hlam ω

open Classical in
theorem fd_walsh_hyperplane_l1_drop_le_one_thm (tr : F →+ ZMod 2) (lam : F) (hlam : tr lam = 1)
    [Fintype (tr.ker →+ ZMod 2)]
    (hnondeg : ∀ x : F, (∀ v : F, tr v = 0 → tr (x * v) = 0) ↔ x = 0 ∨ x = 1)
    (α : F × (tr.ker →+ ZMod 2) × (F → ZMod 2)) (hα : α ≠ 0) :
    (∑ ω : F × (tr.ker →+ ZMod 2) × (F → ZMod 2),
      min |fdHat tr lam ω| |fdHat tr lam (ω + α)|) / 2 ≤ 1 :=
  fd_walsh_hyperplane_l1_drop_le_one tr lam hlam hnondeg α hα

end EndToEndCounterexample

end XorLogrankPartition
