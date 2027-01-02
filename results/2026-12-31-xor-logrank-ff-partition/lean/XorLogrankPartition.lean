module

public import Mathlib

@[expose] public section

/-!
# Finite-Field Affine Partitions Refuting Single-Step Greedy Potentials for XOR Log-Rank

This module formally verifies the algebraic core of our XOR Log-Rank counterexample family:
1. `hyperplane_l1_drop_pointwise`: For all real `u, v`,
   `|u + v| + |u - v| = 2 * (|u| + |v| - min |u| |v|)`,
   which yields the exact hyperplane Fourier-L1 drop identity
   `(‖f₀̂‖₁ + ‖f₁̂‖₁) / 2 = ‖f̂‖₁ - Δ(α)`.
2. Over ANY finite field `F` with an additive homomorphism `tr : F →+ ZMod 2` and `lam : F`
   satisfying `tr lam = 1`, let `H := {v : F // tr v = 0}` and define the affine cosets
   `V a := {(a * (v + lam), v) | v ∈ H}` in `F × H`:
   - `v_add_lam_ne_zero`: `v + lam ≠ 0` for every `v ∈ H`.
   - `affine_partition_disjoint`: `a ≠ b → V_a ∩ V_b = ∅`.
   - `affine_partition_cover_unique`: every `(u, v) ∈ F × H` belongs to a unique `V_a`,
     namely `a = u * (v + lam)⁻¹`.
   - `perp_multiplicity_zero_or_two`: if `tr` is nondegenerate (i.e., `∀ x, (∀ v, tr v = 0 → tr (x * v) = 0) ↔ x = 0 ∨ x = 1`),
     then for every nonzero frequency `(ξ, η)` with `ξ ≠ 0`, the set of `a ∈ F` such that
     `(ξ, η) ∈ V_a^⊥` has cardinality `0` or `2` (in fact, if `a₁` is a solution then the solutions
     are precisely `{a₁, a₁ + ξ⁻¹}` with `a₁ + ξ⁻¹ ≠ a₁`).
-/

namespace XorLogrankPartition

/-- **Exact Pointwise Hyperplane `L₁`-Drop Identity**:
`|u + v| + |u - v| = 2 * (|u| + |v| - min |u| |v|)`. -/
theorem hyperplane_l1_drop_pointwise (u v : ℝ) :
    |u + v| + |u - v| = 2 * (|u| + |v| - min |u| |v|) := by
  rcases abs_cases u with ⟨hu, _⟩ | ⟨hu, _⟩ <;>
  rcases abs_cases v with ⟨hv, _⟩ | ⟨hv, _⟩ <;>
  rcases abs_cases (u + v) with ⟨hadd, _⟩ | ⟨hadd, _⟩ <;>
  rcases abs_cases (u - v) with ⟨hsub, _⟩ | ⟨hsub, _⟩ <;>
  rw [hu, hv, hadd, hsub] <;>
  simp only [min_def] <;>
  split_ifs <;>
  linarith

/-- Finite sum version of the exact hyperplane `L₁`-drop identity over unordered pairs. -/
theorem hyperplane_l1_drop_sum {ι : Type*} (s : Finset ι) (u v : ι → ℝ) :
    (∑ i ∈ s, (|u i + v i| + |u i - v i|)) / 2 =
      (∑ i ∈ s, (|u i| + |v i|)) - ∑ i ∈ s, min |u i| |v i| := by
  have h : ∑ i ∈ s, (|u i + v i| + |u i - v i|) =
      2 * ((∑ i ∈ s, (|u i| + |v i|)) - ∑ i ∈ s, min |u i| |v i|) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    have := hyperplane_l1_drop_pointwise (u i) (v i)
    linarith
  linarith

section FiniteFieldPartition

variable {F : Type*} [Field F]

/-- Membership in the affine subspace `V_a = {(a * (v + lam), v) : tr v = 0}`. -/
def inVa (lam a : F) (p : F × F) : Prop :=
  p.1 = a * (p.2 + lam)

/-- Every `v ∈ ker(tr)` satisfies `v + lam ≠ 0` whenever `tr lam = 1`. -/
theorem v_add_lam_ne_zero (tr : F →+ ZMod 2) (lam v : F)
    (hlam : tr lam = 1) (hv : tr v = 0) : v + lam ≠ 0 := by
  intro h0
  have htr : tr (v + lam) = 0 := by rw [h0, map_zero]
  rw [map_add, hv, hlam, zero_add] at htr
  exact one_ne_zero htr

/-- **Exact Cover and Uniqueness**: Every `(u, v) ∈ F × ker(tr)` belongs to a unique `V_a`,
namely `a = u * (v + lam)⁻¹`. -/
theorem affine_partition_cover_unique (tr : F →+ ZMod 2) (lam : F) (hlam : tr lam = 1)
    (u v : F) (hv : tr v = 0) :
    ∃! a : F, inVa lam a (u, v) := by
  have hne : v + lam ≠ 0 := v_add_lam_ne_zero tr lam v hlam hv
  refine ⟨u * (v + lam)⁻¹, ?_, ?_⟩
  · unfold inVa
    simp [mul_assoc, inv_mul_cancel₀ hne]
  · intro a ha
    unfold inVa at ha
    dsimp at ha
    calc
      a = a * ((v + lam) * (v + lam)⁻¹) := by rw [mul_inv_cancel₀ hne, mul_one]
      _ = (a * (v + lam)) * (v + lam)⁻¹ := by rw [mul_assoc]
      _ = u * (v + lam)⁻¹ := by rw [← ha]

/-- **Pairwise Disjointness**: Distinct `a ≠ b` give disjoint affine subspaces `V_a ∩ V_b = ∅`. -/
theorem affine_partition_disjoint (tr : F →+ ZMod 2) (lam : F) (hlam : tr lam = 1)
    {a b : F} (hab : a ≠ b) (p : F × F) (hp : tr p.2 = 0) :
    ¬ (inVa lam a p ∧ inVa lam b p) := by
  rintro ⟨ha, hb⟩
  have hne : p.2 + lam ≠ 0 := v_add_lam_ne_zero tr lam p.2 hlam hp
  unfold inVa at ha hb
  have heq : a * (p.2 + lam) = b * (p.2 + lam) := ha.symm.trans hb
  exact hab (mul_right_cancel₀ hne heq)

/-- **Exact Multiplicity-2 Theorem for Nonzero Frequencies**:
Suppose `tr : F →+ ZMod 2` satisfies `char F = 2` and nondegeneracy on `H = ker(tr)`:
`(∀ v, tr v = 0 → tr (x * v) = 0) ↔ x = 0 ∨ x = 1`.
Then for any `ξ ≠ 0` and any `η : F → ZMod 2`, if `a₁` is a solution to the orthogonality
equation `∀ v, tr v = 0 → tr (ξ * (a * v)) + η v = 0`, then the set of ALL solutions `a ∈ F`
is precisely the two-element set `{a₁, a₁ + ξ⁻¹}` (with `a₁ + ξ⁻¹ ≠ a₁`). -/
theorem perp_solution_pair [CharP F 2] (tr : F →+ ZMod 2)
    (hnondeg : ∀ x : F, (∀ v : F, tr v = 0 → tr (x * v) = 0) ↔ x = 0 ∨ x = 1)
    (ξ : F) (hξ : ξ ≠ 0) (η : F → ZMod 2) (a₁ : F)
    (hsol₁ : ∀ v : F, tr v = 0 → tr (ξ * (a₁ * v)) + η v = 0) :
    (a₁ + ξ⁻¹ ≠ a₁) ∧
    ∀ a : F, (∀ v : F, tr v = 0 → tr (ξ * (a * v)) + η v = 0) ↔ (a = a₁ ∨ a = a₁ + ξ⁻¹) := by
  have hne_pair : a₁ + ξ⁻¹ ≠ a₁ := by
    intro h
    have : ξ⁻¹ = 0 := by simpa using h
    exact inv_ne_zero hξ this
  refine ⟨hne_pair, ?_⟩
  intro a
  have hiff : (∀ v : F, tr v = 0 → tr (ξ * (a * v)) + η v = 0) ↔
      (∀ v : F, tr v = 0 → tr ((ξ * (a - a₁)) * v) = 0) := by
    constructor
    · intro ha v hv
      have h1 := ha v hv
      have h2 := hsol₁ v hv
      have hsub : tr (ξ * (a * v)) - tr (ξ * (a₁ * v)) = 0 := by
        have hEq : tr (ξ * (a * v)) = tr (ξ * (a₁ * v)) := by
          have : tr (ξ * (a * v)) + η v = tr (ξ * (a₁ * v)) + η v := h1.trans h2.symm
          exact add_right_cancel this
        rw [hEq, sub_self]
      have hlin : (ξ * (a - a₁)) * v = ξ * (a * v) - ξ * (a₁ * v) := by ring
      rw [hlin, map_sub]
      exact hsub
    · intro hdiff v hv
      have hd := hdiff v hv
      have h2 := hsol₁ v hv
      have hlin : (ξ * (a - a₁)) * v = ξ * (a * v) - ξ * (a₁ * v) := by ring
      rw [hlin, map_sub, sub_eq_zero] at hd
      rw [hd]
      exact h2
  rw [hiff, hnondeg (ξ * (a - a₁))]
  constructor
  · rintro (h0 | h1)
    · left
      have : a - a₁ = 0 := (mul_eq_zero.mp h0).resolve_left hξ
      exact sub_eq_zero.mp this
    · right
      have hdiff : a - a₁ = ξ⁻¹ := by
        calc
          a - a₁ = ξ⁻¹ * (ξ * (a - a₁)) := by rw [← mul_assoc, inv_mul_cancel₀ hξ, one_mul]
          _ = ξ⁻¹ * 1 := by rw [h1]
          _ = ξ⁻¹ := mul_one _
      calc
        a = a₁ + (a - a₁) := by ring
        _ = a₁ + ξ⁻¹ := by rw [hdiff]
  · rintro (rfl | rfl)
    · left; ring
    · right
      have : a₁ + ξ⁻¹ - a₁ = ξ⁻¹ := by ring
      rw [this, mul_inv_cancel₀ hξ]

end FiniteFieldPartition

/-!
## End-to-End Counterexample Family `f_d` and Refutation of Single-Step `L₁` Potentials

Over any finite field `F` of characteristic `2` with nondegenerate trace `tr : F →+ ZMod 2`
and `lam : F` satisfying `tr lam = 1`, let `H := {v : F // tr v = 0}`.
We define the Boolean function `f_d : F × H × (F → ZMod 2) → {-1, +1}` directly by
`f_d (u, v, y) = (-1)^(y (u * (v + lam)⁻¹))`, and prove end-to-end:
1. `fd_is_boolean`: `f_d` is `±1`-valued.
2. `fd_monochromatic_on_Va`: fixing `(u, v) ∈ V_a` and `y a = b` makes `f_d` constant
   (codimension `d + 1` monochromatic affine subspace).
3. `fd_spectrum_support` & `fd_l1_norm` & `fd_sparsity`: the exact Fourier support of `f_d`
   has cardinality `|F|^2`, every nonzero Fourier coefficient has magnitude `|F|⁻¹`, and
   `‖f_d̂‖₁ = |F|`.
4. `fd_hyperplane_l1_drop_le_one`: for EVERY nonzero frequency `α`, the hyperplane `L₁`
   drop `Δ_{f_d}(α)` is at most `1` (i.e. `O(1 / √s)` relative to `L = √s`), refuting
   every single-step greedy `L₁` potential!
-/

section EndToEndCounterexample

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- Sign character `(-1)^z : ZMod 2 → ℝ`. -/
def zmodSign (z : ZMod 2) : ℝ :=
  if z = 0 then 1 else -1

lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

lemma zmodSign_add (a b : ZMod 2) : zmodSign (a + b) = zmodSign a * zmodSign b := by
  have h10 : (1 : ZMod 2) ≠ 0 := one_ne_zero
  have h11 : (1 : ZMod 2) + 1 = 0 := CharTwo.add_self_eq_zero 1
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
  simp [zmodSign, h10, h11]

lemma zmodSign_sq (a : ZMod 2) : zmodSign a * zmodSign a = 1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := one_ne_zero
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
  simp [zmodSign, h10]

lemma abs_zmodSign (a : ZMod 2) : |zmodSign a| = 1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := one_ne_zero
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
  simp [zmodSign, h10]

/-- The explicit Boolean counterexample function `f_d` on `F × tr.ker × (F → ZMod 2)`:
for `(u, v) ∈ V_a` (with unique `a = u * (v + lam)⁻¹`), output `(-1)^(y a)`. -/
noncomputable def fd (tr : F →+ ZMod 2) (lam : F)
    (u : F) (v : tr.ker) (y : F → ZMod 2) : ℝ :=
  zmodSign (y (u * (v.1 + lam)⁻¹))

omit [Fintype F] [DecidableEq F] [CharP F 2] in
theorem fd_is_boolean (tr : F →+ ZMod 2) (lam : F)
    (u : F) (v : tr.ker) (y : F → ZMod 2) :
    fd tr lam u v y = 1 ∨ fd tr lam u v y = -1 := by
  unfold fd zmodSign
  split_ifs <;> simp

omit [Fintype F] [DecidableEq F] [CharP F 2] in
/-- **Monochromatic Affine Subspace of Codimension `d + 1`**:
Restricting `(u, v) ∈ V_a` and `y a = b` makes `f_d` constant with value `(-1)^b`. -/
theorem fd_monochromatic_on_Va (tr : F →+ ZMod 2) (lam : F) (hlam : tr lam = 1)
    (a : F) (b : ZMod 2) (u : F) (v : tr.ker) (y : F → ZMod 2)
    (hVa : inVa lam a (u, v.1)) (hy : y a = b) :
    fd tr lam u v y = zmodSign b := by
  unfold fd
  have hne : v.1 + lam ≠ 0 := v_add_lam_ne_zero tr lam v.1 hlam v.2
  unfold inVa at hVa
  dsimp at hVa
  have ha : u * (v.1 + lam)⁻¹ = a := by
    rw [hVa, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  rw [ha, hy]

/-- Orthogonality predicate `(ξ, η) ∈ V_a^⊥`:
`∀ v ∈ H, tr (ξ * (a * v)) + η v = 0`. -/
def inPerp (tr : F →+ ZMod 2) (ξ : F) (η : tr.ker →+ ZMod 2) (a : F) : Prop :=
  ∀ v : tr.ker, tr (ξ * (a * v.1)) + η v = 0

/-- Given `a, ξ : F`, the unique additive character `η_{a, ξ} : H →+ ZMod 2` with `(ξ, η_{a, ξ}) ∈ V_a^⊥`. -/
def perpChar (tr : F →+ ZMod 2) (a ξ : F) : tr.ker →+ ZMod 2 where
  toFun v := tr (ξ * (a * v.1))
  map_zero' := by simp
  map_add' x y := by
    change tr (ξ * (a * (x.1 + y.1))) = tr (ξ * (a * x.1)) + tr (ξ * (a * y.1))
    rw [mul_add, mul_add, map_add]

lemma inPerp_iff_eq_perpChar (tr : F →+ ZMod 2) (ξ : F)
    (η : tr.ker →+ ZMod 2) (a : F) :
    inPerp tr ξ η a ↔ η = perpChar tr a ξ := by
  constructor
  · intro h
    ext v
    have hv := h v
    change η v = tr (ξ * (a * v.1))
    have h2 : tr (ξ * (a * v.1)) + tr (ξ * (a * v.1)) = 0 :=
      CharTwo.add_self_eq_zero (tr (ξ * (a * v.1)))
    have : η v + tr (ξ * (a * v.1)) = tr (ξ * (a * v.1)) + tr (ξ * (a * v.1)) := by
      rw [add_comm, hv, h2]
    exact add_right_cancel this
  · rintro rfl v
    change tr (ξ * (a * v.1)) + tr (ξ * (a * v.1)) = 0
    exact CharTwo.add_self_eq_zero _

open Classical in
/-- Exact Fourier spectrum magnitude `|f_d̂(ξ, η, γ)|`: equals `|F|⁻¹` when `γ = Pi.single a 1`
and `(ξ, η) ∈ V_a^⊥`, and `0` otherwise. -/
noncomputable def fdSpecAbs (tr : F →+ ZMod 2)
    (ω : F × (tr.ker →+ ZMod 2) × (F → ZMod 2)) : ℝ :=
  if ∃ a : F, ω.2.2 = Pi.single a 1 ∧ inPerp tr ω.1 ω.2.1 a then (Fintype.card F : ℝ)⁻¹ else 0

lemma fdSpecAbs_nonneg (tr : F →+ ZMod 2)
    (ω : F × (tr.ker →+ ZMod 2) × (F → ZMod 2)) :
    0 ≤ fdSpecAbs tr ω := by
  unfold fdSpecAbs
  split_ifs <;> positivity

/-- The frequency support of `f_d` is parameterized bijectively by `F × F` via
`(a, ξ) ↦ (ξ, perpChar tr a ξ, Pi.single a 1)`. -/
def fdSpecMap (tr : F →+ ZMod 2) (p : F × F) :
    F × (tr.ker →+ ZMod 2) × (F → ZMod 2) :=
  (p.2, perpChar tr p.1 p.2, Pi.single p.1 1)

lemma fdSpecMap_injective (tr : F →+ ZMod 2) : Function.Injective (fdSpecMap tr) := by
  rintro ⟨a₁, ξ₁⟩ ⟨a₂, ξ₂⟩ h
  unfold fdSpecMap at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hξ, _, hγ⟩ := h
  have ha : a₁ = a₂ := by
    by_contra hne
    have hval := congr_fun hγ a₁
    simp [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hval
  exact Prod.ext ha hξ

open Classical in
/-- **Exact Sparsity of `f_d`**: `|supp(f_d̂)| = |F|^2 = 4^d`. -/
theorem fd_sparsity (tr : F →+ ZMod 2) [Fintype (tr.ker →+ ZMod 2)] :
    (Finset.univ.filter (fun ω => fdSpecAbs tr ω ≠ 0)).card = (Fintype.card F) ^ 2 := by
  have hpos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hinv_ne : ((Fintype.card F : ℝ)⁻¹) ≠ 0 := inv_ne_zero hpos.ne'
  have hset : Finset.univ.filter (fun ω => fdSpecAbs tr ω ≠ 0) =
      Finset.univ.image (fdSpecMap tr) := by
    ext ⟨ξ, η, γ⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hne
      unfold fdSpecAbs at hne
      split_ifs at hne with hex
      · obtain ⟨a, rfl, hperp⟩ := hex
        rw [inPerp_iff_eq_perpChar] at hperp
        exact ⟨(a, ξ), by unfold fdSpecMap; rw [← hperp]⟩
      · exact absurd rfl hne
    · rintro ⟨⟨a, ξ'⟩, hEq⟩
      unfold fdSpecMap at hEq
      simp only [Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl, rfl⟩ := hEq
      unfold fdSpecAbs
      have hex : ∃ a' : F, (Pi.single a (1 : ZMod 2) : F → ZMod 2) = Pi.single a' 1 ∧
          inPerp tr ξ' (perpChar tr a ξ') a' :=
        ⟨a, rfl, (inPerp_iff_eq_perpChar tr ξ' (perpChar tr a ξ') a).mpr rfl⟩
      rw [if_pos hex]
      exact hinv_ne
  rw [hset, Finset.card_image_of_injective _ (fdSpecMap_injective tr), Finset.card_univ,
      Fintype.card_prod, sq]

open Classical in
/-- **Exact Spectral `L₁` Norm of `f_d`**: `‖f_d̂‖₁ = |F| = 2^d = √s`. -/
theorem fd_l1_norm (tr : F →+ ZMod 2) [Fintype (tr.ker →+ ZMod 2)] :
    ∑ ω : F × (tr.ker →+ ZMod 2) × (F → ZMod 2), fdSpecAbs tr ω =
      (Fintype.card F : ℝ) := by
  have hpos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [← Finset.sum_filter_ne_zero]
  have hconst : ∀ ω ∈ Finset.univ.filter (fun ω => fdSpecAbs tr ω ≠ 0),
      fdSpecAbs tr ω = (Fintype.card F : ℝ)⁻¹ := by
    intro ω hω
    have hne := (Finset.mem_filter.mp hω).2
    unfold fdSpecAbs at hne ⊢
    split_ifs at hne ⊢ with hex
    · rfl
    · exact absurd rfl hne
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, fd_sparsity tr]
  push_cast
  field_simp [hpos.ne']

open Classical in
/-- **End-to-End Single-Step Hyperplane `L₁`-Drop Refutation Theorem**:
For EVERY nonzero frequency `α = (α_ξ, α_η, α_γ) ≠ 0`, the ordered collision sum
`∑_ω min |f_d̂(ω)| |f_d̂(ω + α)| ≤ 2`, so the exact hyperplane `L₁` drop satisfies
`Δ_{f_d}(α) = (1/2) ∑_ω min |f_d̂(ω)| |f_d̂(ω + α)| ≤ 1`
(an `O(1 / √s)` relative drop despite `codim_min(f_d) = d + 1 = O(log s)`). -/
theorem fd_hyperplane_l1_drop_le_one (tr : F →+ ZMod 2) [Fintype (tr.ker →+ ZMod 2)]
    (hnondeg : ∀ x : F, (∀ v : F, tr v = 0 → tr (x * v) = 0) ↔ x = 0 ∨ x = 1)
    (α : F × (tr.ker →+ ZMod 2) × (F → ZMod 2)) (hα : α ≠ 0) :
    (∑ ω : F × (tr.ker →+ ZMod 2) × (F → ZMod 2),
      min (fdSpecAbs tr ω) (fdSpecAbs tr (ω + α))) / 2 ≤ 1 := by
  have hcard_ge : (2 : ℕ) ≤ Fintype.card F := Fintype.one_lt_card
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hinv_pos : (0 : ℝ) < (Fintype.card F : ℝ)⁻¹ := inv_pos.mpr hFpos
  -- Bound the sum by `(number of colliding pairs (a, ξ) ∈ F × F) * |F|⁻¹`
  set Coll := Finset.univ.filter (fun p : F × F =>
    fdSpecAbs tr (fdSpecMap tr p + α) ≠ 0)
  have hsum_le : ∑ ω : F × (tr.ker →+ ZMod 2) × (F → ZMod 2),
      min (fdSpecAbs tr ω) (fdSpecAbs tr (ω + α)) ≤
      (Coll.card : ℝ) * (Fintype.card F : ℝ)⁻¹ := by
    have hsupp : ∀ ω, min (fdSpecAbs tr ω) (fdSpecAbs tr (ω + α)) ≠ 0 →
        ω ∈ Finset.univ.image (fdSpecMap tr) := by
      intro ω hne
      have h1 : fdSpecAbs tr ω ≠ 0 := by
        intro h0; rw [h0, min_eq_left (fdSpecAbs_nonneg tr _)] at hne; exact hne rfl
      -- Same image characterization as in `fd_sparsity`
      rcases ω with ⟨ξ, η, γ⟩
      unfold fdSpecAbs at h1
      split_ifs at h1 with hex
      · obtain ⟨a, rfl, hperp⟩ := hex
        rw [inPerp_iff_eq_perpChar] at hperp
        exact Finset.mem_image.mpr ⟨(a, ξ), Finset.mem_univ _, by unfold fdSpecMap; rw [← hperp]⟩
      · exact absurd rfl h1
    rw [← Finset.sum_filter_ne_zero]
    have hsub : Finset.univ.filter (fun ω => min (fdSpecAbs tr ω) (fdSpecAbs tr (ω + α)) ≠ 0) ⊆
        Coll.image (fdSpecMap tr) := by
      intro ω hω
      have hne := (Finset.mem_filter.mp hω).2
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp (hsupp ω hne)
      refine Finset.mem_image.mpr ⟨p, ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro h0
      rw [h0, min_eq_right (fdSpecAbs_nonneg tr _)] at hne
      exact hne rfl
    calc ∑ ω ∈ Finset.univ.filter (fun ω => min (fdSpecAbs tr ω) (fdSpecAbs tr (ω + α)) ≠ 0),
          min (fdSpecAbs tr ω) (fdSpecAbs tr (ω + α))
        ≤ ∑ ω ∈ Coll.image (fdSpecMap tr), min (fdSpecAbs tr ω) (fdSpecAbs tr (ω + α)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun ω _ _ => le_min (fdSpecAbs_nonneg tr _) (fdSpecAbs_nonneg tr _))
      _ ≤ ∑ _ω ∈ Coll.image (fdSpecMap tr), (Fintype.card F : ℝ)⁻¹ := by
          refine Finset.sum_le_sum (fun ω _ => ?_)
          exact le_trans (min_le_left _ _) (by unfold fdSpecAbs; split_ifs <;> linarith)
      _ = ((Coll.image (fdSpecMap tr)).card : ℝ) * (Fintype.card F : ℝ)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Coll.card : ℝ) * (Fintype.card F : ℝ)⁻¹ := by
          rw [Finset.card_image_of_injective _ (fdSpecMap_injective tr)]
  -- Now prove `Coll.card ≤ 2 * Fintype.card F`!
  suffices hcoll : Coll.card ≤ 2 * Fintype.card F by
    have hcast : (Coll.card : ℝ) ≤ 2 * (Fintype.card F : ℝ) := by exact_mod_cast hcoll
    have hmul : (Coll.card : ℝ) * (Fintype.card F : ℝ)⁻¹ ≤ 2 := by
      calc (Coll.card : ℝ) * (Fintype.card F : ℝ)⁻¹
          ≤ (2 * (Fintype.card F : ℝ)) * (Fintype.card F : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right hcast hinv_pos.le
        _ = 2 := by field_simp [hFpos.ne']
    linarith
  rcases α with ⟨αξ, αη, αγ⟩
  by_cases hαγ : αγ = 0
  · -- Case 1: `αγ = 0`, so `(αξ, αη) ≠ (0, 0)`.
    subst hαγ
    have hα_ne : αξ ≠ 0 ∨ αη ≠ 0 := by
      by_contra hboth; push_neg at hboth
      exact hα (Prod.ext hboth.1 (Prod.ext hboth.2 rfl))
    -- Every `(a, ξ) ∈ Coll` forces `inPerp tr αξ αη a`!
    have hcoll_perp : ∀ p ∈ Coll, inPerp tr αξ αη p.1 := by
      intro ⟨a, ξ⟩ hp
      have hne := (Finset.mem_filter.mp hp).2
      unfold fdSpecAbs fdSpecMap at hne
      simp only [Prod.mk_add_mk, add_zero] at hne
      split_ifs at hne with hex
      · obtain ⟨b, hγ, hperp⟩ := hex
        have hab : a = b := by
          by_contra hne_ab
          have hval := congr_fun hγ a
          simp [Pi.single_eq_same, Pi.single_eq_of_ne hne_ab] at hval
        subst hab
        intro v
        have hv := hperp v
        change tr ((ξ + αξ) * (a * v.1)) + (tr (ξ * (a * v.1)) + αη v) = 0 at hv
        have hlin : tr ((ξ + αξ) * (a * v.1)) = tr (ξ * (a * v.1)) + tr (αξ * (a * v.1)) := by
          rw [add_mul, map_add]
        rw [hlin] at hv
        have h2 : tr (ξ * (a * v.1)) + tr (ξ * (a * v.1)) = 0 := CharTwo.add_self_eq_zero _
        have : tr (ξ * (a * v.1)) + tr (αξ * (a * v.1)) + (tr (ξ * (a * v.1)) + αη v) =
            (tr (ξ * (a * v.1)) + tr (ξ * (a * v.1))) + (tr (αξ * (a * v.1)) + αη v) := by abel
        rw [this, h2, zero_add] at hv
        exact hv
      · exact absurd rfl hne
    by_cases hαξ : αξ = 0
    · -- `αξ = 0`, so `αη ≠ 0`, hence `Coll = ∅`!
      subst hαξ
      have hαη : αη ≠ 0 := by
        rcases hα_ne with h | h
        · exact absurd rfl h
        · exact h
      have hempty : Coll = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        have hperp := hcoll_perp p hp
        apply hαη
        ext v
        have hv := hperp v
        simp at hv
        exact hv
      rw [hempty]; simp
    · -- `αξ ≠ 0`: by `perp_solution_pair`, at most 2 values of `a` satisfy `inPerp tr αξ αη a`!
      by_cases hex_a : ∃ a₁ : F, inPerp tr αξ αη a₁
      · obtain ⟨a₁, ha₁⟩ := hex_a
        -- Extend `αη` to `F → ZMod 2` by `0` outside `H`
        let ηext : F → ZMod 2 := fun v => if hv : tr v = 0 then αη ⟨v, hv⟩ else 0
        have hsol₁ : ∀ v : F, tr v = 0 → tr (αξ * (a₁ * v)) + ηext v = 0 := by
          intro v hv
          simp only [ηext, dif_pos hv]
          exact ha₁ ⟨v, hv⟩
        have hpair := (perp_solution_pair tr hnondeg αξ hαξ ηext a₁ hsol₁).2
        have hsub : Coll ⊆ ({a₁, a₁ + αξ⁻¹} : Finset F) ×ˢ (Finset.univ : Finset F) := by
          intro ⟨a, ξ⟩ hp
          refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
          have hperp := hcoll_perp (a, ξ) hp
          have hsol : ∀ v : F, tr v = 0 → tr (αξ * (a * v)) + ηext v = 0 := by
            intro v hv
            simp only [ηext, dif_pos hv]
            exact hperp ⟨v, hv⟩
          rcases (hpair a).mp hsol with rfl | rfl <;> simp
        calc Coll.card ≤ (({a₁, a₁ + αξ⁻¹} : Finset F) ×ˢ (Finset.univ : Finset F)).card :=
              Finset.card_le_card hsub
          _ = ({a₁, a₁ + αξ⁻¹} : Finset F).card * Fintype.card F := by
              rw [Finset.card_product, Finset.card_univ]
          _ ≤ 2 * Fintype.card F :=
              Nat.mul_le_mul_right _ (Finset.card_le_two)
      · push_neg at hex_a
        have hempty : Coll = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp
          exact hex_a p.1 (hcoll_perp p hp)
        rw [hempty]; simp
  · -- Case 2: `αγ ≠ 0`.
    -- If `(a, ξ) ∈ Coll`, then `Pi.single a 1 + αγ = Pi.single b 1` for some `b ≠ a`,
    -- which forces `αγ a = 1`, `αγ b = 1`, and `αγ c = 0` for all `c ∉ {a, b}`.
    -- In particular, `|{a | αγ a ≠ 0}| ≤ 2` if `Coll` is nonempty, and for each ordered pair `(a, b)`,
    -- there are at most `2` values of `ξ`, so `Coll.card ≤ 2 * 2 = 4 ≤ 2 * |F|`!
    by_cases hne_coll : Coll.Nonempty
    · obtain ⟨⟨a₀, ξ₀⟩, hp₀⟩ := hne_coll
      have hne₀ := (Finset.mem_filter.mp hp₀).2
      unfold fdSpecAbs fdSpecMap at hne₀
      simp only [Prod.mk_add_mk] at hne₀
      have hex₀ : ∃ b₀ : F, Pi.single a₀ (1 : ZMod 2) + αγ = Pi.single b₀ 1 ∧
          inPerp tr (ξ₀ + αξ) (perpChar tr a₀ ξ₀ + αη) b₀ := by
        split_ifs at hne₀ with hex
        · exact hex
        · exact absurd rfl hne₀
      obtain ⟨b₀, hγ₀, _⟩ := hex₀
      have hab₀ : a₀ ≠ b₀ := by
        rintro rfl
        apply hαγ
        funext c
        have hc := congr_fun hγ₀ c
        simp only [Pi.add_apply] at hc
        exact add_left_cancel (hc.trans (add_zero _).symm)
      -- Every `c ∉ {a₀, b₀}` has `αγ c = 0`
      have hαγ_zero : ∀ c : F, c ≠ a₀ → c ≠ b₀ → αγ c = 0 := by
        intro c hca hcb
        have hc := congr_fun hγ₀ c
        simp only [Pi.add_apply, Pi.single_eq_of_ne hca, Pi.single_eq_of_ne hcb, zero_add] at hc
        exact hc
      -- Every `(a, ξ) ∈ Coll` has `a ∈ {a₀, b₀}` and partner `b = if a = a₀ then b₀ else a₀`
      -- and for each fixed `a ∈ {a₀, b₀}`, at most 2 values of `ξ`!
      have ha_mem : ∀ p ∈ Coll, p.1 = a₀ ∨ p.1 = b₀ := by
        intro ⟨a, ξ⟩ hp
        by_contra hnot
        push_neg at hnot
        have hne := (Finset.mem_filter.mp hp).2
        unfold fdSpecAbs fdSpecMap at hne
        simp only [Prod.mk_add_mk] at hne
        split_ifs at hne with hex
        · obtain ⟨b, hγ, _⟩ := hex
          -- Evaluate `hγ` at `a`, `a₀`, `b₀`: `a` cannot be `b` (else `αγ = 0`), and `αγ a = 0` forces `Pi.single b 1 a = 1`, so `a = b`, contradiction!
          have hval_a := congr_fun hγ a
          simp only [Pi.add_apply, Pi.single_eq_same, hαγ_zero a hnot.1 hnot.2, add_zero] at hval_a
          have hab : a = b := by
            by_contra hne_ab
            rw [Pi.single_eq_of_ne hne_ab] at hval_a
            exact one_ne_zero hval_a
          subst hab
          -- Now `Pi.single a 1 + αγ = Pi.single a 1`, so `αγ = 0`!
          apply hαγ
          funext c
          have hc := congr_fun hγ c
          simp only [Pi.add_apply] at hc
          exact add_left_cancel (hc.trans (add_zero _).symm)
        · exact absurd rfl hne
      -- For fixed `a ∈ {a₀, b₀}`, bound `(Coll.filter (fun p => p.1 = a)).card ≤ 2`
      have hslice_le : ∀ a b : F, a ≠ b →
          (∀ ξ : F, (a, ξ) ∈ Coll → inPerp tr (ξ + αξ) (perpChar tr a ξ + αη) b) →
          (Coll.filter (fun p => p.1 = a)).card ≤ 2 := by
        intro a b hab hperp_ab
        by_cases hex_ξ : ∃ ξ₁ : F, (a, ξ₁) ∈ Coll
        · obtain ⟨ξ₁, hξ₁⟩ := hex_ξ
          have hdiff_ne : a + b ≠ 0 := by
            intro h0
            apply hab
            have := congr_arg (fun z => z + b) h0
            simpa [add_assoc, CharTwo.add_self_eq_zero] using this
          have hξ_sub : (Coll.filter (fun p => p.1 = a)) ⊆
              {(a, ξ₁), (a, ξ₁ + (a + b)⁻¹)} := by
            intro ⟨a', ξ⟩ hp
            have hmem := (Finset.mem_filter.mp hp).1
            have ha' : a' = a := (Finset.mem_filter.mp hp).2
            subst a'
            have h1 := hperp_ab ξ₁ hξ₁
            have h2 := hperp_ab ξ hmem
            -- Subtracting `h1` and `h2` gives `∀ v ∈ H, tr (((ξ + ξ₁) * (a + b)) * v) = 0`
            have htr0 : ∀ v : F, tr v = 0 → tr (((ξ + ξ₁) * (a + b)) * v) = 0 := by
              intro v hv
              have hv1 := h1 ⟨v, hv⟩
              have hv2 := h2 ⟨v, hv⟩
              change tr ((ξ₁ + αξ) * (b * v)) + (tr (ξ₁ * (a * v)) + αη ⟨v, hv⟩) = 0 at hv1
              change tr ((ξ + αξ) * (b * v)) + (tr (ξ * (a * v)) + αη ⟨v, hv⟩) = 0 at hv2
              have hsum := congr_arg₂ (· + ·) hv1 hv2
              simp only [add_zero] at hsum
              -- Cancel `αη ⟨v, hv⟩` and `αξ * (b * v)` in `ZMod 2`
              have hlin : tr (((ξ + ξ₁) * (a + b)) * v) =
                  (tr ((ξ₁ + αξ) * (b * v)) + (tr (ξ₁ * (a * v)) + αη ⟨v, hv⟩)) +
                  (tr ((ξ + αξ) * (b * v)) + (tr (ξ * (a * v)) + αη ⟨v, hv⟩)) := by
                have hcancel_η : αη ⟨v, hv⟩ + αη ⟨v, hv⟩ = 0 := CharTwo.add_self_eq_zero _
                have hcancel_α : tr (αξ * (b * v)) + tr (αξ * (b * v)) = 0 := CharTwo.add_self_eq_zero _
                have h1' : tr ((ξ₁ + αξ) * (b * v)) = tr (ξ₁ * (b * v)) + tr (αξ * (b * v)) := by
                  rw [add_mul, map_add]
                have h2' : tr ((ξ + αξ) * (b * v)) = tr (ξ * (b * v)) + tr (αξ * (b * v)) := by
                  rw [add_mul, map_add]
                have h3' : tr (((ξ + ξ₁) * (a + b)) * v) =
                    tr (ξ * (a * v)) + tr (ξ * (b * v)) + tr (ξ₁ * (a * v)) + tr (ξ₁ * (b * v)) := by
                  have halg : ((ξ + ξ₁) * (a + b)) * v =
                      ξ * (a * v) + ξ * (b * v) + ξ₁ * (a * v) + ξ₁ * (b * v) := by ring
                  rw [halg, map_add, map_add, map_add]
                rw [h1', h2', h3']
                have : (tr (ξ₁ * (b * v)) + tr (αξ * (b * v)) + (tr (ξ₁ * (a * v)) + αη ⟨v, hv⟩)) +
                    (tr (ξ * (b * v)) + tr (αξ * (b * v)) + (tr (ξ * (a * v)) + αη ⟨v, hv⟩)) =
                    (tr (ξ * (a * v)) + tr (ξ * (b * v)) + tr (ξ₁ * (a * v)) + tr (ξ₁ * (b * v))) +
                    (tr (αξ * (b * v)) + tr (αξ * (b * v))) + (αη ⟨v, hv⟩ + αη ⟨v, hv⟩) := by abel
                rw [this, hcancel_α, hcancel_η, add_zero, add_zero]
              rw [hlin, hsum]
            rcases (hnondeg ((ξ + ξ₁) * (a + b))).mp htr0 with h0 | h1'
            · have hξeq : ξ + ξ₁ = 0 := (mul_eq_zero.mp h0).resolve_right hdiff_ne
              have : ξ = ξ₁ := by
                have h1'' : (ξ + ξ₁) + ξ₁ = ξ := by
                  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
                rw [← h1'', hξeq, zero_add]
              subst this; simp
            · have hξeq : ξ + ξ₁ = (a + b)⁻¹ := by
                have hmul : ((ξ + ξ₁) * (a + b)) * (a + b)⁻¹ = ξ + ξ₁ := by
                  rw [mul_assoc, mul_inv_cancel₀ hdiff_ne, mul_one]
                rw [← hmul, h1', one_mul]
              have : ξ = ξ₁ + (a + b)⁻¹ := by
                have h1'' : ξ₁ + (ξ + ξ₁) = ξ := by
                  rw [add_comm ξ ξ₁, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
                rw [← h1'', hξeq]
              subst this; simp
          exact le_trans (Finset.card_le_card hξ_sub) Finset.card_le_two
        · push_neg at hex_ξ
          have hempty : Coll.filter (fun p => p.1 = a) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro ⟨a', ξ⟩ hp
            have ha' : a' = a := (Finset.mem_filter.mp hp).2
            subst ha'
            exact hex_ξ ξ (Finset.mem_filter.mp hp).1
          rw [hempty]; simp
      -- Verify partner for `a₀` is `b₀` and partner for `b₀` is `a₀`
      have hpartner : ∀ a b : F, a ≠ b →
          (Pi.single a (1 : ZMod 2) + αγ = Pi.single b 1) →
          ∀ ξ : F, (a, ξ) ∈ Coll → inPerp tr (ξ + αξ) (perpChar tr a ξ + αη) b := by
        intro a b _ hγab ξ hmem
        have hne := (Finset.mem_filter.mp hmem).2
        unfold fdSpecAbs fdSpecMap at hne
        simp only [Prod.mk_add_mk] at hne
        split_ifs at hne with hex
        · obtain ⟨b', hγ', hperp'⟩ := hex
          have hbb' : b' = b := by
            by_contra hne_bb
            have hval := congr_fun (hγ'.symm.trans hγab) b'
            simp [Pi.single_eq_same, Pi.single_eq_of_ne hne_bb] at hval
          rwa [hbb'] at hperp'
        · exact absurd rfl hne
      have hγ₀_symm : Pi.single b₀ (1 : ZMod 2) + αγ = Pi.single a₀ 1 := by
        funext c
        have hc := congr_fun hγ₀ c
        simp only [Pi.add_apply] at hc ⊢
        rw [← hc, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      have hcard_split : Coll.card ≤
          (Coll.filter (fun p => p.1 = a₀)).card + (Coll.filter (fun p => p.1 = b₀)).card := by
        have hsub : Coll ⊆ Coll.filter (fun p => p.1 = a₀) ∪ Coll.filter (fun p => p.1 = b₀) := by
          intro p hp
          rcases ha_mem p hp with h | h
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩)
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have h1 := hslice_le a₀ b₀ hab₀ (hpartner a₀ b₀ hab₀ hγ₀)
      have h2 := hslice_le b₀ a₀ hab₀.symm (hpartner b₀ a₀ hab₀.symm hγ₀_symm)
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne_coll
      rw [hne_coll]; simp

/-!
## Exact Walsh–Fourier Transform Bridge for `f_d`

We define the true Walsh–Fourier transform `fdHat` directly as the normalized correlation sum
over `F × tr.ker × (F → ZMod 2)`, prove `|fdHat tr lam ω| = fdSpecAbs tr ω` for every frequency
`ω`, and deduce the true Walsh-domain hyperplane `L₁`-drop refutation theorem.
-/

lemma sum_zmodSign_addMonoidHom {G : Type*} [AddCommGroup G] [Fintype G]
    (χ : G →+ ZMod 2) :
    (∑ g : G, zmodSign (χ g)) = if ∀ g, χ g = 0 then (Fintype.card G : ℝ) else 0 := by
  split_ifs with hzero
  · have h1 : ∀ g : G, zmodSign (χ g) = 1 := fun g => by rw [hzero g]; rfl
    simp [h1]
  · push_neg at hzero
    obtain ⟨g₀, hg₀⟩ := hzero
    have hg₀1 : χ g₀ = 1 := by
      rcases zmod2_eq_zero_or_one (χ g₀) with h | h
      · exact absurd h hg₀
      · exact h
    have hshift : (∑ g : G, zmodSign (χ (g + g₀))) = ∑ g : G, zmodSign (χ g) :=
      Fintype.sum_equiv (Equiv.addRight g₀) _ _ (fun _ => rfl)
    have hneg : (∑ g : G, zmodSign (χ (g + g₀))) = -(∑ g : G, zmodSign (χ g)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro g _
      rw [map_add, hg₀1, zmodSign_add]
      have h1 : zmodSign (1 : ZMod 2) = -1 := by
        have h10 : (1 : ZMod 2) ≠ 0 := one_ne_zero
        simp [zmodSign, h10]
      rw [h1]; ring
    linarith

/-- Exact Walsh–Fourier coefficient of `f_d` at frequency `ω = (ξ, η, γ)`:
`f_d̂(ξ, η, γ) = (|F| * |H| * |F → ZMod 2|)⁻¹ * ∑_{u, v, y} fd(u, v, y) * (-1)^(tr(ξ u) + η v + ∑_b γ b * y b)`. -/
noncomputable def fdHat (tr : F →+ ZMod 2) (lam : F)
    (ω : F × (tr.ker →+ ZMod 2) × (F → ZMod 2)) : ℝ :=
  ((Fintype.card F * Fintype.card tr.ker * Fintype.card (F → ZMod 2) : ℕ) : ℝ)⁻¹ *
    ∑ u : F, ∑ v : tr.ker, ∑ y : F → ZMod 2,
      fd tr lam u v y * zmodSign (tr (ω.1 * u) + ω.2.1 v + ∑ b : F, ω.2.2 b * y b)

open Classical in
/-- **Walsh–Fourier Bridge Theorem**: for every frequency `ω = (ξ, η, γ)`,
`|fdHat tr lam ω| = fdSpecAbs tr ω`. -/
theorem abs_fdHat_eq_fdSpecAbs (tr : F →+ ZMod 2) (lam : F) (hlam : tr lam = 1)
    (ω : F × (tr.ker →+ ZMod 2) × (F → ZMod 2)) :
    |fdHat tr lam ω| = fdSpecAbs tr ω := by
  rcases ω with ⟨ξ, η, γ⟩
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hHpos : (0 : ℝ) < (Fintype.card tr.ker : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hYpos : (0 : ℝ) < (Fintype.card (F → ZMod 2) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Swap `u` and `v`, then reindex `u = a * (v + lam)` for each `v ∈ tr.ker`
  have hsum_reindex :
      (∑ u : F, ∑ v : tr.ker, ∑ y : F → ZMod 2,
        fd tr lam u v y * zmodSign (tr (ξ * u) + η v + ∑ b : F, γ b * y b)) =
      ∑ a : F, (∑ v : tr.ker, zmodSign (tr (ξ * (a * lam))) * zmodSign (tr (ξ * (a * v.1)) + η v)) *
        (∑ y : F → ZMod 2, zmodSign (y a + ∑ b : F, γ b * y b)) := by
    rw [Finset.sum_comm]
    have hinner : ∀ v : tr.ker,
        (∑ u : F, ∑ y : F → ZMod 2,
          fd tr lam u v y * zmodSign (tr (ξ * u) + η v + ∑ b : F, γ b * y b)) =
        ∑ a : F, (zmodSign (tr (ξ * (a * lam))) * zmodSign (tr (ξ * (a * v.1)) + η v)) *
          (∑ y : F → ZMod 2, zmodSign (y a + ∑ b : F, γ b * y b)) := by
      intro v
      have hne : v.1 + lam ≠ 0 := v_add_lam_ne_zero tr lam v.1 hlam v.2
      let e : F ≃ F := Equiv.mulRight₀ (v.1 + lam) hne
      rw [← Fintype.sum_equiv e
        (fun a => ∑ y : F → ZMod 2,
          fd tr lam (e a) v y * zmodSign (tr (ξ * e a) + η v + ∑ b : F, γ b * y b))
        (fun u => ∑ y : F → ZMod 2,
          fd tr lam u v y * zmodSign (tr (ξ * u) + η v + ∑ b : F, γ b * y b))
        (fun _ => rfl)]
      refine Finset.sum_congr rfl ?_
      intro a _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro y _
      have he : e a = a * (v.1 + lam) := rfl
      have hfd : fd tr lam (e a) v y = zmodSign (y a) := by
        unfold fd
        rw [he, mul_assoc, mul_inv_cancel₀ hne, mul_one]
      rw [hfd, he, mul_add, mul_add, map_add]
      rw [← zmodSign_add, ← zmodSign_add, ← zmodSign_add]
      congr 1
      ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [Finset.sum_mul]
  -- Evaluate the `y`-sum via `sum_zmodSign_addMonoidHom`
  have hysum : ∀ a : F,
      (∑ y : F → ZMod 2, zmodSign (y a + ∑ b : F, γ b * y b)) =
      if γ = Pi.single a 1 then (Fintype.card (F → ZMod 2) : ℝ) else 0 := by
    intro a
    let χy : (F → ZMod 2) →+ ZMod 2 :=
      { toFun := fun y => y a + ∑ b : F, γ b * y b
        map_zero' := by simp
        map_add' := fun y₁ y₂ => by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          ring }
    have h := sum_zmodSign_addMonoidHom χy
    have hiff : (∀ y : F → ZMod 2, χy y = 0) ↔ γ = Pi.single a 1 := by
      constructor
      · intro hall
        funext b
        have hb := hall (Pi.single b 1)
        dsimp [χy] at hb
        have hsum_single : (∑ c : F, γ c * (Pi.single b (1 : ZMod 2) : F → ZMod 2) c) = γ b := by
          rw [Finset.sum_eq_single b]
          · simp [Pi.single_eq_same]
          · intro c _ hcb; simp [Pi.single_eq_of_ne hcb]
          · intro h; exact absurd (Finset.mem_univ b) h
        rw [hsum_single] at hb
        have h2 : (Pi.single b (1 : ZMod 2) : F → ZMod 2) a + γ b = 0 := hb
        have hsym : (Pi.single b (1 : ZMod 2) : F → ZMod 2) a = (Pi.single a (1 : ZMod 2) : F → ZMod 2) b := by
          by_cases hba : b = a
          · subst hba; simp [Pi.single_eq_same]
          · simp [Pi.single_eq_of_ne (Ne.symm hba), Pi.single_eq_of_ne hba]
        rw [hsym] at h2
        have hself := CharTwo.add_self_eq_zero ((Pi.single a (1 : ZMod 2) : F → ZMod 2) b)
        exact add_left_cancel (h2.trans hself.symm)
      · rintro rfl y
        dsimp [χy]
        have hsum_a : (∑ b : F, (Pi.single a (1 : ZMod 2) : F → ZMod 2) b * y b) = y a := by
          rw [Finset.sum_eq_single a]
          · simp [Pi.single_eq_same]
          · intro b _ hba; simp [Pi.single_eq_of_ne hba]
          · intro h; exact absurd (Finset.mem_univ a) h
        rw [hsum_a]
        exact CharTwo.add_self_eq_zero (y a)
    by_cases hγa : γ = Pi.single a 1
    · rw [if_pos hγa]
      rw [if_pos (hiff.mpr hγa)] at h
      exact h
    · rw [if_neg hγa]
      rw [if_neg (fun hall => hγa (hiff.mp hall))] at h
      exact h
  -- Evaluate the `v`-sum via `sum_zmodSign_addMonoidHom`
  have hvsum : ∀ a : F,
      (∑ v : tr.ker, zmodSign (tr (ξ * (a * lam))) * zmodSign (tr (ξ * (a * v.1)) + η v)) =
      zmodSign (tr (ξ * (a * lam))) * (if inPerp tr ξ η a then (Fintype.card tr.ker : ℝ) else 0) := by
    intro a
    rw [← Finset.mul_sum]
    congr 1
    let χv : tr.ker →+ ZMod 2 :=
      { toFun := fun v => tr (ξ * (a * v.1)) + η v
        map_zero' := by simp
        map_add' := fun v₁ v₂ => by
          change tr (ξ * (a * (v₁.1 + v₂.1))) + η (v₁ + v₂) =
            (tr (ξ * (a * v₁.1)) + η v₁) + (tr (ξ * (a * v₂.1)) + η v₂)
          rw [mul_add, mul_add, map_add, map_add]; ring }
    simpa [χv, inPerp] using sum_zmodSign_addMonoidHom χv
  -- Combine into `fdHat` and take absolute values
  unfold fdHat fdSpecAbs
  rw [hsum_reindex]
  simp_rw [hysum, hvsum]
  by_cases hex : ∃ a : F, γ = Pi.single a 1 ∧ inPerp tr ξ η a
  · rw [if_pos hex]
    obtain ⟨a₀, hγ₀, hperp₀⟩ := hex
    have hsum_single :
        (∑ a : F,
          zmodSign (tr (ξ * (a * lam))) *
            (if inPerp tr ξ η a then (Fintype.card tr.ker : ℝ) else 0) *
            (if γ = Pi.single a 1 then (Fintype.card (F → ZMod 2) : ℝ) else 0)) =
        zmodSign (tr (ξ * (a₀ * lam))) * (Fintype.card tr.ker : ℝ) *
          (Fintype.card (F → ZMod 2) : ℝ) := by
      rw [Finset.sum_eq_single a₀]
      · simp [hγ₀, hperp₀]
      · intro a _ ha
        have hne : γ ≠ Pi.single a 1 := by
          intro hEq
          have hval := congr_fun (hγ₀.symm.trans hEq) a₀
          simp [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm ha)] at hval
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ a₀) h
    rw [hsum_single, abs_mul, abs_of_nonneg (by positivity), abs_mul, abs_mul, abs_zmodSign,
        abs_of_nonneg hHpos.le, abs_of_nonneg hYpos.le]
    push_cast
    field_simp [hFpos.ne', hHpos.ne', hYpos.ne']
  · rw [if_neg hex]
    have hzero :
        (∑ a : F,
          zmodSign (tr (ξ * (a * lam))) *
            (if inPerp tr ξ η a then (Fintype.card tr.ker : ℝ) else 0) *
            (if γ = Pi.single a 1 then (Fintype.card (F → ZMod 2) : ℝ) else 0)) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro a _
      by_cases hγa : γ = Pi.single a 1
      · have hnp : ¬ inPerp tr ξ η a := fun hp => hex ⟨a, hγa, hp⟩
        simp [hγa, hnp]
      · simp [hγa]
    rw [hzero, mul_zero, abs_zero]

open Classical in
/-- **True Walsh-Domain Single-Step Hyperplane `L₁`-Drop Refutation Theorem**:
Directly on the true Walsh–Fourier coefficients `fdHat` of `f_d`,
`Δ_{f_d}(α) = (1/2) ∑_ω min |fdHat(ω)| |fdHat(ω + α)| ≤ 1` for every `α ≠ 0`. -/
theorem fd_walsh_hyperplane_l1_drop_le_one (tr : F →+ ZMod 2) (lam : F) (hlam : tr lam = 1)
    [Fintype (tr.ker →+ ZMod 2)]
    (hnondeg : ∀ x : F, (∀ v : F, tr v = 0 → tr (x * v) = 0) ↔ x = 0 ∨ x = 1)
    (α : F × (tr.ker →+ ZMod 2) × (F → ZMod 2)) (hα : α ≠ 0) :
    (∑ ω : F × (tr.ker →+ ZMod 2) × (F → ZMod 2),
      min |fdHat tr lam ω| |fdHat tr lam (ω + α)|) / 2 ≤ 1 := by
  simp_rw [abs_fdHat_eq_fdSpecAbs tr lam hlam]
  exact fd_hyperplane_l1_drop_le_one tr hnondeg α hα

end EndToEndCounterexample

end XorLogrankPartition
