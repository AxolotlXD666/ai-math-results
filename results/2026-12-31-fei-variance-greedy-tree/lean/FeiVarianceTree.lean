module

public import Mathlib

@[expose] public section

/-!
# Variance-Normalized Decision-Tree Bounds for the Fourier Entropy–Influence Conjecture

This module formally verifies the core analytic and combinatorial inequalities behind
the variance-normalized decision-tree FEI bounds:
1. `js_influence_phi_nonneg`: 5-line pure-calculus proof of the exact sharp constant
   `C_JS = 2 / ln 2` in `JS(f_0^2 || f_1^2) <= (2 / ln 2) * Inf_i(f)`.
2. `binary_entropy_nat_le`: `-(u * ln u + (1 - u) * ln (1 - u)) <= u * (1 - ln u)` for `u ∈ (0, 1)`.
3. `hereditary_max_inf_fei_step`: if `0 < I < V <= M * I`, then
   `(2 + 2 / ln 2) * I + V * h_2(I / V) <= (log_2 M + 2 + 3 / ln 2) * I`.
4. `certificate_abel_weight_bound`: for all `w >= 1` and `1 <= m <= w`, the Abel-summation
   certificate weight satisfies `sum_{k < m} C(w, k) <= (2^w - 1) * C(w - 1, m - 1)`,
   the exact sharp inequality attaining equality on `AND_w`.
-/

namespace FeiVarianceTree

open Real Finset

/-- Auxiliary function `φ(t) = (1-t)^2/2 - (1/2) ln(2/(1+t^2)) - (t^2/2) ln(2 t^2/(1+t^2))`
governing the exact sharp JS-to-influence constant `C_JS = 2 / ln 2`. -/
noncomputable def jsPhi (t : ℝ) : ℝ :=
  (1 - t) ^ 2 / 2 - (1 / 2) * Real.log (2 / (1 + t ^ 2)) -
    (t ^ 2 / 2) * Real.log (2 * t ^ 2 / (1 + t ^ 2))

/-- First derivative of `jsPhi` on `(0, ∞)`. -/
noncomputable def jsPhiDeriv (t : ℝ) : ℝ :=
  -(1 - t) - t * Real.log (2 * t ^ 2 / (1 + t ^ 2))

lemma jsPhi_one : jsPhi 1 = 0 := by
  unfold jsPhi
  norm_num

lemma jsPhiDeriv_one : jsPhiDeriv 1 = 0 := by
  unfold jsPhiDeriv
  norm_num

lemma hasDerivAt_jsPhi {t : ℝ} (ht : 0 < t) :
    HasDerivAt jsPhi (jsPhiDeriv t) t := by
  unfold jsPhi jsPhiDeriv
  have hden : 0 < 1 + t ^ 2 := by positivity
  have hden_ne : (1 + t ^ 2 : ℝ) ≠ 0 := ne_of_gt hden
  have h2t2 : (2 * t ^ 2 : ℝ) ≠ 0 := by positivity
  have hfrac1 : (2 / (1 + t ^ 2) : ℝ) ≠ 0 := div_ne_zero two_ne_zero hden_ne
  have hfrac2 : (2 * t ^ 2 / (1 + t ^ 2) : ℝ) ≠ 0 := div_ne_zero h2t2 hden_ne
  have hid : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id' t
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
    convert hid.pow 2 using 1
    ring
  have hden' : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
    convert (hasDerivAt_const t (1 : ℝ)).add hsq using 1
    ring
  have h1 : HasDerivAt (fun x : ℝ => (1 - x) ^ 2 / 2) (-(1 - t)) t := by
    have ha : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub hid using 1
      ring
    have hb := (ha.pow 2).div_const 2
    convert hb using 1
    ring
  have h2 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.log (2 / (1 + x ^ 2)))
      (-t / (1 + t ^ 2)) t := by
    have hq : HasDerivAt (fun x : ℝ => (2 : ℝ) / (1 + x ^ 2))
        (-2 * (2 * t) / (1 + t ^ 2) ^ 2) t := by
      convert (hasDerivAt_const t (2 : ℝ)).div hden' hden_ne using 1
      ring
    have hc := (hq.log hfrac1).const_mul (1 / 2 : ℝ)
    convert hc using 1
    field_simp [hden_ne]
  have h3 : HasDerivAt (fun x : ℝ => (x ^ 2 / 2) * Real.log (2 * x ^ 2 / (1 + x ^ 2)))
      (t * Real.log (2 * t ^ 2 / (1 + t ^ 2)) + t / (1 + t ^ 2)) t := by
    have ha : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
      have := hsq.div_const 2
      convert this using 1
      ring
    have hnum : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (4 * t) t := by
      have := hsq.const_mul 2
      convert this using 1
      ring
    have hq : HasDerivAt (fun x : ℝ => 2 * x ^ 2 / (1 + x ^ 2))
        ((4 * t * (1 + t ^ 2) - 2 * t ^ 2 * (2 * t)) / (1 + t ^ 2) ^ 2) t :=
      hnum.div hden' hden_ne
    have hprod := ha.mul (hq.log hfrac2)
    convert hprod using 1
    field_simp [hden_ne, ht.ne']
    ring
  have hsub := (h1.sub h2).sub h3
  convert hsub using 1
  ring

lemma hasDerivAt_jsPhiDeriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt jsPhiDeriv (-Real.log (2 * t ^ 2 / (1 + t ^ 2)) - (1 - 2 * t ^ 2 / (1 + t ^ 2))) t := by
  unfold jsPhiDeriv
  have hden : 0 < 1 + t ^ 2 := by positivity
  have hden_ne : (1 + t ^ 2 : ℝ) ≠ 0 := ne_of_gt hden
  have h2t2 : (2 * t ^ 2 : ℝ) ≠ 0 := by positivity
  have hfrac2 : (2 * t ^ 2 / (1 + t ^ 2) : ℝ) ≠ 0 := div_ne_zero h2t2 hden_ne
  have hid : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id' t
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
    convert hid.pow 2 using 1
    ring
  have hden' : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
    convert (hasDerivAt_const t (1 : ℝ)).add hsq using 1
    ring
  have h1 : HasDerivAt (fun x : ℝ => -(1 - x)) 1 t := by
    have := ((hasDerivAt_const t (1 : ℝ)).sub hid).neg
    convert this using 1
    ring
  have hnum : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (4 * t) t := by
    have := hsq.const_mul 2
    convert this using 1
    ring
  have hq : HasDerivAt (fun x : ℝ => 2 * x ^ 2 / (1 + x ^ 2))
      ((4 * t * (1 + t ^ 2) - 2 * t ^ 2 * (2 * t)) / (1 + t ^ 2) ^ 2) t :=
    hnum.div hden' hden_ne
  have hprod := hid.mul (hq.log hfrac2)
  have hsub := h1.sub hprod
  convert hsub using 1
  field_simp [hden_ne, ht.ne']
  ring

/-- **Core Analytic Theorem (Sharp JS–Influence Constant `C_JS = 2 / ln 2`)**:
For every `t ∈ (0, 1]`, `jsPhi t ≥ 0`, proving the pointwise sharp inequality
`JS(p, q) ≤ (2 / ln 2) * (1 - √(pq))` with equality as `t → 1`. -/
theorem js_influence_phi_nonneg {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    0 ≤ jsPhi t := by
  have hderiv_nonpos : ∀ x ∈ Set.Icc t 1, jsPhiDeriv x ≤ 0 := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le ht0 hx.1
    have hmono : MonotoneOn jsPhiDeriv (Set.Icc x 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc x 1) ?_ ?_ ?_
      · intro y hy
        exact (hasDerivAt_jsPhiDeriv (lt_of_lt_of_le hx0 hy.1)).continuousAt.continuousWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        exact (hasDerivAt_jsPhiDeriv (lt_of_lt_of_le hx0 (le_of_lt hy.1))).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        have hy0 : 0 < y := lt_of_lt_of_le hx0 (le_of_lt hy.1)
        rw [(hasDerivAt_jsPhiDeriv hy0).deriv]
        set u := 2 * y ^ 2 / (1 + y ^ 2)
        have hu0 : 0 < u := by positivity
        have hlog := Real.log_le_sub_one_of_pos hu0
        linarith
    have hle := hmono ⟨le_rfl, hx.2⟩ ⟨hx.2, le_rfl⟩ hx.2
    rwa [jsPhiDeriv_one] at hle
  have hanti : AntitoneOn jsPhi (Set.Icc t 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t 1) ?_ ?_ ?_
    · intro x hx
      exact (hasDerivAt_jsPhi (lt_of_lt_of_le ht0 hx.1)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_jsPhi (lt_of_lt_of_le ht0 (le_of_lt hx.1))).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := lt_of_lt_of_le ht0 (le_of_lt hx.1)
      rw [(hasDerivAt_jsPhi hx0).deriv]
      exact hderiv_nonpos x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  have hge := hanti ⟨le_rfl, ht1⟩ ⟨ht1, le_rfl⟩ ht1
  rwa [jsPhi_one] at hge

/-- **Binary Entropy Upper Bound (Natural Log Form)**:
For every `u ∈ (0, 1)`, `-(u ln u + (1 - u) ln(1 - u)) ≤ u (1 - ln u)`. -/
theorem binary_entropy_nat_le {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    -(u * Real.log u + (1 - u) * Real.log (1 - u)) ≤ u * (1 - Real.log u) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hlog : Real.log (1 / (1 - u)) ≤ 1 / (1 - u) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos one_pos h1u)
  have hlog' : -Real.log (1 - u) ≤ u / (1 - u) := by
    rw [one_div, Real.log_inv] at hlog
    have hEq : (1 - u)⁻¹ - 1 = u / (1 - u) := by
      field_simp [h1u.ne']
      ring
    linarith
  have hmul : (1 - u) * (-Real.log (1 - u)) ≤ (1 - u) * (u / (1 - u)) :=
    mul_le_mul_of_nonneg_left hlog' h1u.le
  have hcancel : (1 - u) * (u / (1 - u)) = u := by
    field_simp [h1u.ne']
  linarith

/-- **Hereditary Max-Influence Meta-Theorem Algebra Step**:
If `0 < I < V ≤ M * I`, then the variance-normalized FEI bound
`(2 + 2 / ln 2) * I + V * h_2(I / V)` is bounded above by `(log_2 M + 2 + 3 / ln 2) * I`. -/
theorem hereditary_max_inf_fei_step {I V M : ℝ}
    (hI : 0 < I) (hIV : I < V) (hVM : V ≤ M * I) :
    (2 + 2 / Real.log 2) * I +
      V * (-(I / V * Real.log (I / V) + (1 - I / V) * Real.log (1 - I / V)) / Real.log 2)
    ≤ (Real.log M / Real.log 2 + 2 + 3 / Real.log 2) * I := by
  have hV : 0 < V := lt_trans hI hIV
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu0 : 0 < I / V := div_pos hI hV
  have hu1 : I / V < 1 := (div_lt_one hV).mpr hIV
  have hbe := binary_entropy_nat_le hu0 hu1
  have h1 : V * (-(I / V * Real.log (I / V) + (1 - I / V) * Real.log (1 - I / V)) / Real.log 2)
      ≤ V * ((I / V * (1 - Real.log (I / V))) / Real.log 2) := by
    apply mul_le_mul_of_nonneg_left _ hV.le
    exact div_le_div_of_nonneg_right hbe hln2.le
  have hsimp : V * ((I / V * (1 - Real.log (I / V))) / Real.log 2)
      = I * (1 / Real.log 2 + Real.log (V / I) / Real.log 2) := by
    have hinv : -Real.log (I / V) = Real.log (V / I) := by
      rw [← Real.log_inv, inv_div]
    field_simp [hV.ne', hln2.ne']
    linarith [hinv]
  have hlog_le : Real.log (V / I) ≤ Real.log M := by
    apply Real.log_le_log (div_pos hV hI)
    exact (div_le_iff₀ hI).mpr hVM
  have h2 : I * (1 / Real.log 2 + Real.log (V / I) / Real.log 2)
      ≤ I * (1 / Real.log 2 + Real.log M / Real.log 2) := by
    apply mul_le_mul_of_nonneg_left _ hI.le
    have := div_le_div_of_nonneg_right hlog_le hln2.le
    linarith
  have hfinal : (2 + 2 / Real.log 2) * I + I * (1 / Real.log 2 + Real.log M / Real.log 2)
      = (Real.log M / Real.log 2 + 2 + 3 / Real.log 2) * I := by
    ring
  linarith

/-- **Sharp Certificate-Size Abel Summation Weight Bound**:
For all `1 ≤ m ≤ w`,
`∑ k ∈ range m, C(w, k) ≤ (2^w - 1) * C(w - 1, m - 1)`. -/
theorem certificate_abel_weight_bound (w m : ℕ) (_hm1 : 1 ≤ m) (hmw : m ≤ w) :
    ∑ k ∈ range m, Nat.choose w k ≤ (2 ^ w - 1) * Nat.choose (w - 1) (m - 1) := by
  have hchoose_pos : 1 ≤ Nat.choose (w - 1) (m - 1) :=
    Nat.choose_pos (Nat.sub_le_sub_right hmw 1)
  have hsum_le : ∑ k ∈ range m, Nat.choose w k ≤ 2 ^ w - 1 := by
    have hfull : ∑ k ∈ range (w + 1), Nat.choose w k = 2 ^ w := Nat.sum_range_choose w
    have hsplit : ∑ k ∈ range w, Nat.choose w k + Nat.choose w w = 2 ^ w := by
      rw [← Finset.sum_range_succ, hfull]
    have hww : Nat.choose w w = 1 := Nat.choose_self w
    have hlt : ∑ k ∈ range m, Nat.choose w k ≤ ∑ k ∈ range w, Nat.choose w k :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hmw)
    omega
  calc
    ∑ k ∈ range m, Nat.choose w k ≤ 2 ^ w - 1 := hsum_le
    _ = (2 ^ w - 1) * 1 := (mul_one _).symm
    _ ≤ (2 ^ w - 1) * Nat.choose (w - 1) (m - 1) := Nat.mul_le_mul_left _ hchoose_pos

/-!
## End-to-End Boolean Fourier Analysis and Decision-Tree FEI Bounds

We now formalize Boolean functions `f : (Fin n → Bool) → ℝ` (`f x = ±1`), Walsh–Fourier
coefficients `fHat`, coordinate/total influence `Inf`/`totalInf`, variance `Var`, Fourier
entropy `fourierEntropy`, binary entropy `h2`, the exact single-step entropy chain rule,
the sharp JS–influence inequality, the Variance-Normalized Single-Step Lemma, and finally
Theorem 1 (`total_tree_variance_fei_bound`) and Theorem 2 (`hereditary_max_inf_fei_bound`)
by structural induction on `DecisionTree n`.
-/

section EndToEndDecisionTreeFEI

/-- Natural-log binary entropy `h_nat(u) = -(u ln u + (1 - u) ln(1 - u))` (with `0 ln 0 = 0`). -/
noncomputable def hNat (u : ℝ) : ℝ :=
  -(u * Real.log u + (1 - u) * Real.log (1 - u))

/-- Base-2 binary entropy `h_2(u) = h_nat(u) / ln 2`. -/
noncomputable def h2 (u : ℝ) : ℝ :=
  hNat u / Real.log 2

lemma hNat_zero : hNat 0 = 0 := by unfold hNat; simp
lemma hNat_one : hNat 1 = 0 := by unfold hNat; simp
lemma h2_zero : h2 0 = 0 := by unfold h2; simp [hNat_zero]
lemma h2_one : h2 1 = 0 := by unfold h2; simp [hNat_one]

lemma hNat_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 ≤ hNat u := by
  unfold hNat
  have h1 : u * Real.log u ≤ 0 := by
    rcases eq_or_lt_of_le hu0 with rfl | hpos
    · simp
    · exact mul_nonpos_of_nonneg_of_nonpos hu0 (Real.log_nonpos hu0 hu1)
  have h2' : (1 - u) * Real.log (1 - u) ≤ 0 := by
    have h0' : 0 ≤ 1 - u := sub_nonneg.mpr hu1
    have h1' : 1 - u ≤ 1 := by linarith
    rcases eq_or_lt_of_le h0' with h0eq | hpos
    · rw [← h0eq]; simp
    · exact mul_nonpos_of_nonneg_of_nonpos h0' (Real.log_nonpos h0' h1')
  linarith

lemma h2_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 ≤ h2 u :=
  div_nonneg (hNat_nonneg hu0 hu1) (Real.log_pos (by norm_num)).le

lemma concaveOn_hNat : ConcaveOn ℝ (Set.Icc 0 1) hNat := by
  have hconv1 : ConvexOn ℝ (Set.Icc 0 1) (fun x : ℝ => x * Real.log x) :=
    Real.convexOn_mul_log.subset (fun x hx => hx.1) (convex_Icc 0 1)
  have hconv2 : ConvexOn ℝ (Set.Icc 0 1) (fun x : ℝ => (1 - x) * Real.log (1 - x)) := by
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x hx y hy a b ha hb hab
    have hmem : ∀ z ∈ Set.Icc (0 : ℝ) 1, 1 - z ∈ Set.Ici (0 : ℝ) := fun z hz => sub_nonneg.mpr hz.2
    have hcomb : 1 - (a • x + b • y) = a • (1 - x) + b • (1 - y) := by
      simp only [smul_eq_mul]
      nlinarith
    dsimp only
    rw [hcomb]
    exact Real.convexOn_mul_log.2 (hmem x hx) (hmem y hy) ha hb hab
  have hsum : ConvexOn ℝ (Set.Icc 0 1) (fun x : ℝ => x * Real.log x + (1 - x) * Real.log (1 - x)) :=
    hconv1.add hconv2
  have hneg : ConcaveOn ℝ (Set.Icc 0 1) (fun x : ℝ => -(x * Real.log x + (1 - x) * Real.log (1 - x))) :=
    hsum.neg
  exact hneg

lemma concaveOn_h2 : ConcaveOn ℝ (Set.Icc 0 1) h2 := by
  have hln2 : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_pos (by norm_num)).le
  have hsmul := concaveOn_hNat.smul hln2
  convert hsmul using 1
  ext x
  simp [h2, div_eq_inv_mul]

/-- Two-point perspective concavity of `(v, q) ↦ v * h2(q / v)`. -/
lemma perspective_h2_add {v₁ v₂ q₁ q₂ : ℝ}
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (h1 : q₁ ≤ v₁) (h2' : q₂ ≤ v₂) :
    v₁ * h2 (q₁ / v₁) + v₂ * h2 (q₂ / v₂) ≤ (v₁ + v₂) * h2 ((q₁ + q₂) / (v₁ + v₂)) := by
  rcases eq_or_lt_of_le hv₁ with rfl | hv₁pos
  · have : q₁ = 0 := le_antisymm h1 hq₁
    subst this; simp
  rcases eq_or_lt_of_le hv₂ with rfl | hv₂pos
  · have : q₂ = 0 := le_antisymm h2' hq₂
    subst this; simp
  have hvpos : 0 < v₁ + v₂ := add_pos hv₁pos hv₂pos
  have hu₁ : q₁ / v₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hq₁ hv₁pos.le, (div_le_one hv₁pos).mpr h1⟩
  have hu₂ : q₂ / v₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hq₂ hv₂pos.le, (div_le_one hv₂pos).mpr h2'⟩
  have ha : 0 ≤ v₁ / (v₁ + v₂) := div_nonneg hv₁pos.le hvpos.le
  have hb : 0 ≤ v₂ / (v₁ + v₂) := div_nonneg hv₂pos.le hvpos.le
  have hab : v₁ / (v₁ + v₂) + v₂ / (v₁ + v₂) = 1 := by field_simp [hvpos.ne']
  have hconc := concaveOn_h2.2 hu₁ hu₂ ha hb hab
  have harg : v₁ / (v₁ + v₂) * (q₁ / v₁) + v₂ / (v₁ + v₂) * (q₂ / v₂) = (q₁ + q₂) / (v₁ + v₂) := by
    field_simp [hv₁pos.ne', hv₂pos.ne', hvpos.ne']
  simp only [smul_eq_mul] at hconc
  rw [harg] at hconc
  have hmul := mul_le_mul_of_nonneg_left hconc hvpos.le
  have hlhs : (v₁ + v₂) * (v₁ / (v₁ + v₂) * h2 (q₁ / v₁) + v₂ / (v₁ + v₂) * h2 (q₂ / v₂))
      = v₁ * h2 (q₁ / v₁) + v₂ * h2 (q₂ / v₂) := by
    field_simp [hvpos.ne']
  linarith

/-- Pointwise JS–influence bound for arbitrary nonnegative `a, b`:
`(a^2 / 2) ln(2 a^2 / (a^2 + b^2)) + (b^2 / 2) ln(2 b^2 / (a^2 + b^2)) ≤ (a - b)^2 / 2`. -/
lemma pointwise_js_le_sq_diff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a ^ 2 / 2) * Real.log (2 * a ^ 2 / (a ^ 2 + b ^ 2)) +
      (b ^ 2 / 2) * Real.log (2 * b ^ 2 / (a ^ 2 + b ^ 2))
    ≤ (a - b) ^ 2 / 2 := by
  suffices h : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → y ≤ x →
      (x ^ 2 / 2) * Real.log (2 * x ^ 2 / (x ^ 2 + y ^ 2)) +
        (y ^ 2 / 2) * Real.log (2 * y ^ 2 / (x ^ 2 + y ^ 2)) ≤ (x - y) ^ 2 / 2 by
    rcases le_total b a with hba | hab
    · exact h a b ha hb hba
    · have := h b a hb ha hab
      have hcomm1 : b ^ 2 + a ^ 2 = a ^ 2 + b ^ 2 := add_comm _ _
      have hcomm2 : (b - a) ^ 2 = (a - b) ^ 2 := by ring
      rw [hcomm1, hcomm2] at this
      linarith
  intro x y hx hy hyx
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · have : y = 0 := le_antisymm hyx hy
    subst this; simp
  rcases eq_or_lt_of_le hy with rfl | hypos
  · simp only [sq, mul_zero, zero_div, zero_mul, add_zero, sub_zero]
    have h1 : 2 * (x * x) / (x * x) = 2 := by
      have : x * x ≠ 0 := mul_ne_zero hxpos.ne' hxpos.ne'
      field_simp [this]
    rw [h1]
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    nlinarith [mul_nonneg hxpos.le hxpos.le]
  set t := y / x
  have ht0 : 0 < t := div_pos hypos hxpos
  have ht1 : t ≤ 1 := (div_le_one hxpos).mpr hyx
  have hphi := js_influence_phi_nonneg ht0 ht1
  unfold jsPhi at hphi
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hxpos
  have hmul := mul_nonneg hx2.le hphi
  have ht_eq : y = t * x := by simp [t, div_mul_cancel₀ _ hxpos.ne']
  have hfrac1 : 2 * x ^ 2 / (x ^ 2 + y ^ 2) = 2 / (1 + t ^ 2) := by
    rw [ht_eq]
    have hden : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp [hx2.ne', hden]
  have hfrac2 : 2 * y ^ 2 / (x ^ 2 + y ^ 2) = 2 * t ^ 2 / (1 + t ^ 2) := by
    rw [ht_eq]
    have hden : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp [hx2.ne', hden]
  have hdiff : (x - y) ^ 2 / 2 = x ^ 2 * ((1 - t) ^ 2 / 2) := by rw [ht_eq]; ring
  have hy2 : y ^ 2 / 2 = x ^ 2 * (t ^ 2 / 2) := by rw [ht_eq]; ring
  rw [hfrac1, hfrac2, hdiff, hy2]
  linarith

/-- Perspective-form monotonicity of `hNat`: for `0 ≤ r`, `0 ≤ a ≤ q`,
`(r + q - a) * hNat ((q - a) / (r + q - a)) ≤ (r + q) * hNat (q / (r + q))`. -/
lemma perspective_hNat_mono {r q a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (haq : a ≤ q) :
    (r + (q - a)) * hNat ((q - a) / (r + (q - a))) ≤ (r + q) * hNat (q / (r + q)) := by
  have hq : 0 ≤ q := le_trans ha haq
  have hqa : 0 ≤ q - a := sub_nonneg.mpr haq
  rcases eq_or_lt_of_le (add_nonneg hr hqa) with h0 | hpos1
  · have hr0 : r = 0 := by linarith
    have hqa0 : q - a = 0 := by linarith
    rw [hr0, hqa0, zero_add, zero_mul]
    rcases eq_or_lt_of_le hq with hq0 | hqpos
    · simp [← hq0]
    · exact mul_nonneg (by linarith) (hNat_nonneg (div_nonneg hq (by linarith)) (by rw [zero_add, div_self hqpos.ne']))
  have hpos2 : 0 < r + q := by linarith
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp only [zero_add]
    have h1 : (q - a) / (q - a) = 1 := div_self (by linarith)
    have hqpos2 : 0 < q := by linarith
    have h2' : q / q = 1 := div_self hqpos2.ne'
    rw [h1, h2', hNat_one]
    simp
  -- Write `(r + y) hNat (y / (r + y)) = (r + y) ln(r + y) - y ln y - r ln r`
  have hexpand : ∀ y : ℝ, 0 ≤ y → 0 < r + y →
      (r + y) * hNat (y / (r + y)) = (r + y) * Real.log (r + y) - y * Real.log y - r * Real.log r := by
    intro y hy hry
    unfold hNat
    have h1m : 1 - y / (r + y) = r / (r + y) := by field_simp [hry.ne']; ring
    rw [h1m, Real.log_div hrpos.ne' hry.ne']
    rcases eq_or_lt_of_le hy with rfl | hypos
    · simp
    · rw [Real.log_div hypos.ne' hry.ne']
      field_simp [hry.ne']
      ring
  rw [hexpand (q - a) hqa hpos1, hexpand q hq hpos2]
  -- Show `g(y) = (r + y) ln(r + y) - y ln y` is monotone on `[0, ∞)` since `g'(y) = ln((r + y)/y) ≥ 0`
  have hmono : ∀ u v : ℝ, 0 ≤ u → u ≤ v →
      (r + u) * Real.log (r + u) - u * Real.log u ≤ (r + v) * Real.log (r + v) - v * Real.log v := by
    intro u v hu huv
    rcases eq_or_lt_of_le huv with rfl | huvlt
    · exact le_rfl
    have hderiv : ∀ y ∈ Set.Ioo u v,
        HasDerivAt (fun x => (r + x) * Real.log (r + x) - x * Real.log x)
          (Real.log (r + y) - Real.log y) y := by
      intro y hy
      have hy0 : 0 < y := lt_of_le_of_lt hu hy.1
      have hry0 : 0 < r + y := add_pos hrpos hy0
      have h1 : HasDerivAt (fun x => r + x) 1 y := by
        convert (hasDerivAt_const y r).add (hasDerivAt_id' y) using 1
        ring
      have ha' : HasDerivAt (fun x => (r + x) * Real.log (r + x)) (Real.log (r + y) + 1) y := by
        convert h1.mul (h1.log hry0.ne') using 1
        field_simp [hry0.ne']
      have hb' : HasDerivAt (fun x => x * Real.log x) (Real.log y + 1) y := by
        convert (hasDerivAt_id' y).mul ((hasDerivAt_id' y).log hy0.ne') using 1
        field_simp [hy0.ne']
      convert ha'.sub hb' using 1
      ring
    have hcont : ContinuousOn (fun x => (r + x) * Real.log (r + x) - x * Real.log x) (Set.Icc u v) := by
      refine ContinuousOn.sub ?_ ?_
      · refine (continuous_const.add continuous_id).continuousOn.mul ?_
        intro x hx
        exact (Real.continuousAt_log (add_pos_of_pos_of_nonneg hrpos (le_trans hu hx.1)).ne').comp_continuousWithinAt
          (continuous_const.add continuous_id).continuousAt.continuousWithinAt
      · exact Real.continuous_mul_log.continuousOn
    have hmonoOn : MonotoneOn (fun x => (r + x) * Real.log (r + x) - x * Real.log x) (Set.Icc u v) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc u v) hcont ?_ ?_
      · intro y hy
        rw [interior_Icc] at hy
        exact (hderiv y hy).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        rw [(hderiv y hy).deriv]
        have hy0 : 0 < y := lt_of_le_of_lt hu hy.1
        have hle := Real.log_le_log hy0 (by linarith : y ≤ r + y)
        linarith
    exact hmonoOn ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
  linarith [hmono (q - a) q hqa (by linarith)]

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

/-- Walsh–Fourier coefficient of a restricted function when `i ∉ S`. -/
lemma fHat_restrict_not_mem {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n) (b : Bool)
    {S : Finset (Fin n)} (hi : i ∉ S) :
    fHat (restrict f i b) S =
      fHat f S + (if b then (-1 : ℝ) else 1) * fHat f (insert i S) := by
  unfold fHat restrict
  rw [← mul_assoc, mul_comm ((if b then (-1 : ℝ) else 1)), mul_assoc, ← mul_add]
  congr 1
  -- Pair each `x` with `Function.update x i (!x i)` by splitting `univ` into `x i = b` and `x i = !b`
  have hchi_upd : ∀ (x : Fin n → Bool) (c : Bool), chi S (Function.update x i c) = chi S x := by
    intro x c
    unfold chi
    refine Finset.prod_congr rfl ?_
    intro j hj
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [Function.update_of_ne hji]
  have hchi_ins : ∀ x : Fin n → Bool,
      chi (insert i S) x = (if x i then (-1 : ℝ) else 1) * chi S x := by
    intro x
    unfold chi
    rw [Finset.prod_insert hi]
  have hsplit_lhs : ∑ x : Fin n → Bool, f (Function.update x i b) * chi S x =
      2 * ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = b), f x * chi S x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n → Bool => x i = b)]
    have h1 : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = b),
        f (Function.update x i b) * chi S x =
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = b), f x * chi S x := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      have hxb : x i = b := (Finset.mem_filter.mp hx).2
      rw [Function.update_eq_self_iff.mpr hxb.symm]
    have h2 : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ¬ x i = b),
        f (Function.update x i b) * chi S x =
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = b), f x * chi S x := by
      refine Finset.sum_nbij (fun x => Function.update x i b) ?_ ?_ ?_ ?_
      · intro x _; simp
      · intro x hx y hy hxy
        have hx' : x i = !b := by
          have := (Finset.mem_filter.mp hx).2
          cases hb : x i <;> cases b <;> simp_all
        have hy' : y i = !b := by
          have := (Finset.mem_filter.mp hy).2
          cases hb : y i <;> cases b <;> simp_all
        funext j
        by_cases hji : j = i
        · subst hji; exact hx'.trans hy'.symm
        · have := congr_fun hxy j
          simpa [Function.update_of_ne hji] using this
      · intro y hy
        refine ⟨Function.update y i (!b), ?_, ?_⟩
        · simp [Finset.mem_filter]
        · have hyb : y i = b := (Finset.mem_filter.mp hy).2
          funext j
          by_cases hji : j = i
          · subst hji; simp [hyb]
          · simp [Function.update_of_ne hji]
      · intro x _; rw [hchi_upd]
    rw [h1, h2, two_mul]
  have hsplit_rhs : ∑ x : Fin n → Bool, f x * chi S x +
      (∑ x : Fin n → Bool, f x * chi (insert i S) x) * (if b then (-1 : ℝ) else 1) =
      2 * ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = b), f x * chi S x := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n → Bool => x i = b)]
    have hA : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = b),
        (f x * chi S x + f x * chi (insert i S) x * (if b then (-1 : ℝ) else 1)) =
        2 * ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = b), f x * chi S x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro x hx
      have hxb : x i = b := (Finset.mem_filter.mp hx).2
      rw [hchi_ins, hxb]
      cases b <;> simp <;> ring
    have hB : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ¬ x i = b),
        (f x * chi S x + f x * chi (insert i S) x * (if b then (-1 : ℝ) else 1)) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro x hx
      have hxb : x i ≠ b := (Finset.mem_filter.mp hx).2
      rw [hchi_ins]
      cases hxi : x i <;> cases b <;> simp_all <;> ring
    rw [hA, hB, add_zero]
  linarith

/-- Walsh–Fourier coefficient of a restricted function vanishes when `i ∈ S`. -/
lemma fHat_restrict_mem {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n) (b : Bool)
    {S : Finset (Fin n)} (hi : i ∈ S) :
    fHat (restrict f i b) S = 0 := by
  unfold fHat restrict
  suffices h : ∑ x : Fin n → Bool, f (Function.update x i b) * chi S x = 0 by
    rw [h, mul_zero]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n → Bool => x i = false)]
  have hpair : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ¬ x i = false),
      f (Function.update x i b) * chi S x =
      -(∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = false),
        f (Function.update x i b) * chi S x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij (fun x => Function.update x i false) ?_ ?_ ?_ ?_
    · intro x _; simp
    · intro x hx y hy hxy
      have hx' : x i = true := by
        have := (Finset.mem_filter.mp hx).2
        cases h : x i <;> simp_all
      have hy' : y i = true := by
        have := (Finset.mem_filter.mp hy).2
        cases h : y i <;> simp_all
      funext j
      by_cases hji : j = i
      · subst hji; exact hx'.trans hy'.symm
      · have := congr_fun hxy j
        simpa [Function.update_of_ne hji] using this
    · intro y hy
      refine ⟨Function.update y i true, ?_, ?_⟩
      · simp [Finset.mem_filter]
      · have hyf : y i = false := (Finset.mem_filter.mp hy).2
        funext j
        by_cases hji : j = i
        · subst hji; simp [hyf]
        · simp [Function.update_of_ne hji]
    · intro x hx
      have hxt : x i = true := by
        have := (Finset.mem_filter.mp hx).2
        cases h : x i <;> simp_all
      have hupd : Function.update (Function.update x i false) i b = Function.update x i b :=
        Function.update_idem _ _ _
      have hchi : chi S (Function.update x i false) = -chi S x := by
        have hS : S = insert i (S.erase i) := (Finset.insert_erase hi).symm
        rw [hS]
        unfold chi
        rw [Finset.prod_insert (Finset.notMem_erase i S),
            Finset.prod_insert (Finset.notMem_erase i S)]
        have hrest : ∏ j ∈ S.erase i, (if Function.update x i false j then (-1 : ℝ) else 1) =
            ∏ j ∈ S.erase i, (if x j then (-1 : ℝ) else 1) := by
          refine Finset.prod_congr rfl ?_
          intro j hj
          simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hrest, Function.update_self, hxt]
        simp
      rw [hupd, hchi]
      ring
  linarith

/-- Bijection between `{S | i ∉ S}` and `{S | i ∈ S}` via `insert i`. -/
lemma sum_mem_eq_sum_not_mem {n : ℕ} (i : Fin n) (g : Finset (Fin n) → ℝ) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), g S =
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S), g (insert i S) := by
  refine (Finset.sum_nbij (fun S => insert i S) ?_ ?_ ?_ ?_).symm
  · intro S _; simp
  · intro S hS T hT hEq
    have hSi : i ∉ S := (Finset.mem_filter.mp hS).2
    have hTi : i ∉ T := (Finset.mem_filter.mp hT).2
    have := congr_arg (fun U => U.erase i) hEq
    simpa [Finset.erase_insert hSi, Finset.erase_insert hTi] using this
  · intro U hU
    have hUi : i ∈ U := (Finset.mem_filter.mp hU).2
    refine ⟨U.erase i, by simp, Finset.insert_erase hUi⟩
  · intro S _; rfl

/-- Exact influence splitting identity:
`totalInf f = Inf f i + (totalInf (restrict f i false) + totalInf (restrict f i true)) / 2`. -/
lemma totalInf_split {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n) :
    totalInf f = Inf f i + (totalInf (restrict f i false) + totalInf (restrict f i true)) / 2 := by
  unfold totalInf
  have hcoord : ∀ j : Fin n,
      (Inf (restrict f i false) j + Inf (restrict f i true) j) / 2 =
        if j = i then 0 else Inf f j := by
    intro j
    by_cases hji : j = i
    · subst hji
      unfold Inf
      have h0 : ∀ b, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S),
          (fHat (restrict f j b) S) ^ 2 = 0 := by
        intro b
        refine Finset.sum_eq_zero ?_
        intro S hS
        rw [fHat_restrict_mem f j b (Finset.mem_filter.mp hS).2, zero_pow two_ne_zero]
      simp [h0]
    · simp only [if_neg hji]
      unfold Inf
      -- Split `{S | j ∈ S}` by whether `i ∈ S`
      have hsplit : ∀ g : Finset (Fin n) → ℝ,
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S), g S =
          ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S ∧ i ∉ S)),
            (g S + g (insert i S)) := by
        intro g
        rw [← Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S)) (fun S => i ∉ S)]
        have hA : (Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S)).filter (fun S => i ∉ S) =
            Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S ∧ i ∉ S) := by
          ext S; simp
        have hB : ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S)).filter (fun S => ¬ i ∉ S), g S =
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S ∧ i ∉ S), g (insert i S) := by
          refine (Finset.sum_nbij (fun S => insert i S) ?_ ?_ ?_ ?_).symm
          · intro S hS
            have hS' := Finset.mem_filter.mp (Finset.mem_coe.mp hS)
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
            exact ⟨Finset.mem_insert_of_mem hS'.2.1, Finset.mem_insert_self i S⟩
          · intro S hS T hT hEq
            have hS' := (Finset.mem_filter.mp (Finset.mem_coe.mp hS)).2
            have hT' := (Finset.mem_filter.mp (Finset.mem_coe.mp hT)).2
            have := congr_arg (fun U => U.erase i) hEq
            simpa [Finset.erase_insert hS'.2, Finset.erase_insert hT'.2] using this
          · intro U hU
            have hU1 := Finset.mem_filter.mp (Finset.mem_coe.mp hU)
            have hU2 := Finset.mem_filter.mp hU1.1
            have hUi : i ∈ U := not_not.mp hU1.2
            refine ⟨U.erase i, ?_, Finset.insert_erase hUi⟩
            simp [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, hji, hU2.2]
          · intro S _; rfl
        rw [hA, hB, ← Finset.sum_add_distrib]
      rw [hsplit (fun S => (fHat (restrict f i false) S) ^ 2),
          hsplit (fun S => (fHat (restrict f i true) S) ^ 2),
          hsplit (fun S => (fHat f S) ^ 2),
          ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl ?_
      intro S hS
      have hiS : i ∉ S := (Finset.mem_filter.mp hS).2.2
      rw [fHat_restrict_mem f i false (Finset.mem_insert_self i S),
          fHat_restrict_mem f i true (Finset.mem_insert_self i S),
          fHat_restrict_not_mem f i false hiS,
          fHat_restrict_not_mem f i true hiS]
      simp only [Bool.false_eq_true, ↓reduceIte]
      ring
  have hsum : (∑ j : Fin n, Inf (restrict f i false) j + ∑ j : Fin n, Inf (restrict f i true) j) / 2 =
      ∑ j : Fin n, (if j = i then 0 else Inf f j) := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl (fun j _ => hcoord j)
  rw [hsum]
  have hadd : ∑ j : Fin n, Inf f j = Inf f i + ∑ j : Fin n, (if j = i then 0 else Inf f j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j = i)]
    have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j = i), (if j = i then 0 else Inf f j) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro j hj
      simp [(Finset.mem_filter.mp hj).2]
    have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j = i), (if j = i then 0 else Inf f j) =
        ∑ j ∈ Finset.univ.erase i, Inf f j := by
      have hset : Finset.univ.filter (fun j : Fin n => ¬ j = i) = Finset.univ.erase i := by
        ext j; simp
      rw [hset]
      refine Finset.sum_congr rfl ?_
      intro j hj
      simp [(Finset.mem_erase.mp hj).1]
    linarith
  exact hadd

/-- Parseval's identity for Boolean functions: `∑_S f̂(S)^2 = 1`. -/
lemma parseval_boolean {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) :
    ∑ S : Finset (Fin n), (fHat f S) ^ 2 = 1 := by
  have horth : ∀ x y : Fin n → Bool,
      ∑ S : Finset (Fin n), chi S x * chi S y = if x = y then (2 : ℝ) ^ n else 0 := by
    intro x y
    have hprod : ∑ S : Finset (Fin n), chi S x * chi S y =
        ∏ i : Fin n, ((if x i then (-1 : ℝ) else 1) * (if y i then (-1 : ℝ) else 1) + 1) := by
      rw [Fintype.prod_add]
      refine Finset.sum_congr rfl ?_
      intro S _
      unfold chi
      rw [← Finset.prod_mul_distrib]
      simp
    rw [hprod]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      have h2 : ∀ i : Fin n, (if x i then (-1 : ℝ) else 1) * (if x i then (-1 : ℝ) else 1) + 1 = 2 := by
        intro i; cases x i <;> norm_num
      rw [Finset.prod_congr rfl (fun i _ => h2 i)]
      simp
    · rw [if_neg hxy]
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
        by_contra hall
        push_neg at hall
        exact hxy (funext hall)
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      cases hx : x i <;> cases hy : y i <;> simp_all
  unfold fHat
  have hsq : ∑ S : Finset (Fin n), ((2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, f x * chi S x) ^ 2 =
      ((2 : ℝ)⁻¹ ^ n) ^ 2 *
        ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          f x * f y * ∑ S : Finset (Fin n), chi S x * chi S y := by
    simp only [mul_pow, ← Finset.mul_sum]
    congr 1
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro y _
    refine Finset.sum_congr rfl ?_
    intro S _
    ring
  rw [hsq]
  have hinner : ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
      f x * f y * ∑ S : Finset (Fin n), chi S x * chi S y =
      (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
    have h1 : ∀ x : Fin n → Bool,
        ∑ y : Fin n → Bool, f x * f y * ∑ S : Finset (Fin n), chi S x * chi S y = (2 : ℝ) ^ n := by
      intro x
      simp_rw [horth]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hfx : f x * f x = 1 := by
        rcases hf x with h | h <;> rw [h] <;> norm_num
      rw [hfx, one_mul]
    simp_rw [h1]
    simp [Finset.sum_const, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hinner]
  have h2ne : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  rw [inv_pow]
  field_simp [h2ne]

/-- `Inf f i ≤ Var f` for every coordinate `i`. -/
lemma inf_le_var {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n) : Inf f i ≤ Var f := by
  unfold Inf Var
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  intro S hS
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
  exact Finset.ne_empty_of_mem hS

lemma inf_nonneg {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n) : 0 ≤ Inf f i :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma var_nonneg {n : ℕ} (f : (Fin n → Bool) → ℝ) : 0 ≤ Var f :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma var_le_one {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) : Var f ≤ 1 := by
  rw [← parseval_boolean hf]
  unfold Var
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)

/-- Exact single-step entropy identity in natural log form:
for each `S ∉ i`, with `a = fHat f S`, `b = fHat f (insert i S)`,
`a₀ = a + b`, `a₁ = a - b`, `p = a^2 + b^2 = (a₀^2 + a₁^2)/2`,
`-(a^2 ln(a^2) + b^2 ln(b^2)) + (a₀^2 ln(a₀^2) + a₁^2 ln(a₁^2)) / 2`
`= (a₀^2/2 ln(a₀^2/p) + a₁^2/2 ln(a₁^2/p)) + p * hNat(b^2 / p)`. -/
lemma single_term_entropy_split (a b : ℝ) :
    -(a ^ 2 * Real.log (a ^ 2) + b ^ 2 * Real.log (b ^ 2)) +
      ((a + b) ^ 2 * Real.log ((a + b) ^ 2) + (a - b) ^ 2 * Real.log ((a - b) ^ 2)) / 2 =
    ((a + b) ^ 2 / 2 * Real.log (2 * (a + b) ^ 2 / ((a + b) ^ 2 + (a - b) ^ 2)) +
      (a - b) ^ 2 / 2 * Real.log (2 * (a - b) ^ 2 / ((a + b) ^ 2 + (a - b) ^ 2))) +
    (a ^ 2 + b ^ 2) * hNat (b ^ 2 / (a ^ 2 + b ^ 2)) := by
  set p := a ^ 2 + b ^ 2
  have hp_eq : (a + b) ^ 2 + (a - b) ^ 2 = 2 * p := by simp [p]; ring
  rw [hp_eq]
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg a) (sq_nonneg b)) with hp0 | hppos
  · have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    subst ha0; subst hb0; simp [p, hNat]
  have hfrac_id : ∀ u : ℝ, 2 * u ^ 2 / (2 * p) = u ^ 2 / p := by
    intro u; field_simp [hppos.ne']
  rw [hfrac_id (a + b), hfrac_id (a - b)]
  have hlog_div_term : ∀ u : ℝ, u ^ 2 * Real.log (u ^ 2 / p) =
      u ^ 2 * Real.log (u ^ 2) - u ^ 2 * Real.log p := by
    intro u
    by_cases hu : u = 0
    · subst hu; simp
    · rw [Real.log_div (pow_ne_zero 2 hu) hppos.ne']; ring
  have h1 : (a + b) ^ 2 / 2 * Real.log ((a + b) ^ 2 / p) =
      ((a + b) ^ 2 * Real.log ((a + b) ^ 2) - (a + b) ^ 2 * Real.log p) / 2 := by
    have := hlog_div_term (a + b); linarith
  have h2' : (a - b) ^ 2 / 2 * Real.log ((a - b) ^ 2 / p) =
      ((a - b) ^ 2 * Real.log ((a - b) ^ 2) - (a - b) ^ 2 * Real.log p) / 2 := by
    have := hlog_div_term (a - b); linarith
  have h3 : p * hNat (b ^ 2 / p) =
      -(a ^ 2 * Real.log (a ^ 2) + b ^ 2 * Real.log (b ^ 2)) + p * Real.log p := by
    unfold hNat
    have h1m : 1 - b ^ 2 / p = a ^ 2 / p := by
      simp only [p]; field_simp [hppos.ne']; ring
    rw [h1m]
    have ha' := hlog_div_term a
    have hb' := hlog_div_term b
    have hlhs : p * -(b ^ 2 / p * Real.log (b ^ 2 / p) + a ^ 2 / p * Real.log (a ^ 2 / p)) =
        -(b ^ 2 * Real.log (b ^ 2 / p) + a ^ 2 * Real.log (a ^ 2 / p)) := by
      field_simp [hppos.ne']
      rw [mul_div_cancel_left₀ _ hppos.ne']
    rw [hlhs, ha', hb']
    simp only [p]; ring
  rw [h1, h2', h3]
  simp only [p]; ring

/-- Elementary bound for the `S = ∅` term in the Variance-Normalized Single-Step Lemma:
for `0 ≤ a₀ ≤ w₀ ≤ 1` and `a₀ ≤ q^2` with `q ∈ [0, 1]`,
`w₀ * hNat (a₀ / w₀) ≤ (2 * ln 2) * q` (no lower bound on `w₀` needed). -/
lemma empty_term_bound {w₀ a₀ q : ℝ} (hw1 : w₀ ≤ 1)
    (ha₀ : 0 ≤ a₀) (haw : a₀ ≤ w₀) (haq2 : a₀ ≤ q ^ 2) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    w₀ * hNat (a₀ / w₀) ≤ (2 * Real.log 2) * q := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases eq_or_lt_of_le ha₀ with rfl | ha0pos
  · simp [hNat_zero]
    exact mul_nonneg (by positivity) hq0
  have hwpos : 0 < w₀ := lt_of_lt_of_le ha0pos haw
  have hqpos : 0 < q := by
    by_contra hqle; push_neg at hqle
    have : q = 0 := le_antisymm hqle hq0
    subst this; linarith
  -- Case 1: `a₀ / w₀ = 1` (so `hNat = 0`)
  rcases eq_or_lt_of_le haw with rfl | hawlt
  · rw [div_self hwpos.ne', hNat_one, mul_zero]
    exact mul_nonneg (by positivity) hq0
  -- General case `0 < u = a₀ / w₀ < 1`: use `binary_entropy_nat_le`
  have hu0 : 0 < a₀ / w₀ := div_pos ha0pos hwpos
  have hu1 : a₀ / w₀ < 1 := (div_lt_one hwpos).mpr hawlt
  have hbe := binary_entropy_nat_le hu0 hu1
  have hstep1 : w₀ * hNat (a₀ / w₀) ≤ a₀ * (1 - Real.log (a₀ / w₀)) := by
    have hmul := mul_le_mul_of_nonneg_left hbe hwpos.le
    have hcancel : w₀ * (a₀ / w₀ * (1 - Real.log (a₀ / w₀))) = a₀ * (1 - Real.log (a₀ / w₀)) := by
      field_simp [hwpos.ne']
    simpa [hNat, hcancel] using hmul
  have hlog_mono : -Real.log (a₀ / w₀) ≤ -Real.log a₀ := by
    have hle : a₀ ≤ a₀ / w₀ := le_div_iff₀ hwpos |>.mpr (by nlinarith)
    linarith [Real.log_le_log ha0pos hle]
  have hstep2 : a₀ * (1 - Real.log (a₀ / w₀)) ≤ a₀ * (1 - Real.log a₀) := by
    have := mul_le_mul_of_nonneg_left (by linarith : 1 - Real.log (a₀ / w₀) ≤ 1 - Real.log a₀) ha0pos.le
    linarith
  have hsq : 0 < Real.sqrt a₀ := Real.sqrt_pos.mpr ha0pos
  have hlog_sq : Real.log ((1 / 2 : ℝ) / Real.sqrt a₀) ≤ (1 / 2 : ℝ) / Real.sqrt a₀ - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by norm_num) hsq)
  have hlog_a0 : -Real.log a₀ = 2 * Real.log ((1 / 2 : ℝ) / Real.sqrt a₀) + 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) hsq.ne', Real.log_sqrt ha0pos.le, one_div, Real.log_inv]
    ring
  have hbound_a0 : a₀ * (1 - Real.log a₀) ≤ Real.sqrt a₀ + (2 * Real.log 2 - 1) * a₀ := by
    have hmul := mul_le_mul_of_nonneg_left hlog_sq ha0pos.le
    have hsq_mul : a₀ * ((1 / 2 : ℝ) / Real.sqrt a₀) = Real.sqrt a₀ / 2 := by
      have hsq2 : Real.sqrt a₀ * Real.sqrt a₀ = a₀ := Real.mul_self_sqrt ha0pos.le
      field_simp [hsq.ne']
      linarith
    nlinarith [hlog_a0, hmul, hsq_mul]
  have hsqrt_le : Real.sqrt a₀ ≤ q := by
    rw [← Real.sqrt_sq hq0]
    exact Real.sqrt_le_sqrt haq2
  have ha0_le_q : a₀ ≤ q := by nlinarith
  have hln2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  nlinarith

/-- **Variance-Normalized Single-Step Lemma**:
For every Boolean function `f` and every coordinate `i : Fin n`,
`H(f̂^2) - (H(f₀̂^2) + H(f₁̂^2)) / 2 ≤ (2 + 2 / ln 2) * Inf_i(f) + Var(f) * h2(Inf_i(f) / Var(f))`. -/
theorem variance_normalized_single_step {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (i : Fin n) :
    fourierEntropy f -
      (fourierEntropy (restrict f i false) + fourierEntropy (restrict f i true)) / 2 ≤
    (2 + 2 / Real.log 2) * Inf f i + Var f * h2 (Inf f i / Var f) := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set f₀ := restrict f i false
  set f₁ := restrict f i true
  set q := Inf f i
  set v := Var f
  have hq0 : 0 ≤ q := inf_nonneg f i
  have hv0 : 0 ≤ v := var_nonneg f
  have hqv : q ≤ v := inf_le_var f i
  have hv1 : v ≤ 1 := var_le_one hf
  have hq1 : q ≤ 1 := le_trans hqv hv1
  -- Express LHS * ln 2 as sum over `S ∉ i` of `JS_S + p_S * hNat(b_S^2 / p_S)`
  have hlhs_eq : (fourierEntropy f - (fourierEntropy f₀ + fourierEntropy f₁) / 2) * Real.log 2 =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
        (((fHat f S + fHat f (insert i S)) ^ 2 / 2 *
            Real.log (2 * (fHat f S + fHat f (insert i S)) ^ 2 /
              ((fHat f S + fHat f (insert i S)) ^ 2 + (fHat f S - fHat f (insert i S)) ^ 2)) +
          (fHat f S - fHat f (insert i S)) ^ 2 / 2 *
            Real.log (2 * (fHat f S - fHat f (insert i S)) ^ 2 /
              ((fHat f S + fHat f (insert i S)) ^ 2 + (fHat f S - fHat f (insert i S)) ^ 2))) +
        ((fHat f S) ^ 2 + (fHat f (insert i S)) ^ 2) *
          hNat ((fHat f (insert i S)) ^ 2 / ((fHat f S) ^ 2 + (fHat f (insert i S)) ^ 2))) := by
    unfold fourierEntropy
    have hdiv : ((∑ S, -((fHat f S) ^ 2 * Real.log ((fHat f S) ^ 2))) / Real.log 2 -
        ((∑ S, -((fHat f₀ S) ^ 2 * Real.log ((fHat f₀ S) ^ 2))) / Real.log 2 +
         (∑ S, -((fHat f₁ S) ^ 2 * Real.log ((fHat f₁ S) ^ 2))) / Real.log 2) / 2) * Real.log 2 =
        (∑ S, -((fHat f S) ^ 2 * Real.log ((fHat f S) ^ 2))) +
        ((∑ S, (fHat f₀ S) ^ 2 * Real.log ((fHat f₀ S) ^ 2)) +
         (∑ S, (fHat f₁ S) ^ 2 * Real.log ((fHat f₁ S) ^ 2))) / 2 := by
      field_simp [hln2.ne']
      simp only [Finset.sum_neg_distrib]
      ring
    rw [hdiv]
    -- Split each sum into `i ∉ S` and `i ∈ S`
    have hsplit_f : ∑ S : Finset (Fin n), -((fHat f S) ^ 2 * Real.log ((fHat f S) ^ 2)) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
          -((fHat f S) ^ 2 * Real.log ((fHat f S) ^ 2) +
            (fHat f (insert i S)) ^ 2 * Real.log ((fHat f (insert i S)) ^ 2)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => i ∉ S)]
      have hnot : Finset.univ.filter (fun S : Finset (Fin n) => ¬ i ∉ S) =
          Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S) := by ext S; simp
      rw [hnot, sum_mem_eq_sum_not_mem i, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun S _ => by ring)
    have hsplit_r : ∀ b : Bool, ∑ S : Finset (Fin n), (fHat (restrict f i b) S) ^ 2 *
          Real.log ((fHat (restrict f i b) S) ^ 2) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
          (fHat f S + (if b then (-1 : ℝ) else 1) * fHat f (insert i S)) ^ 2 *
          Real.log ((fHat f S + (if b then (-1 : ℝ) else 1) * fHat f (insert i S)) ^ 2) := by
      intro b
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => i ∉ S)]
      have hzero : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ i ∉ S),
          (fHat (restrict f i b) S) ^ 2 * Real.log ((fHat (restrict f i b) S) ^ 2) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro S hS
        have hiS : i ∈ S := not_not.mp (Finset.mem_filter.mp hS).2
        rw [fHat_restrict_mem f i b hiS]; simp
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl ?_
      intro S hS
      rw [fHat_restrict_not_mem f i b (Finset.mem_filter.mp hS).2]
    rw [hsplit_f, hsplit_r false, hsplit_r true, ← Finset.sum_add_distrib, Finset.sum_div,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro S _
    have hst := single_term_entropy_split (fHat f S) (fHat f (insert i S))
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul, ← sub_eq_add_neg] at hst ⊢
    linarith
  -- Bound the JS sum by `2 * q`
  have hjs_bound : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
      ((fHat f S + fHat f (insert i S)) ^ 2 / 2 *
          Real.log (2 * (fHat f S + fHat f (insert i S)) ^ 2 /
            ((fHat f S + fHat f (insert i S)) ^ 2 + (fHat f S - fHat f (insert i S)) ^ 2)) +
        (fHat f S - fHat f (insert i S)) ^ 2 / 2 *
          Real.log (2 * (fHat f S - fHat f (insert i S)) ^ 2 /
            ((fHat f S + fHat f (insert i S)) ^ 2 + (fHat f S - fHat f (insert i S)) ^ 2))) ≤ 2 * q := by
    have hterm : ∀ S : Finset (Fin n),
        ((fHat f S + fHat f (insert i S)) ^ 2 / 2 *
            Real.log (2 * (fHat f S + fHat f (insert i S)) ^ 2 /
              ((fHat f S + fHat f (insert i S)) ^ 2 + (fHat f S - fHat f (insert i S)) ^ 2)) +
          (fHat f S - fHat f (insert i S)) ^ 2 / 2 *
            Real.log (2 * (fHat f S - fHat f (insert i S)) ^ 2 /
              ((fHat f S + fHat f (insert i S)) ^ 2 + (fHat f S - fHat f (insert i S)) ^ 2))) ≤
        2 * (fHat f (insert i S)) ^ 2 := by
      intro S
      set a := |fHat f S + fHat f (insert i S)|
      set b := |fHat f S - fHat f (insert i S)|
      have hpw := pointwise_js_le_sq_diff (abs_nonneg (fHat f S + fHat f (insert i S)))
        (abs_nonneg (fHat f S - fHat f (insert i S)))
      have ha2 : a ^ 2 = (fHat f S + fHat f (insert i S)) ^ 2 := sq_abs _
      have hb2 : b ^ 2 = (fHat f S - fHat f (insert i S)) ^ 2 := sq_abs _
      rw [ha2, hb2] at hpw
      have hab : (a - b) ^ 2 ≤ (2 * fHat f (insert i S)) ^ 2 := by
        have htri : |a - b| ≤ |(fHat f S + fHat f (insert i S)) - (fHat f S - fHat f (insert i S))| :=
          abs_abs_sub_abs_le_abs_sub _ _
        have hsimp : (fHat f S + fHat f (insert i S)) - (fHat f S - fHat f (insert i S)) =
            2 * fHat f (insert i S) := by ring
        rw [hsimp] at htri
        have hsq := sq_le_sq.mpr htri
        exact hsq
      linarith
    calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S), _
        ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S), 2 * (fHat f (insert i S)) ^ 2 :=
          Finset.sum_le_sum (fun S _ => hterm S)
      _ = 2 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S), (fHat f (insert i S)) ^ 2 := by
          rw [← Finset.mul_sum]
      _ = 2 * q := by
          congr 1
          exact (sum_mem_eq_sum_not_mem i (fun S => (fHat f S) ^ 2)).symm
  -- Bound the conditional entropy sum `E_cond` in natural log by `(ln 2 + 1) * q + v * hNat(q / v)`
  set Fnot := Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S)
  set Econd := ∑ S ∈ Fnot, ((fHat f S) ^ 2 + (fHat f (insert i S)) ^ 2) *
      hNat ((fHat f (insert i S)) ^ 2 / ((fHat f S) ^ 2 + (fHat f (insert i S)) ^ 2))
  -- General Finset Jensen for perspective `p_S * hNat(b_S / p_S)`
  have hjensen : ∀ (T : Finset (Finset (Fin n))) (p b : Finset (Fin n) → ℝ),
      (∀ S ∈ T, 0 ≤ b S ∧ b S ≤ p S) →
      ∑ S ∈ T, p S * hNat (b S / p S) ≤ (∑ S ∈ T, p S) * hNat ((∑ S ∈ T, b S) / (∑ S ∈ T, p S)) := by
    intro T p b hpb
    induction T using Finset.induction_on with
    | empty => simp [hNat_zero]
    | @insert S T hST ih =>
      rw [Finset.sum_insert hST, Finset.sum_insert hST, Finset.sum_insert hST]
      have hS := hpb S (Finset.mem_insert_self S T)
      have hT : ∀ U ∈ T, 0 ≤ b U ∧ b U ≤ p U := fun U hU => hpb U (Finset.mem_insert_of_mem hU)
      have hih := ih hT
      have hpT : 0 ≤ ∑ U ∈ T, p U := Finset.sum_nonneg (fun U hU => le_trans (hT U hU).1 (hT U hU).2)
      have hbT : 0 ≤ ∑ U ∈ T, b U := Finset.sum_nonneg (fun U hU => (hT U hU).1)
      have hbpT : ∑ U ∈ T, b U ≤ ∑ U ∈ T, p U := Finset.sum_le_sum (fun U hU => (hT U hU).2)
      have hpersp := perspective_h2_add (le_trans hS.1 hS.2) hpT hS.1 hbT hS.2 hbpT
      unfold h2 at hpersp
      have hmul := mul_le_mul_of_nonneg_right hpersp hln2.le
      have hsimp1 : (p S * (hNat (b S / p S) / Real.log 2) +
          (∑ U ∈ T, p U) * (hNat ((∑ U ∈ T, b U) / (∑ U ∈ T, p U)) / Real.log 2)) * Real.log 2 =
          p S * hNat (b S / p S) + (∑ U ∈ T, p U) * hNat ((∑ U ∈ T, b U) / (∑ U ∈ T, p U)) := by
        field_simp [hln2.ne']
      have hsimp2 : ((p S + ∑ U ∈ T, p U) *
          (hNat ((b S + ∑ U ∈ T, b U) / (p S + ∑ U ∈ T, p U)) / Real.log 2)) * Real.log 2 =
          (p S + ∑ U ∈ T, p U) * hNat ((b S + ∑ U ∈ T, b U) / (p S + ∑ U ∈ T, p U)) := by
        field_simp [hln2.ne']
      linarith
  have hsum_p_all : ∑ S ∈ Fnot, ((fHat f S) ^ 2 + (fHat f (insert i S)) ^ 2) = 1 := by
    simp only [Fnot]
    rw [Finset.sum_add_distrib, ← sum_mem_eq_sum_not_mem i (fun S => (fHat f S) ^ 2)]
    have hnot : Finset.univ.filter (fun S : Finset (Fin n) => ¬ i ∉ S) =
        Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S) := by ext S; simp
    rw [← hnot, Finset.sum_filter_add_sum_filter_not]
    exact parseval_boolean hf
  have hsum_b_all : ∑ S ∈ Fnot, (fHat f (insert i S)) ^ 2 = q :=
    (sum_mem_eq_sum_not_mem i (fun S => (fHat f S) ^ 2)).symm
  have hEcond_bound : Econd ≤ (2 * Real.log 2) * q + v * hNat (q / v) := by
    set w₀ := (fHat f ∅) ^ 2 + (fHat f (insert i ∅)) ^ 2
    set a₀ := (fHat f (insert i ∅)) ^ 2
    have hmem_empty : (∅ : Finset (Fin n)) ∈ Fnot := by simp [Fnot]
    have hsplit : Econd = w₀ * hNat (a₀ / w₀) +
        ∑ S ∈ Fnot.erase ∅, ((fHat f S) ^ 2 + (fHat f (insert i S)) ^ 2) *
          hNat ((fHat f (insert i S)) ^ 2 / ((fHat f S) ^ 2 + (fHat f (insert i S)) ^ 2)) := by
      exact (Finset.add_sum_erase _ _ hmem_empty).symm
    have hw1 : w₀ ≤ 1 := by
      rw [← hsum_p_all]
      exact Finset.single_le_sum (f := fun S => (fHat f S) ^ 2 + (fHat f (insert i S)) ^ 2)
        (fun S _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) hmem_empty
    have haq2 : a₀ ≤ q ^ 2 := by
      have hdiff_parseval : q = (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, ((f₀ x - f₁ x) ^ 2 / 4) := by
        have h1 : ∀ S : Finset (Fin n),
            fHat (fun x => (f₀ x - f₁ x) / 2) S = if i ∉ S then fHat f (insert i S) else 0 := by
          intro S
          have hlin : fHat (fun x => (f₀ x - f₁ x) / 2) S = (fHat f₀ S - fHat f₁ S) / 2 := by
            unfold fHat
            rw [← mul_sub, ← Finset.sum_sub_distrib]
            have : ∑ x : Fin n → Bool, (f₀ x - f₁ x) / 2 * chi S x =
                (∑ x : Fin n → Bool, (f₀ x * chi S x - f₁ x * chi S x)) / 2 := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl (fun x _ => by ring)
            rw [this]; ring
          rw [hlin]
          by_cases hiS : i ∉ S
          · simp only [if_pos hiS]
            rw [fHat_restrict_not_mem f i false hiS, fHat_restrict_not_mem f i true hiS]
            simp
          · simp only [if_neg hiS]
            have hiS' : i ∈ S := not_not.mp hiS
            rw [fHat_restrict_mem f i false hiS', fHat_restrict_mem f i true hiS']
            ring
        have hsum_eq : q = ∑ S : Finset (Fin n), (fHat (fun x => (f₀ x - f₁ x) / 2) S) ^ 2 := by
          simp_rw [h1]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => i ∉ S)]
          have hA : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
              (if i ∉ S then fHat f (insert i S) else 0) ^ 2 = q := by
            rw [← hsum_b_all]
            refine Finset.sum_congr rfl (fun S hS => by simp [(Finset.mem_filter.mp hS).2])
          have hB : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ i ∉ S),
              (if i ∉ S then fHat f (insert i S) else 0) ^ 2 = 0 := by
            refine Finset.sum_eq_zero (fun S hS => by simp [(Finset.mem_filter.mp hS).2])
          linarith
        rw [hsum_eq]
        set g : (Fin n → Bool) → ℝ := fun x => (f₀ x - f₁ x) / 2
        have horth : ∀ x y : Fin n → Bool,
            ∑ S : Finset (Fin n), chi S x * chi S y = if x = y then (2 : ℝ) ^ n else 0 := by
          intro x y
          have hprod : ∑ S : Finset (Fin n), chi S x * chi S y =
              ∏ k : Fin n, ((if x k then (-1 : ℝ) else 1) * (if y k then (-1 : ℝ) else 1) + 1) := by
            rw [Fintype.prod_add]
            refine Finset.sum_congr rfl ?_
            intro S _
            unfold chi
            rw [← Finset.prod_mul_distrib]
            simp
          rw [hprod]
          by_cases hxy : x = y
          · subst hxy; simp only [↓reduceIte]
            have h2 : ∀ k : Fin n, (if x k then (-1 : ℝ) else 1) * (if x k then (-1 : ℝ) else 1) + 1 = 2 := by
              intro k; cases x k <;> norm_num
            rw [Finset.prod_congr rfl (fun k _ => h2 k)]
            simp
          · simp only [if_neg hxy]
            obtain ⟨k, hk⟩ : ∃ k, x k ≠ y k := by
              by_contra hall; push_neg at hall; exact hxy (funext hall)
            refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
            cases hx : x k <;> cases hy : y k <;> simp_all
        unfold fHat
        have hsq : ∑ S : Finset (Fin n), ((2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, g x * chi S x) ^ 2 =
            ((2 : ℝ)⁻¹ ^ n) ^ 2 *
              ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
                g x * g y * ∑ S : Finset (Fin n), chi S x * chi S y := by
          simp only [mul_pow, ← Finset.mul_sum]
          congr 1
          simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          refine Finset.sum_congr rfl (fun S _ => by ring)
        rw [hsq]
        have hinner : ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
            g x * g y * ∑ S : Finset (Fin n), chi S x * chi S y =
            (2 : ℝ) ^ n * ∑ x : Fin n → Bool, (g x) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro x _
          simp_rw [horth]
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          ring
        rw [hinner]
        have h2ne : ((2 : ℝ) ^ n) ≠ 0 := by positivity
        have hg2 : ∀ x, (g x) ^ 2 = (f₀ x - f₁ x) ^ 2 / 4 := fun x => by simp [g]; ring
        simp_rw [hg2]
        rw [inv_pow]
        field_simp [h2ne]
      have hlin_empty : fHat f (insert i ∅) = (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, ((f₀ x - f₁ x) / 2) := by
        have h1 := fHat_restrict_not_mem f i false (Finset.notMem_empty i)
        have h2' := fHat_restrict_not_mem f i true (Finset.notMem_empty i)
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul] at h1 h2'
        have hsub : fHat f (insert i ∅) = (fHat f₀ ∅ - fHat f₁ ∅) / 2 := by linarith
        rw [hsub]
        unfold fHat
        simp only [chi, Finset.prod_empty, mul_one]
        rw [← mul_sub, ← Finset.sum_sub_distrib, mul_div_assoc, ← Finset.sum_div]
      have habs_le : |fHat f (insert i ∅)| ≤ q := by
        rw [hlin_empty, hdiff_parseval, abs_mul, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc |∑ x : Fin n → Bool, (f₀ x - f₁ x) / 2|
            ≤ ∑ x : Fin n → Bool, |(f₀ x - f₁ x) / 2| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ x : Fin n → Bool, (f₀ x - f₁ x) ^ 2 / 4 := by
              refine Finset.sum_congr rfl ?_
              intro x _
              have hf0 : f₀ x = 1 ∨ f₀ x = -1 := hf _
              have hf1 : f₁ x = 1 ∨ f₁ x = -1 := hf _
              rcases hf0 with h0 | h0 <;> rcases hf1 with h1 | h1 <;> rw [h0, h1] <;> norm_num
      have hsq' : (fHat f (insert i ∅)) ^ 2 ≤ q ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg hq0]; exact habs_le)
      exact hsq'
    have hempty_le : w₀ * hNat (a₀ / w₀) ≤ (2 * Real.log 2) * q :=
      empty_term_bound hw1 (sq_nonneg _) (by simp [w₀, a₀]; positivity) haq2 hq0 hq1
    have htail_jensen := hjensen (Fnot.erase ∅)
      (fun S => (fHat f S) ^ 2 + (fHat f (insert i S)) ^ 2)
      (fun S => (fHat f (insert i S)) ^ 2)
      (fun S _ => ⟨sq_nonneg _, by linarith [sq_nonneg (fHat f S)]⟩)
    have hsum_p_tail : ∑ S ∈ Fnot.erase ∅, ((fHat f S) ^ 2 + (fHat f (insert i S)) ^ 2) = v - a₀ := by
      have hv_eq : v = 1 - (fHat f ∅) ^ 2 := by
        have hp := parseval_boolean hf
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))] at hp
        have hset : Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅) = Finset.univ.erase ∅ := by
          ext S; simp
        simp only [v, Var, hset]
        linarith
      have h1 : (fHat f ∅) ^ 2 + (fHat f (insert i ∅)) ^ 2 +
          ∑ S ∈ Fnot.erase ∅, ((fHat f S) ^ 2 + (fHat f (insert i S)) ^ 2) = 1 := by
        rw [Finset.add_sum_erase _ (fun S => (fHat f S) ^ 2 + (fHat f (insert i S)) ^ 2) hmem_empty]
        exact hsum_p_all
      linarith
    have hsum_b_tail : ∑ S ∈ Fnot.erase ∅, (fHat f (insert i S)) ^ 2 = q - a₀ := by
      have h1 : (fHat f (insert i ∅)) ^ 2 + ∑ S ∈ Fnot.erase ∅, (fHat f (insert i S)) ^ 2 = q := by
        rw [Finset.add_sum_erase _ (fun S => (fHat f (insert i S)) ^ 2) hmem_empty]
        exact hsum_b_all
      linarith
    rw [hsum_p_tail, hsum_b_tail] at htail_jensen
    have htail_mono : (v - a₀) * hNat ((q - a₀) / (v - a₀)) ≤ v * hNat (q / v) := by
      have ha_le_q : a₀ ≤ q := by
        rw [← hsum_b_all]
        exact Finset.single_le_sum (f := fun S => (fHat f (insert i S)) ^ 2)
          (fun _ _ => sq_nonneg _) hmem_empty
      have hpersp := perspective_hNat_mono (sub_nonneg.mpr hqv) (sq_nonneg (fHat f (insert i ∅))) ha_le_q
      have h1 : v - q + (q - a₀) = v - a₀ := by ring
      have h2' : v - q + q = v := by ring
      rw [h1, h2'] at hpersp
      exact hpersp
    linarith
  -- Combine `hjs_bound` (`≤ 2 * q`) and `hEcond_bound` (`≤ (2 * ln 2) * q + v * hNat(q / v)`) and divide by `ln 2`
  have htotal : (fourierEntropy f - (fourierEntropy f₀ + fourierEntropy f₁) / 2) * Real.log 2 ≤
      (2 * Real.log 2 + 2) * q + v * hNat (q / v) := by
    rw [hlhs_eq, Finset.sum_add_distrib]
    linarith
  have hdiv := (le_div_iff₀ hln2).mpr htotal
  have hrhs : ((2 * Real.log 2 + 2) * q + v * hNat (q / v)) / Real.log 2 =
      (2 + 2 / Real.log 2) * q + v * h2 (q / v) := by
    unfold h2
    field_simp [hln2.ne']
  linarith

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

lemma treeTotalVar_nonneg {n : ℕ} (T : DecisionTree n) (f : (Fin n → Bool) → ℝ) :
    0 ≤ treeTotalVar T f := by
  induction T generalizing f with
  | leaf _ => exact le_rfl
  | branch i l r ihl ihr =>
    unfold treeTotalVar
    linarith [var_nonneg f, ihl (restrict f i false), ihr (restrict f i true)]

lemma totalInf_nonneg {n : ℕ} (f : (Fin n → Bool) → ℝ) : 0 ≤ totalInf f :=
  Finset.sum_nonneg (fun i _ => inf_nonneg f i)

lemma restrict_isBoolean {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (i : Fin n) (b : Bool) :
    IsBoolean (restrict f i b) :=
  fun x => hf (Function.update x i b)

lemma const_fourierEntropy {n : ℕ} (c : ℝ) (hc : c = 1 ∨ c = -1) :
    fourierEntropy (fun _ : Fin n → Bool => c) = 0 := by
  unfold fourierEntropy
  suffices h : ∑ S : Finset (Fin n), -((fHat (fun _ => c) S) ^ 2 * Real.log ((fHat (fun _ => c) S) ^ 2)) = 0 by
    rw [h, zero_div]
  refine Finset.sum_eq_zero ?_
  intro S _
  by_cases hS : S = ∅
  · subst hS
    have hhat : fHat (fun _ : Fin n → Bool => c) ∅ = c := by
      unfold fHat chi
      simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin]
    rw [hhat]
    rcases hc with rfl | rfl <;> simp
  · have hhat : fHat (fun _ : Fin n → Bool => c) S = 0 := by
      unfold fHat
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have hsum : ∑ x : Fin n → Bool, c * chi S x = 0 := by
        rw [← Finset.mul_sum]
        suffices h0 : ∑ x : Fin n → Bool, chi S x = 0 by rw [h0, mul_zero]
        have hpair : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ¬ x i = false), chi S x =
            -(∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = false), chi S x) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_nbij (fun x => Function.update x i false) ?_ ?_ ?_ ?_
          · intro x _; simp
          · intro x hx y hy hxy
            have hx' : x i = true := by
              have := (Finset.mem_filter.mp hx).2; cases h : x i <;> simp_all
            have hy' : y i = true := by
              have := (Finset.mem_filter.mp hy).2; cases h : y i <;> simp_all
            funext j
            by_cases hji : j = i
            · subst hji; exact hx'.trans hy'.symm
            · have := congr_fun hxy j; simpa [Function.update_of_ne hji] using this
          · intro y hy
            refine ⟨Function.update y i true, by simp [Finset.mem_filter], ?_⟩
            have hyf : y i = false := (Finset.mem_filter.mp hy).2
            funext j
            by_cases hji : j = i
            · subst hji; simp [hyf]
            · simp [Function.update_of_ne hji]
          · intro x hx
            have hxt : x i = true := by
              have := (Finset.mem_filter.mp hx).2; cases h : x i <;> simp_all
            have hS' : S = insert i (S.erase i) := (Finset.insert_erase hi).symm
            rw [hS']; unfold chi
            rw [Finset.prod_insert (Finset.notMem_erase i S),
                Finset.prod_insert (Finset.notMem_erase i S)]
            have hrest : ∏ j ∈ S.erase i, (if Function.update x i false j then (-1 : ℝ) else 1) =
                ∏ j ∈ S.erase i, (if x j then (-1 : ℝ) else 1) :=
              Finset.prod_congr rfl (fun j hj => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
            rw [hrest, Function.update_self, hxt]; simp
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n → Bool => x i = false)]
        linarith
      rw [hsum, mul_zero]
    rw [hhat]; simp

lemma const_totalInf {n : ℕ} (c : ℝ) : totalInf (fun _ : Fin n → Bool => c) = 0 := by
  unfold totalInf Inf
  refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero ?_)
  intro S hS
  have hi : i ∈ S := (Finset.mem_filter.mp hS).2
  have hhat : fHat (fun _ : Fin n → Bool => c) S = 0 := by
    unfold fHat
    have hsum : ∑ x : Fin n → Bool, c * chi S x = 0 := by
      rw [← Finset.mul_sum]
      suffices h0 : ∑ x : Fin n → Bool, chi S x = 0 by rw [h0, mul_zero]
      have hpair : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ¬ x i = false), chi S x =
          -(∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = false), chi S x) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_nbij (fun x => Function.update x i false) ?_ ?_ ?_ ?_
        · intro x _; simp
        · intro x hx y hy hxy
          have hx' : x i = true := by
            have := (Finset.mem_filter.mp hx).2; cases h : x i <;> simp_all
          have hy' : y i = true := by
            have := (Finset.mem_filter.mp hy).2; cases h : y i <;> simp_all
          funext j
          by_cases hji : j = i
          · subst hji; exact hx'.trans hy'.symm
          · have := congr_fun hxy j; simpa [Function.update_of_ne hji] using this
        · intro y hy
          refine ⟨Function.update y i true, by simp [Finset.mem_filter], ?_⟩
          have hyf : y i = false := (Finset.mem_filter.mp hy).2
          funext j
          by_cases hji : j = i
          · subst hji; simp [hyf]
          · simp [Function.update_of_ne hji]
        · intro x hx
          have hxt : x i = true := by
            have := (Finset.mem_filter.mp hx).2; cases h : x i <;> simp_all
          have hS' : S = insert i (S.erase i) := (Finset.insert_erase hi).symm
          rw [hS']; unfold chi
          rw [Finset.prod_insert (Finset.notMem_erase i S),
              Finset.prod_insert (Finset.notMem_erase i S)]
          have hrest : ∏ j ∈ S.erase i, (if Function.update x i false j then (-1 : ℝ) else 1) =
              ∏ j ∈ S.erase i, (if x j then (-1 : ℝ) else 1) :=
            Finset.prod_congr rfl (fun j hj => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
          rw [hrest, Function.update_self, hxt]; simp
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n → Bool => x i = false)]
      linarith
    rw [hsum, mul_zero]
  rw [hhat, zero_pow two_ne_zero]

/-- Predicate that coordinate `i` is never queried anywhere in `T`. -/
def DecisionTree.NoQuery {n : ℕ} (i : Fin n) : DecisionTree n → Prop
  | .leaf _ => True
  | .branch j l r => j ≠ i ∧ l.NoQuery i ∧ r.NoQuery i

/-- Predicate that no coordinate is queried more than once along any root-to-leaf path. -/
def DecisionTree.Valid {n : ℕ} : DecisionTree n → Prop
  | .leaf _ => True
  | .branch i l r => l.NoQuery i ∧ r.NoQuery i ∧ l.Valid ∧ r.Valid

lemma DecisionTree.eval_update_of_noQuery {n : ℕ} {T : DecisionTree n} {i : Fin n}
    (h : T.NoQuery i) (x : Fin n → Bool) (b : Bool) :
    T.eval (Function.update x i b) = T.eval x := by
  induction T with
  | leaf _ => rfl
  | branch j l r ihl ihr =>
    obtain ⟨hji, hl, hr⟩ := h
    simp only [DecisionTree.eval, Function.update_of_ne hji, ihl hl, ihr hr]

lemma totalInf_le_treeTotalVar {n : ℕ} (T : DecisionTree n) (f : (Fin n → Bool) → ℝ)
    (hvalid : T.Valid) (hcomp : ∀ x, T.eval x = f x) :
    totalInf f ≤ treeTotalVar T f := by
  induction T generalizing f with
  | leaf b =>
    have hf : f = fun _ => if b then (-1 : ℝ) else 1 := funext (fun x => (hcomp x).symm)
    rw [hf, const_totalInf]; exact le_rfl
  | branch i l r ihl ihr =>
    obtain ⟨hlno, hrno, hlval, hrval⟩ := hvalid
    have hcomp0 : ∀ x, l.eval x = restrict f i false x := by
      intro x
      have h1 := hcomp (Function.update x i false)
      simp only [DecisionTree.eval, Function.update_self, Bool.false_eq_true, ↓reduceIte] at h1
      rw [DecisionTree.eval_update_of_noQuery hlno] at h1
      exact h1
    have hcomp1 : ∀ x, r.eval x = restrict f i true x := by
      intro x
      have h1 := hcomp (Function.update x i true)
      simp only [DecisionTree.eval, Function.update_self, ↓reduceIte] at h1
      rw [DecisionTree.eval_update_of_noQuery hrno] at h1
      exact h1
    rw [totalInf_split f i, treeTotalVar]
    linarith [inf_le_var f i, ihl (restrict f i false) hlval hcomp0, ihr (restrict f i true) hrval hcomp1]

/-- **Theorem 1 (Total Tree-Variance FEI Bound)**:
For every Boolean function `f : (Fin n → Bool) → {-1, +1}` and every valid decision tree `T`
computing `f`,
`H(f̂^2) ≤ (2 + 2 / ln 2) * I(f) + V(T, f) * h_2(I(f) / V(T, f))`. -/
theorem total_tree_variance_fei_bound {n : ℕ} (T : DecisionTree n) (f : (Fin n → Bool) → ℝ)
    (hf : IsBoolean f) (hvalid : T.Valid) (hcomp : ∀ x, T.eval x = f x) :
    fourierEntropy f ≤
      (2 + 2 / Real.log 2) * totalInf f + treeTotalVar T f * h2 (totalInf f / treeTotalVar T f) := by
  induction T generalizing f with
  | leaf b =>
    have hf_eq : f = fun _ => if b then (-1 : ℝ) else 1 := funext (fun x => (hcomp x).symm)
    rw [hf_eq, const_fourierEntropy (if b then (-1 : ℝ) else 1) (by cases b <;> simp),
        const_totalInf]
    unfold treeTotalVar; simp [h2_zero]
  | branch i l r ihl ihr =>
    obtain ⟨hlno, hrno, hlval, hrval⟩ := hvalid
    set f₀ := restrict f i false
    set f₁ := restrict f i true
    have hcomp0 : ∀ x, l.eval x = f₀ x := by
      intro x
      have h1 := hcomp (Function.update x i false)
      simp only [DecisionTree.eval, Function.update_self, Bool.false_eq_true, ↓reduceIte] at h1
      rw [DecisionTree.eval_update_of_noQuery hlno] at h1
      exact h1
    have hcomp1 : ∀ x, r.eval x = f₁ x := by
      intro x
      have h1 := hcomp (Function.update x i true)
      simp only [DecisionTree.eval, Function.update_self, ↓reduceIte] at h1
      rw [DecisionTree.eval_update_of_noQuery hrno] at h1
      exact h1
    have hstep := variance_normalized_single_step hf i
    have h0 := ihl f₀ (restrict_isBoolean hf i false) hlval hcomp0
    have h1 := ihr f₁ (restrict_isBoolean hf i true) hrval hcomp1
    have hv0 : 0 ≤ treeTotalVar l f₀ := treeTotalVar_nonneg l f₀
    have hv1 : 0 ≤ treeTotalVar r f₁ := treeTotalVar_nonneg r f₁
    have hq0 : 0 ≤ totalInf f₀ := totalInf_nonneg f₀
    have hq1 : 0 ≤ totalInf f₁ := totalInf_nonneg f₁
    have hqv0 : totalInf f₀ ≤ treeTotalVar l f₀ := totalInf_le_treeTotalVar l f₀ hlval hcomp0
    have hqv1 : totalInf f₁ ≤ treeTotalVar r f₁ := totalInf_le_treeTotalVar r f₁ hrval hcomp1
    -- Combine the two subtrees via 2-point perspective concavity of `v * h2(q / v)`
    have hsub : (treeTotalVar l f₀ * h2 (totalInf f₀ / treeTotalVar l f₀) +
        treeTotalVar r f₁ * h2 (totalInf f₁ / treeTotalVar r f₁)) / 2 ≤
        ((treeTotalVar l f₀ + treeTotalVar r f₁) / 2) *
          h2 (((totalInf f₀ + totalInf f₁) / 2) / ((treeTotalVar l f₀ + treeTotalVar r f₁) / 2)) := by
      have hp := perspective_h2_add hv0 hv1 hq0 hq1 hqv0 hqv1
      have hdiv_eq : ((totalInf f₀ + totalInf f₁) / 2) / ((treeTotalVar l f₀ + treeTotalVar r f₁) / 2) =
          (totalInf f₀ + totalInf f₁) / (treeTotalVar l f₀ + treeTotalVar r f₁) := by
        field_simp
      rw [hdiv_eq]
      linarith
    -- Combine the root `(Var f, Inf f i)` with the averaged subtrees
    have hroot := perspective_h2_add (var_nonneg f) (by linarith : 0 ≤ (treeTotalVar l f₀ + treeTotalVar r f₁) / 2)
      (inf_nonneg f i) (by linarith : 0 ≤ (totalInf f₀ + totalInf f₁) / 2)
      (inf_le_var f i) (by linarith)
    rw [totalInf_split f i, treeTotalVar]
    linarith

/-- Predicate that a decision tree `T` queries a coordinate of influence at least `Var(f_v) / M`
at every internal node `v` (satisfied by the greedy max-influence tree under the hereditary
hypothesis `max_j Inf_j(g) ≥ Var(g) / M`). -/
def DecisionTree.IsGreedy {n : ℕ} (M : ℝ) : DecisionTree n → ((Fin n → Bool) → ℝ) → Prop
  | .leaf _, _ => True
  | .branch i l r, f =>
      Var f ≤ M * Inf f i ∧
      l.IsGreedy M (restrict f i false) ∧
      r.IsGreedy M (restrict f i true)

lemma treeTotalVar_le_of_isGreedy {n : ℕ} {M : ℝ} (T : DecisionTree n) (f : (Fin n → Bool) → ℝ)
    (hvalid : T.Valid) (hcomp : ∀ x, T.eval x = f x) (hgreedy : T.IsGreedy M f) :
    treeTotalVar T f ≤ M * totalInf f := by
  induction T generalizing f with
  | leaf b =>
    have hf : f = fun _ => if b then (-1 : ℝ) else 1 := funext (fun x => (hcomp x).symm)
    rw [hf, const_totalInf]; unfold treeTotalVar; simp
  | branch i l r ihl ihr =>
    obtain ⟨hlno, hrno, hlval, hrval⟩ := hvalid
    obtain ⟨hroot, hgl, hgr⟩ := hgreedy
    have hcomp0 : ∀ x, l.eval x = restrict f i false x := by
      intro x
      have h1 := hcomp (Function.update x i false)
      simp only [DecisionTree.eval, Function.update_self, Bool.false_eq_true, ↓reduceIte] at h1
      rw [DecisionTree.eval_update_of_noQuery hlno] at h1; exact h1
    have hcomp1 : ∀ x, r.eval x = restrict f i true x := by
      intro x
      have h1 := hcomp (Function.update x i true)
      simp only [DecisionTree.eval, Function.update_self, ↓reduceIte] at h1
      rw [DecisionTree.eval_update_of_noQuery hrno] at h1; exact h1
    rw [treeTotalVar, totalInf_split f i]
    have h0 := ihl (restrict f i false) hlval hcomp0 hgl
    have h1 := ihr (restrict f i true) hrval hcomp1 hgr
    linarith

/-- **Theorem 2 (Hereditary Max-Influence Meta-Theorem, given greedy tree)**:
If a non-constant Boolean function `f` (`totalInf f > 0`) admits a valid decision tree `T`
with `Var(f_v) ≤ M * Inf_{i_v}(f_v)` at every internal node (`M ≥ 1`), then
`H(f̂^2) ≤ (log_2 M + 2 + 3 / ln 2) * I(f)`. -/
theorem hereditary_max_inf_fei_bound {n : ℕ} {M : ℝ} (hM : 1 ≤ M)
    (T : DecisionTree n) (f : (Fin n → Bool) → ℝ)
    (hf : IsBoolean f) (hvalid : T.Valid) (hcomp : ∀ x, T.eval x = f x)
    (hgreedy : T.IsGreedy M f) (hIpos : 0 < totalInf f) :
    fourierEntropy f ≤ (Real.log M / Real.log 2 + 2 + 3 / Real.log 2) * totalInf f := by
  have htree := total_tree_variance_fei_bound T f hf hvalid hcomp
  have hIV : totalInf f ≤ treeTotalVar T f := totalInf_le_treeTotalVar T f hvalid hcomp
  have hVM : treeTotalVar T f ≤ M * totalInf f := treeTotalVar_le_of_isGreedy T f hvalid hcomp hgreedy
  rcases eq_or_lt_of_le hIV with heq | hlt
  · rw [← heq, div_self hIpos.ne', h2_one, mul_zero, add_zero] at htree
    have hlogM : 0 ≤ Real.log M / Real.log 2 :=
      div_nonneg (Real.log_nonneg hM) (Real.log_pos (by norm_num)).le
    have h1 : 0 < 1 / Real.log 2 := div_pos one_pos (Real.log_pos (by norm_num))
    have hcoef : 2 + 2 / Real.log 2 ≤ Real.log M / Real.log 2 + 2 + 3 / Real.log 2 := by
      have : 2 / Real.log 2 + 1 / Real.log 2 = 3 / Real.log 2 := by ring
      linarith
    nlinarith
  · have hstep := hereditary_max_inf_fei_step hIpos hlt hVM
    unfold h2 hNat at htree
    linarith

/-- Transitive closure of coordinate restrictions. -/
inductive IsRestriction {n : ℕ} : ((Fin n → Bool) → ℝ) → ((Fin n → Bool) → ℝ) → Prop where
  | refl (f) : IsRestriction f f
  | step {f g} (i : Fin n) (b : Bool) : IsRestriction f g → IsRestriction f (restrict g i b)

/-- Hereditary max-influence hypothesis: every non-constant restriction `g` of `f`
has a coordinate `i` with `Var g ≤ M * Inf g i`. -/
def HereditaryMaxInf {n : ℕ} (M : ℝ) (f : (Fin n → Bool) → ℝ) : Prop :=
  ∀ g, IsRestriction f g → 0 < Var g → ∃ i : Fin n, Var g ≤ M * Inf g i

/-- Coordinate `i` has zero influence if `g` does not depend on `i`. -/
lemma inf_eq_zero_of_indep {n : ℕ} {g : (Fin n → Bool) → ℝ} {i : Fin n}
    (hindep : ∀ x b, g (Function.update x i b) = g x) : Inf g i = 0 := by
  unfold Inf
  refine Finset.sum_eq_zero ?_
  intro S hS
  have hi : i ∈ S := (Finset.mem_filter.mp hS).2
  have hhat : fHat g S = 0 := by
    unfold fHat
    suffices hsum : ∑ x : Fin n → Bool, g x * chi S x = 0 by rw [hsum, mul_zero]
    have hpair : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ¬ x i = false), g x * chi S x =
        -(∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = false), g x * chi S x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nbij (fun x => Function.update x i false) ?_ ?_ ?_ ?_
      · intro x _; simp
      · intro x hx y hy hxy
        have hx' : x i = true := by
          have := (Finset.mem_filter.mp hx).2; cases h : x i <;> simp_all
        have hy' : y i = true := by
          have := (Finset.mem_filter.mp hy).2; cases h : y i <;> simp_all
        funext j
        by_cases hji : j = i
        · subst hji; exact hx'.trans hy'.symm
        · have := congr_fun hxy j; simpa [Function.update_of_ne hji] using this
      · intro y hy
        refine ⟨Function.update y i true, by simp [Finset.mem_filter], ?_⟩
        have hyf : y i = false := (Finset.mem_filter.mp hy).2
        funext j
        by_cases hji : j = i
        · subst hji; simp [hyf]
        · simp [Function.update_of_ne hji]
      · intro x hx
        have hxt : x i = true := by
          have := (Finset.mem_filter.mp hx).2; cases h : x i <;> simp_all
        have hgx : g (Function.update x i false) = g x := hindep x false
        have hS' : S = insert i (S.erase i) := (Finset.insert_erase hi).symm
        rw [hS', hgx]; unfold chi
        rw [Finset.prod_insert (Finset.notMem_erase i S),
            Finset.prod_insert (Finset.notMem_erase i S)]
        have hrest : ∏ j ∈ S.erase i, (if Function.update x i false j then (-1 : ℝ) else 1) =
            ∏ j ∈ S.erase i, (if x j then (-1 : ℝ) else 1) :=
          Finset.prod_congr rfl (fun j hj => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
        rw [hrest, Function.update_self, hxt]; simp
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n → Bool => x i = false)]
    linarith
  rw [hhat, zero_pow two_ne_zero]

/-- A Boolean function with `Var g = 0` is constant (`±1`). -/
lemma isConst_of_var_eq_zero {n : ℕ} {g : (Fin n → Bool) → ℝ} (hg : IsBoolean g) (hvar : Var g = 0) :
    ∃ b : Bool, ∀ x, g x = if b then (-1 : ℝ) else 1 := by
  have hp := parseval_boolean hg
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))] at hp
  have hset : Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅) = Finset.univ.erase ∅ := by
    ext S; simp
  have hvar' : ∑ S ∈ Finset.univ.erase ∅, (fHat g S) ^ 2 = 0 := by
    unfold Var at hvar
    rwa [hset] at hvar
  have hhat0 : (fHat g ∅) ^ 2 = 1 := by linarith
  have hpm : fHat g ∅ = 1 ∨ fHat g ∅ = -1 := sq_eq_one_iff.mp hhat0
  have havg : fHat g ∅ = (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, g x := by
    unfold fHat chi; simp
  rcases hpm with h1 | hm1
  · refine ⟨false, fun x => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hsum : ∑ y : Fin n → Bool, (1 - g y) = 0 := by
      have hcard : (∑ _ : Fin n → Bool, (1 : ℝ)) = (2 : ℝ) ^ n := by
        simp [Finset.sum_const, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have hsumg : ∑ y : Fin n → Bool, g y = (2 : ℝ) ^ n := by
        rw [h1] at havg
        have h2ne : ((2 : ℝ) ^ n) ≠ 0 := by positivity
        rw [inv_pow] at havg
        field_simp [h2ne] at havg
        linarith
      rw [Finset.sum_sub_distrib, hcard, hsumg, sub_self]
    have hnonneg : ∀ y ∈ (Finset.univ : Finset (Fin n → Bool)), 0 ≤ 1 - g y := fun y _ => by
      rcases hg y with hy | hy <;> rw [hy] <;> norm_num
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum x (Finset.mem_univ x)
    linarith
  · refine ⟨true, fun x => ?_⟩
    simp only [↓reduceIte]
    have hsum : ∑ y : Fin n → Bool, (1 + g y) = 0 := by
      have hcard : (∑ _ : Fin n → Bool, (1 : ℝ)) = (2 : ℝ) ^ n := by
        simp [Finset.sum_const, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have hsumg : ∑ y : Fin n → Bool, g y = -((2 : ℝ) ^ n) := by
        rw [hm1] at havg
        have h2ne : ((2 : ℝ) ^ n) ≠ 0 := by positivity
        rw [inv_pow] at havg
        field_simp [h2ne] at havg
        linarith
      rw [Finset.sum_add_distrib, hcard, hsumg]; ring
    have hnonneg : ∀ y ∈ (Finset.univ : Finset (Fin n → Bool)), 0 ≤ 1 + g y := fun y _ => by
      rcases hg y with hy | hy <;> rw [hy] <;> norm_num
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum x (Finset.mem_univ x)
    linarith

/-- Existence of a valid greedy decision tree from the hereditary max-influence hypothesis. -/
lemma exists_greedy_tree_aux {n : ℕ} {M : ℝ} (hM : 0 < M) :
    ∀ k : ℕ, ∀ (S : Finset (Fin n)) (g : (Fin n → Bool) → ℝ),
      (Finset.univ \ S).card ≤ k →
      IsBoolean g →
      (∀ i ∈ S, ∀ x b, g (Function.update x i b) = g x) →
      HereditaryMaxInf M g →
      ∃ T : DecisionTree n,
        T.Valid ∧ (∀ i ∈ S, T.NoQuery i) ∧ (∀ x, T.eval x = g x) ∧ T.IsGreedy M g := by
  intro k
  induction k with
  | zero =>
    intro S g hcard hg hindep _
    have hS_univ : S = Finset.univ := by
      have hempty : Finset.univ \ S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      ext i; simp only [Finset.mem_univ, iff_true]
      by_contra hi
      have : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hempty] at this; exact Finset.notMem_empty i this
    have hconst : ∀ x, g x = g (fun _ => false) := by
      intro x
      have hrec : ∀ (U : Finset (Fin n)) (y : Fin n → Bool),
          (∀ j ∈ U, y j = x j) → (∀ j ∉ U, y j = false) → g y = g (fun _ => false) := by
        intro U
        induction U using Finset.induction_on with
        | empty =>
          intro y _ hfalse
          have hy : y = fun _ => false := funext (fun j => hfalse j (Finset.notMem_empty j))
          rw [hy]
        | @insert j U hjU ih =>
          intro y hU hnotU
          have h1 : g y = g (Function.update y j false) := (hindep j (by rw [hS_univ]; exact Finset.mem_univ j) y false).symm
          rw [h1]
          refine ih (Function.update y j false) ?_ ?_
          · intro r hr
            have hrne : r ≠ j := fun h => hjU (h ▸ hr)
            rw [Function.update_of_ne hrne]
            exact hU r (Finset.mem_insert_of_mem hr)
          · intro r hr
            by_cases hrj : r = j
            · subst hrj; simp
            · rw [Function.update_of_ne hrj]
              exact hnotU r (fun h => by rcases Finset.mem_insert.mp h with rfl | h' <;> contradiction)
      exact hrec Finset.univ x (fun _ _ => rfl) (fun _ h => absurd (Finset.mem_univ _) h)
    rcases hg (fun _ => false) with h1 | hm1
    · refine ⟨.leaf false, trivial, fun _ _ => trivial, fun x => ?_, trivial⟩
      simp [DecisionTree.eval, hconst x, h1]
    · refine ⟨.leaf true, trivial, fun _ _ => trivial, fun x => ?_, trivial⟩
      simp [DecisionTree.eval, hconst x, hm1]
  | succ k ih =>
    intro S g hcard hg hindep hhered
    rcases eq_or_lt_of_le (var_nonneg g) with hvar0 | hvar_pos
    · obtain ⟨b, hb⟩ := isConst_of_var_eq_zero hg hvar0.symm
      exact ⟨.leaf b, trivial, fun _ _ => trivial, fun x => (hb x).symm, trivial⟩
    · obtain ⟨i, hi_bound⟩ := hhered g (.refl g) hvar_pos
      have hi_not_mem : i ∉ S := by
        intro hiS
        have hinf0 : Inf g i = 0 := inf_eq_zero_of_indep (hindep i hiS)
        rw [hinf0, mul_zero] at hi_bound
        linarith
      have hcard' : (Finset.univ \ insert i S).card ≤ k := by
        have hmem : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi_not_mem⟩
        have hsub : Finset.univ \ insert i S = (Finset.univ \ S).erase i := by
          ext j; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
        rw [hsub, Finset.card_erase_of_mem hmem]
        omega
      have hindep_r : ∀ b : Bool, ∀ j ∈ insert i S, ∀ x c,
          restrict g i b (Function.update x j c) = restrict g i b x := by
        intro b j hj x c
        rcases Finset.mem_insert.mp hj with rfl | hjS
        · unfold restrict; rw [Function.update_idem]
        · unfold restrict
          have hne : j ≠ i := fun h => hi_not_mem (h ▸ hjS)
          rw [Function.update_comm hne]
          exact hindep j hjS (Function.update x i b) c
      have hhered_r : ∀ b : Bool, HereditaryMaxInf M (restrict g i b) := by
        intro b h hres hvh
        have hres' : IsRestriction g h := by
          clear hvh
          induction hres with
          | refl => exact .step i b (.refl g)
          | step j c _ ih' => exact .step j c ih'
        exact hhered h hres' hvh
      obtain ⟨l, hlval, hlno, hlcomp, hlgreedy⟩ :=
        ih (insert i S) (restrict g i false) hcard' (restrict_isBoolean hg i false)
          (hindep_r false) (hhered_r false)
      obtain ⟨r, hrval, hrno, hrcomp, hrgreedy⟩ :=
        ih (insert i S) (restrict g i true) hcard' (restrict_isBoolean hg i true)
          (hindep_r true) (hhered_r true)
      refine ⟨.branch i l r, ?_, ?_, ?_, ?_⟩
      · exact ⟨hlno i (Finset.mem_insert_self i S), hrno i (Finset.mem_insert_self i S), hlval, hrval⟩
      · intro j hjS
        have hne : i ≠ j := fun h => hi_not_mem (h ▸ hjS)
        exact ⟨hne, hlno j (Finset.mem_insert_of_mem hjS), hrno j (Finset.mem_insert_of_mem hjS)⟩
      · intro x
        unfold DecisionTree.eval
        cases hx : x i
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hlcomp x]; unfold restrict; rw [Function.update_eq_self_iff.mpr hx.symm]
        · simp only [↓reduceIte]
          rw [hrcomp x]; unfold restrict; rw [Function.update_eq_self_iff.mpr hx.symm]
      · exact ⟨hi_bound, hlgreedy, hrgreedy⟩

/-- Poincaré inequality: `Var f ≤ totalInf f` for every Boolean function `f`. -/
lemma var_le_totalInf {n : ℕ} (f : (Fin n → Bool) → ℝ) : Var f ≤ totalInf f := by
  unfold Var totalInf Inf
  have h2 : ∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), (fHat f S) ^ 2 =
      ∑ S : Finset (Fin n), (S.card : ℝ) * (fHat f S) ^ 2 := by
    calc ∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), (fHat f S) ^ 2
        = ∑ i : Fin n, ∑ S : Finset (Fin n), (if i ∈ S then (fHat f S) ^ 2 else 0) := by
            refine Finset.sum_congr rfl (fun i _ => by rw [Finset.sum_filter])
      _ = ∑ S : Finset (Fin n), ∑ i : Fin n, (if i ∈ S then (fHat f S) ^ 2 else 0) := Finset.sum_comm
      _ = ∑ S : Finset (Fin n), (S.card : ℝ) * (fHat f S) ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro S _
            rw [← Finset.sum_filter]
            have hfilt : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
            rw [hfilt, Finset.sum_const, nsmul_eq_mul]
  rw [h2]
  calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅), (fHat f S) ^ 2
      ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅), (S.card : ℝ) * (fHat f S) ^ 2 := by
        refine Finset.sum_le_sum ?_
        intro S hS
        have hne : S ≠ ∅ := (Finset.mem_filter.mp hS).2
        have hcard1 : (1 : ℝ) ≤ (S.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
        nlinarith [sq_nonneg (fHat f S)]
    _ ≤ ∑ S : Finset (Fin n), (S.card : ℝ) * (fHat f S) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun S _ _ => by positivity)

/-- **Theorem 2 (Complete Hereditary Max-Influence Meta-Theorem)**:
If a non-constant Boolean function `f` (`Var f > 0`) satisfies the hereditary max-influence
hypothesis `HereditaryMaxInf M f` (`M ≥ 1`), then there exists a valid greedy decision tree
computing `f`, and hence `H(f̂^2) ≤ (log_2 M + 2 + 3 / ln 2) * I(f)`. -/
theorem hereditary_max_inf_fei_theorem {n : ℕ} {M : ℝ} (hM : 1 ≤ M)
    (f : (Fin n → Bool) → ℝ) (hf : IsBoolean f) (hnonconst : 0 < Var f)
    (hhered : HereditaryMaxInf M f) :
    fourierEntropy f ≤ (Real.log M / Real.log 2 + 2 + 3 / Real.log 2) * totalInf f := by
  obtain ⟨T, hvalid, _, hcomp, hgreedy⟩ :=
    exists_greedy_tree_aux (by linarith : 0 < M) n ∅ f
      (by simp) hf (fun _ h => absurd h (Finset.notMem_empty _)) hhered
  have hIpos : 0 < totalInf f := lt_of_lt_of_le hnonconst (var_le_totalInf f)
  exact hereditary_max_inf_fei_bound hM T f hf hvalid hcomp hgreedy hIpos

end EndToEndDecisionTreeFEI

end FeiVarianceTree
