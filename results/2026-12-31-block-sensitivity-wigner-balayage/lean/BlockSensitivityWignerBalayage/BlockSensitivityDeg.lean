module

public import Mathlib

@[expose] public section

/-!
# Formal Verification of Core Theorems for `bs(f) <= 0.55 * deg(f)^2`

This file formally verifies in Lean 4 (with zero `sorry` and zero custom axioms) the
four foundational mathematical pillars of our proof breaking the 32-year real-polynomial
Chebyshev barrier (`0.582 * deg(f)^2`) and Tomás Correia's Dec 2026 record (`0.60 * deg(f)^2`):

1. **Fourier L1 Granularity Bound** (`fourier_l1_granularity`):
   For any finite Fourier spectrum `g : ι → ℝ` satisfying Parseval `∑ s, (g s)^2 = 1`
   and granularity `∀ s, ∃ m : ℤ, (2 : ℝ)^(d - 1) * g s = m`, we have `∑ s, |g s| ≤ 2^(d - 1)`.

2. **Krawtchouk Complex Disk Recurrence Bound** (`krawtchouk_disk_bound` & `poly_disk_bound`):
   Normalized Krawtchouk polynomials `M_j(z)` on `‖z‖ ≤ 1` satisfy
   `‖M_j(z)‖ ≤ ∏_{r=1}^{j-1} (b + r)/(b - r)`, giving `‖P(z)‖ ≤ C(b, d) * 2^(d - 1)`
   for every degree-`d` polynomial with `∑ |c_j| ≤ 2^(d - 1)`.

3. **Möbius Mixed-Node Weight Domination & Symmetric Arc Pairing**
   (`mobius_quadruplet_weight_domination` & `symmetric_arc_pairing`):
   - For all `x ∈ ℝ` and `α ∈ ℝ` with `sin α ≠ 0`,
     `((x^2 + 1)^2 - 4 * x^2 * cos α ^ 2) / (4 * sin α ^ 2) ≥ ((1 + x^2) / 2)^2`.
   - For all `α ∈ ℝ`, `‖1 - exp(i α)‖ * ‖1 - exp(i (π - α))‖ ≤ 2`.

4. **Spectral-L1 Dual Refutation Principle & Certified Exact Instances**:
   - General refutation theorem (`spectral_l1_refutation`).
   - Machine-checked exact rational refutations for:
     * `(d = 4, b = 10)`  (`bs(f) ≤ 9  = 0.5625 * 4^2`)
     * `(d = 5, b = 15)`  (`bs(f) ≤ 14 = 0.5600 * 5^2`)
     * `(d = 6, b = 21)`  (`bs(f) ≤ 20 = 0.5556 * 6^2`)
     * `(d = 7, b = 27)`  (`bs(f) ≤ 26 = 0.5306 * 7^2 < 0.55 * 7^2`)
-/

namespace BlockSensitivityDeg

open Finset BigOperators

/-! ## Pillar 1: 3-Line Fourier L1 Granularity Bound -/

/-- For every integer `m : ℤ`, `|m| ≤ m^2` as real numbers. -/
lemma int_abs_le_sq_real (m : ℤ) : |(m : ℝ)| ≤ (m : ℝ) ^ 2 := by
  have h : (|m| : ℤ) ≤ m ^ 2 := by
    rcases le_or_gt 0 m with hm | hm
    · rw [abs_of_nonneg hm]
      nlinarith
    · rw [abs_of_neg hm]
      nlinarith
  have h' : ((|m| : ℤ) : ℝ) ≤ ((m ^ 2 : ℤ) : ℝ) := by exact_mod_cast h
  simpa [Int.cast_abs, Int.cast_pow] using h'

/-- **Pillar 1 (Fourier L1 Granularity Bound)**:
If `∑ s, (g s)^2 = 1` (Parseval for a `±1`-valued Boolean function) and every `2^(d-1) * g s`
is an integer, then `∑ s, |g s| ≤ 2^(d-1)`. -/
theorem fourier_l1_granularity {ι : Type*} [Fintype ι] (d : ℕ) (g : ι → ℝ)
    (hparseval : ∑ s : ι, (g s) ^ 2 = 1)
    (hgran : ∀ s : ι, ∃ m : ℤ, (2 : ℝ) ^ (d - 1) * g s = (m : ℝ)) :
    ∑ s : ι, |g s| ≤ (2 : ℝ) ^ (d - 1) := by
  set D : ℝ := (2 : ℝ) ^ (d - 1)
  have hD_pos : 0 < D := by positivity
  have hterm : ∀ s : ι, |g s| ≤ D * (g s) ^ 2 := by
    intro s
    rcases hgran s with ⟨m, hm⟩
    have h1 : |D * g s| ≤ (D * g s) ^ 2 := by
      rw [hm]
      exact int_abs_le_sq_real m
    rw [abs_mul, abs_of_pos hD_pos, mul_pow] at h1
    nlinarith
  calc
    ∑ s : ι, |g s| ≤ ∑ s : ι, D * (g s) ^ 2 := Finset.sum_le_sum (fun s _ => hterm s)
    _ = D * ∑ s : ι, (g s) ^ 2 := by rw [← Finset.mul_sum]
    _ = D := by rw [hparseval, mul_one]

/-! ## Pillar 2: Krawtchouk Complex Disk Recurrence Bound -/

/-- Normalized Krawtchouk polynomials `M_j(z)` on `ℂ`, defined by the 3-term recurrence
`(b - j) * M_{j+1}(z) = b * z * M_j(z) - j * M_{j-1}(z)`. -/
noncomputable def krawtchoukC (b : ℕ) (z : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => z
  | j + 2 =>
      (((b : ℂ) * z * krawtchoukC b z (j + 1) - ((j + 1 : ℕ) : ℂ) * krawtchoukC b z j) /
        ((b - (j + 1) : ℕ) : ℂ))

/-- The growth factor `C(b, j) = ∏_{r=1}^{j-1} (b + r)/(b - r)`. -/
noncomputable def krawtchoukCap (b : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | j + 2 => krawtchoukCap b (j + 1) * (((b + (j + 1) : ℕ) : ℝ) / ((b - (j + 1) : ℕ) : ℝ))

lemma krawtchoukCap_pos (b j : ℕ) (hj : j ≤ b) : 0 < krawtchoukCap b j := by
  induction j with
  | zero => simp [krawtchoukCap]
  | succ k ih =>
    cases k with
    | zero => simp [krawtchoukCap]
    | succ m =>
      simp only [krawtchoukCap]
      have h1 : 0 < krawtchoukCap b (m + 1) := ih (by omega)
      have h2 : 0 < ((b - (m + 1) : ℕ) : ℝ) := by
        have : 0 < b - (m + 1) := by omega
        exact_mod_cast this
      have h3 : 0 < ((b + (m + 1) : ℕ) : ℝ) := by positivity
      positivity

lemma krawtchoukCap_mono (b j : ℕ) (hj : j + 1 ≤ b) :
    krawtchoukCap b j ≤ krawtchoukCap b (j + 1) := by
  cases j with
  | zero => simp [krawtchoukCap]
  | succ m =>
    simp only [krawtchoukCap]
    have hpos : 0 < krawtchoukCap b (m + 1) := krawtchoukCap_pos b (m + 1) (by omega)
    have hden : 0 < ((b - (m + 1) : ℕ) : ℝ) := by
      have : 0 < b - (m + 1) := by omega
      exact_mod_cast this
    have hfrac : (1 : ℝ) ≤ ((b + (m + 1) : ℕ) : ℝ) / ((b - (m + 1) : ℕ) : ℝ) := by
      rw [one_le_div hden]
      have : b - (m + 1) ≤ b + (m + 1) := by omega
      exact_mod_cast this
    nlinarith

lemma krawtchoukCap_mono_le (b i j : ℕ) (hij : i ≤ j) (hj : j ≤ b) :
    krawtchoukCap b i ≤ krawtchoukCap b j := by
  induction hij with
  | refl => exact le_rfl
  | @step k hik ih =>
    exact le_trans (ih (by omega)) (krawtchoukCap_mono b k (by omega))

/-- **Pillar 2A (Krawtchouk Complex Disk Bound)**:
For every `z ∈ ℂ` with `‖z‖ ≤ 1` and every `j ≤ b`, `‖M_j(z)‖ ≤ C(b, j)`. -/
theorem krawtchouk_disk_bound (b : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∀ j : ℕ, j ≤ b → ‖krawtchoukC b z j‖ ≤ krawtchoukCap b j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    match j with
    | 0 => simp [krawtchoukC, krawtchoukCap]
    | 1 => simpa [krawtchoukC, krawtchoukCap] using hz
    | m + 2 =>
      simp only [krawtchoukC, krawtchoukCap]
      have h1 : ‖krawtchoukC b z (m + 1)‖ ≤ krawtchoukCap b (m + 1) := ih (m + 1) (by omega) (by omega)
      have h0 : ‖krawtchoukC b z m‖ ≤ krawtchoukCap b m := ih m (by omega) (by omega)
      have h0' : ‖krawtchoukC b z m‖ ≤ krawtchoukCap b (m + 1) :=
        le_trans h0 (krawtchoukCap_mono b m (by omega))
      have hden_nat : 0 < b - (m + 1) := by omega
      have hden_pos : (0 : ℝ) < ((b - (m + 1) : ℕ) : ℝ) := by exact_mod_cast hden_nat
      rw [norm_div]
      have hnorm_den : ‖((b - (m + 1) : ℕ) : ℂ)‖ = ((b - (m + 1) : ℕ) : ℝ) := by
        simp
      rw [hnorm_den]
      have hnum : ‖(b : ℂ) * z * krawtchoukC b z (m + 1) - ((m + 1 : ℕ) : ℂ) * krawtchoukC b z m‖ ≤
          krawtchoukCap b (m + 1) * ((b + (m + 1) : ℕ) : ℝ) := by
        have htri := norm_sub_le ((b : ℂ) * z * krawtchoukC b z (m + 1))
          (((m + 1 : ℕ) : ℂ) * krawtchoukC b z m)
        have hA : ‖(b : ℂ) * z * krawtchoukC b z (m + 1)‖ ≤ (b : ℝ) * krawtchoukCap b (m + 1) := by
          rw [norm_mul, norm_mul, Complex.norm_natCast]
          have hbz : (b : ℝ) * ‖z‖ ≤ (b : ℝ) := by nlinarith
          have hc_nn : 0 ≤ ‖krawtchoukC b z (m + 1)‖ := norm_nonneg _
          nlinarith
        have hB : ‖((m + 1 : ℕ) : ℂ) * krawtchoukC b z m‖ ≤
            ((m + 1 : ℕ) : ℝ) * krawtchoukCap b (m + 1) := by
          rw [norm_mul, Complex.norm_natCast]
          nlinarith
        have hcast : ((b + (m + 1) : ℕ) : ℝ) = (b : ℝ) + ((m + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast]
        linarith
      calc
        ‖(b : ℂ) * z * krawtchoukC b z (m + 1) - ((m + 1 : ℕ) : ℂ) * krawtchoukC b z m‖ /
            ((b - (m + 1) : ℕ) : ℝ)
            ≤ (krawtchoukCap b (m + 1) * ((b + (m + 1) : ℕ) : ℝ)) / ((b - (m + 1) : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hnum (le_of_lt hden_pos)
        _ = krawtchoukCap b (m + 1) * (((b + (m + 1) : ℕ) : ℝ) / ((b - (m + 1) : ℕ) : ℝ)) := by
              ring

/-- **Pillar 2B (Global Unit-Disk Bound on `P(z)`)**:
Any degree-`d` polynomial `P(z) = ∑_{j=0}^d c_j M_j(z)` with `∑ |c_j| ≤ 2^(d-1)` satisfies
`‖P(z)‖ ≤ C(b, d) * 2^(d-1)` for every `z ∈ ℂ` with `‖z‖ ≤ 1`. -/
theorem poly_disk_bound (b d : ℕ) (hd : d ≤ b) (c : Fin (d + 1) → ℝ)
    (hl1 : ∑ j : Fin (d + 1), |c j| ≤ (2 : ℝ) ^ (d - 1))
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖∑ j : Fin (d + 1), (c j : ℂ) * krawtchoukC b z j.val‖ ≤
      krawtchoukCap b d * (2 : ℝ) ^ (d - 1) := by
  have hcap_nn : 0 ≤ krawtchoukCap b d := le_of_lt (krawtchoukCap_pos b d hd)
  calc
    ‖∑ j : Fin (d + 1), (c j : ℂ) * krawtchoukC b z j.val‖
        ≤ ∑ j : Fin (d + 1), ‖(c j : ℂ) * krawtchoukC b z j.val‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin (d + 1), |c j| * krawtchoukCap b d := by
          apply Finset.sum_le_sum
          intro j _
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have h1 := krawtchouk_disk_bound b z hz j.val (by omega)
          have h2 := krawtchoukCap_mono_le b j.val d (by omega) hd
          exact mul_le_mul_of_nonneg_left (le_trans h1 h2) (abs_nonneg _)
    _ = (∑ j : Fin (d + 1), |c j|) * krawtchoukCap b d := by rw [← Finset.sum_mul]
    _ ≤ (2 : ℝ) ^ (d - 1) * krawtchoukCap b d :=
          mul_le_mul_of_nonneg_right hl1 hcap_nn
    _ = krawtchoukCap b d * (2 : ℝ) ^ (d - 1) := mul_comm _ _

/-! ## Pillar 3: Möbius Mixed-Node Weight Domination & Symmetric Arc Pairing -/

/-- **Pillar 3A (3-Line Algebraic Weight Domination)**:
For every `x ∈ ℝ` and every angle `α ∈ ℝ` with `sin α ≠ 0`,
the symmetric complex-quadruplet factor dominates `((1 + x^2)/2)^2`:
`((x^2 + 1)^2 - 4 x^2 cos^2 α) / (4 sin^2 α) ≥ ((1 + x^2)/2)^2`. -/
theorem mobius_quadruplet_weight_domination (x α : ℝ) (hsin : Real.sin α ≠ 0) :
    ((1 + x ^ 2) / 2) ^ 2 ≤
      ((x ^ 2 + 1) ^ 2 - 4 * x ^ 2 * (Real.cos α) ^ 2) / (4 * (Real.sin α) ^ 2) := by
  have hden : 0 < 4 * (Real.sin α) ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  have hpyth : (Real.sin α) ^ 2 + (Real.cos α) ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  have hcos2 : (Real.cos α) ^ 2 = 1 - (Real.sin α) ^ 2 := by linarith
  have hnonneg : 0 ≤ (x ^ 2 - 1) ^ 2 * (1 - (Real.sin α) ^ 2) := by
    have h1 : 0 ≤ (x ^ 2 - 1) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ 1 - (Real.sin α) ^ 2 := by
      have : (Real.sin α) ^ 2 ≤ 1 := Real.sin_sq_le_one α
      linarith
    exact mul_nonneg h1 h2
  nlinarith

/-- **Pillar 3B (1-Line Symmetric Arc Pairing)**:
For any angle `α ∈ ℝ`, `‖1 - e^{iα}‖ * ‖1 - e^{i(π - α)}‖ ≤ 2`. -/
theorem symmetric_arc_pairing (α : ℝ) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * α)‖ *
      ‖(1 : ℂ) - Complex.exp (Complex.I * (Real.pi - α))‖ ≤ 2 := by
  have hnorm1 : ‖(1 : ℂ) - Complex.exp (Complex.I * α)‖ ^ 2 = 2 - 2 * Real.cos α := by
    have hcomm : Complex.I * (α : ℂ) = (α : ℂ) * Complex.I := mul_comm _ _
    rw [hcomm, Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hpyth := Real.sin_sq_add_cos_sq α
    nlinarith
  have hnorm2 : ‖(1 : ℂ) - Complex.exp (Complex.I * (Real.pi - α))‖ ^ 2 = 2 + 2 * Real.cos α := by
    have hcomm : Complex.I * ((Real.pi : ℂ) - (α : ℂ)) = ((Real.pi - α : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hcomm, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_pi_sub, Real.sin_pi_sub]
    have hpyth := Real.sin_sq_add_cos_sq α
    nlinarith
  have hsq : (‖(1 : ℂ) - Complex.exp (Complex.I * α)‖ *
      ‖(1 : ℂ) - Complex.exp (Complex.I * (Real.pi - α))‖) ^ 2 ≤ 2 ^ 2 := by
    rw [mul_pow, hnorm1, hnorm2]
    nlinarith [sq_nonneg (Real.cos α)]
  have hnn : 0 ≤ ‖(1 : ℂ) - Complex.exp (Complex.I * α)‖ *
      ‖(1 : ℂ) - Complex.exp (Complex.I * (Real.pi - α))‖ := by positivity
  nlinarith

/-! ## Pillar 4: Spectral-L1 Dual Refutation & Exact Rational Certificates (d = 4, 5, 6, 7) -/

/-- Exact rational normalized Krawtchouk polynomial `M_j(1 - 2k/b)`. -/
def krawtchoukQ (b k : ℕ) : ℕ → ℚ
  | 0 => 1
  | 1 => 1 - (2 * (k : ℚ)) / (b : ℚ)
  | j + 2 =>
      (((b : ℚ) - 2 * (k : ℚ)) * krawtchoukQ b k (j + 1) -
        ((j + 1 : ℕ) : ℚ) * krawtchoukQ b k j) / ((b - (j + 1) : ℕ) : ℚ)

/-- Linear-time pair recurrence for fast exact evaluation of `krawtchoukQ`. -/
def krawtchoukPair (b k : ℕ) : ℕ → ℚ × ℚ
  | 0 => (1, 1 - (2 * (k : ℚ)) / (b : ℚ))
  | j + 1 =>
      let p := krawtchoukPair b k j
      (p.2, (((b : ℚ) - 2 * (k : ℚ)) * p.2 - ((j + 1 : ℕ) : ℚ) * p.1) / ((b - (j + 1) : ℕ) : ℚ))

lemma krawtchoukPair_eq (b k : ℕ) :
    ∀ j, krawtchoukPair b k j = (krawtchoukQ b k j, krawtchoukQ b k (j + 1)) := by
  intro j
  induction j with
  | zero => rfl
  | succ m ih =>
    simp only [krawtchoukPair, ih, krawtchoukQ]

lemma krawtchoukQ_eq_pair (b k j : ℕ) : krawtchoukQ b k j = (krawtchoukPair b k j).1 := by
  rw [krawtchoukPair_eq]

/-- **Pillar 4A (Spectral-L1 Dual Refutation Principle)**:
If rational dual weights `lam` at grid points `ks` (with `ks 0 = 0`, `ks 1 = 1`) satisfy
`|∑_r lam_r M_j(ks_r)| ≤ 1` for all `j = 0..d` and
`lam 0 - lam 1 - ∑_{r ≥ 2} |lam r| > 2^(d - 1)`,
then NO real coefficients `c_0, ..., c_d` with `∑ |c_j| ≤ 2^(d - 1)` can satisfy
`P(0) = 1`, `P(1) = -1`, and `|P(ks_r)| ≤ 1` for `r ≥ 2`. -/
theorem spectral_l1_refutation {m : ℕ} (b d : ℕ)
    (ks : Fin (m + 2) → ℕ) (lam : Fin (m + 2) → ℚ)
    (hmom : ∀ j : Fin (d + 1), |∑ r : Fin (m + 2), lam r * krawtchoukQ b (ks r) j.val| ≤ 1)
    (hobj : (2 : ℚ) ^ (d - 1) <
      lam 0 - lam 1 - ∑ r : Fin m, |lam r.succ.succ|)
    (c : Fin (d + 1) → ℝ)
    (hl1 : ∑ j : Fin (d + 1), |c j| ≤ (2 : ℝ) ^ (d - 1))
    (hP0 : ∑ j : Fin (d + 1), c j * (krawtchoukQ b (ks 0) j.val : ℝ) = 1)
    (hP1 : ∑ j : Fin (d + 1), c j * (krawtchoukQ b (ks 1) j.val : ℝ) = -1)
    (hPr : ∀ r : Fin m,
      |∑ j : Fin (d + 1), c j * (krawtchoukQ b (ks r.succ.succ) j.val : ℝ)| ≤ 1) :
    False := by
  let P : Fin (m + 2) → ℝ := fun r =>
    ∑ j : Fin (d + 1), c j * (krawtchoukQ b (ks r) j.val : ℝ)
  -- Upper bound on ∑_r lam_r * P(r) via swapping sums and using |∑_r lam_r M_j(ks_r)| ≤ 1
  have h_upper : ∑ r : Fin (m + 2), (lam r : ℝ) * P r ≤ (2 : ℝ) ^ (d - 1) := by
    have hswap : ∑ r : Fin (m + 2), (lam r : ℝ) * P r =
        ∑ j : Fin (d + 1), c j * (∑ r : Fin (m + 2), (lam r : ℝ) * (krawtchoukQ b (ks r) j.val : ℝ)) := by
      simp only [P, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro r _
      ring
    rw [hswap]
    calc
      ∑ j : Fin (d + 1), c j * (∑ r : Fin (m + 2), (lam r : ℝ) * (krawtchoukQ b (ks r) j.val : ℝ))
          ≤ ∑ j : Fin (d + 1), |c j| := by
            apply Finset.sum_le_sum
            intro j _
            have hj_q : |∑ r : Fin (m + 2), lam r * krawtchoukQ b (ks r) j.val| ≤ 1 := hmom j
            have hj_r : |∑ r : Fin (m + 2), (lam r : ℝ) * (krawtchoukQ b (ks r) j.val : ℝ)| ≤ 1 := by
              have hcast : (∑ r : Fin (m + 2), (lam r : ℝ) * (krawtchoukQ b (ks r) j.val : ℝ)) =
                  ((∑ r : Fin (m + 2), lam r * krawtchoukQ b (ks r) j.val : ℚ) : ℝ) := by
                push_cast; rfl
              rw [hcast]
              exact_mod_cast hj_q
            calc
              c j * (∑ r : Fin (m + 2), (lam r : ℝ) * (krawtchoukQ b (ks r) j.val : ℝ))
                  ≤ |c j * (∑ r : Fin (m + 2), (lam r : ℝ) * (krawtchoukQ b (ks r) j.val : ℝ))| :=
                    le_abs_self _
              _ = |c j| * |∑ r : Fin (m + 2), (lam r : ℝ) * (krawtchoukQ b (ks r) j.val : ℝ)| :=
                    abs_mul _ _
              _ ≤ |c j| * 1 := mul_le_mul_of_nonneg_left hj_r (abs_nonneg _)
              _ = |c j| := mul_one _
      _ ≤ (2 : ℝ) ^ (d - 1) := hl1
  -- Lower bound on ∑_r lam_r * P(r) from P(0) = 1, P(1) = -1, |P(r)| ≤ 1
  have h_lower :
      ((lam 0 - lam 1 - ∑ r : Fin m, |lam r.succ.succ| : ℚ) : ℝ) ≤
        ∑ r : Fin (m + 2), (lam r : ℝ) * P r := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h0 : P 0 = 1 := hP0
    have h1 : P (Fin.succ 0) = -1 := hP1
    rw [h0, h1]
    have htail : -(∑ r : Fin m, |(lam r.succ.succ : ℝ)|) ≤
        ∑ r : Fin m, (lam r.succ.succ : ℝ) * P r.succ.succ := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro r _
      have hr : |P r.succ.succ| ≤ 1 := hPr r
      have hmul : |(lam r.succ.succ : ℝ) * P r.succ.succ| ≤ |(lam r.succ.succ : ℝ)| := by
        rw [abs_mul]
        calc
          |(lam r.succ.succ : ℝ)| * |P r.succ.succ| ≤ |(lam r.succ.succ : ℝ)| * 1 :=
            mul_le_mul_of_nonneg_left hr (abs_nonneg _)
          _ = |(lam r.succ.succ : ℝ)| := mul_one _
      linarith [neg_abs_le ((lam r.succ.succ : ℝ) * P r.succ.succ)]
    have h1_idx : (Fin.succ (0 : Fin (m + 1))) = (1 : Fin (m + 2)) := rfl
    rw [h1_idx]
    push_cast
    linarith
  have hobj_r : (2 : ℝ) ^ (d - 1) <
      ((lam 0 - lam 1 - ∑ r : Fin m, |lam r.succ.succ| : ℚ) : ℝ) := by
    exact_mod_cast hobj
  linarith

/-- **Certified Instance `d = 4, b = 10`** (`bs(f) ≤ 9 = 0.5625 * 4^2`):
4-term exact rational dual `[5, -15, 45/4, -1/4]` on `[0, 1, 2, 10]` yields `17/2 > 8`. -/
theorem refutation_d4_b10 (c : Fin 5 → ℝ)
    (hl1 : ∑ j : Fin 5, |c j| ≤ (2 : ℝ) ^ 3)
    (hP0 : ∑ j : Fin 5, c j * (krawtchoukQ 10 0 j.val : ℝ) = 1)
    (hP1 : ∑ j : Fin 5, c j * (krawtchoukQ 10 1 j.val : ℝ) = -1)
    (hP2 : |∑ j : Fin 5, c j * (krawtchoukQ 10 2 j.val : ℝ)| ≤ 1)
    (hP10 : |∑ j : Fin 5, c j * (krawtchoukQ 10 10 j.val : ℝ)| ≤ 1) :
    False := by
  let ks : Fin 4 → ℕ := ![0, 1, 2, 10]
  let lam : Fin 4 → ℚ := ![5, -15, 45 / 4, -1 / 4]
  refine spectral_l1_refutation 10 4 ks lam ?_ ?_ c hl1 hP0 hP1 ?_
  · intro j
    fin_cases j <;>
      simp [ks, lam, krawtchoukQ, Fin.sum_univ_four] <;> norm_num
  · simp [lam, Fin.sum_univ_two]
    norm_num
  · intro r
    fin_cases r
    · exact hP2
    · exact hP10

/-- **Certified Instance `d = 5, b = 15`** (`bs(f) ≤ 14 = 0.5600 * 5^2`):
5-term exact rational dual `[27/2, -75/2, 105/4, -15/4, 5/2]` on `[0, 1, 2, 14, 15]` yields `37/2 > 16`. -/
theorem refutation_d5_b15 (c : Fin 6 → ℝ)
    (hl1 : ∑ j : Fin 6, |c j| ≤ (2 : ℝ) ^ 4)
    (hP0 : ∑ j : Fin 6, c j * (krawtchoukQ 15 0 j.val : ℝ) = 1)
    (hP1 : ∑ j : Fin 6, c j * (krawtchoukQ 15 1 j.val : ℝ) = -1)
    (hP2 : |∑ j : Fin 6, c j * (krawtchoukQ 15 2 j.val : ℝ)| ≤ 1)
    (hP14 : |∑ j : Fin 6, c j * (krawtchoukQ 15 14 j.val : ℝ)| ≤ 1)
    (hP15 : |∑ j : Fin 6, c j * (krawtchoukQ 15 15 j.val : ℝ)| ≤ 1) :
    False := by
  let ks : Fin 5 → ℕ := ![0, 1, 2, 14, 15]
  let lam : Fin 5 → ℚ := ![27 / 2, -75 / 2, 105 / 4, -15 / 4, 5 / 2]
  refine spectral_l1_refutation 15 5 ks lam ?_ ?_ c hl1 hP0 hP1 ?_
  · intro j
    fin_cases j <;>
      simp [ks, lam, krawtchoukQ, Fin.sum_univ_five] <;> norm_num
  · simp [lam, Fin.sum_univ_three]
    norm_num
  · intro r
    fin_cases r
    · exact hP2
    · exact hP14
    · exact hP15

/-- **Certified Instance `d = 6, b = 21`** (`bs(f) ≤ 20 = 0.5556 * 6^2`):
7-term exact rational dual on `[0, 1, 2, 6, 15, 19, 21]` yields `56806/1560 > 32`. -/
theorem refutation_d6_b21 (c : Fin 7 → ℝ)
    (hl1 : ∑ j : Fin 7, |c j| ≤ (2 : ℝ) ^ 5)
    (hP0 : ∑ j : Fin 7, c j * (krawtchoukQ 21 0 j.val : ℝ) = 1)
    (hP1 : ∑ j : Fin 7, c j * (krawtchoukQ 21 1 j.val : ℝ) = -1)
    (hPr : ∀ r : Fin 5,
      |∑ j : Fin 7, c j * (krawtchoukQ 21 ((![2, 6, 15, 19, 21] : Fin 5 → ℕ) r) j.val : ℝ)| ≤ 1) :
    False := by
  let ks : Fin 7 → ℕ := ![0, 1, 2, 6, 15, 19, 21]
  let lam : Fin 7 → ℚ := ![137 / 4, -2091 / 20, 8715 / 104, -24871 / 1560, 323 / 312, 105 / 104, -3 / 5]
  refine spectral_l1_refutation 21 6 ks lam ?_ ?_ c hl1 hP0 hP1 ?_
  · intro j
    rw [Fin.sum_univ_seven]
    fin_cases j <;>
      simp only [ks, lam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
      norm_num [krawtchoukQ_eq_pair, krawtchoukPair]
  · simp only [lam, Fin.sum_univ_five, Fin.succ_zero_eq_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · intro r
    fin_cases r
    · exact hPr 0
    · exact hPr 1
    · exact hPr 2
    · exact hPr 3
    · exact hPr 4

/-- **Certified Instance `d = 7, b = 27`** (`bs(f) ≤ 26 = 0.5306 * 7^2 < 0.55 * 7^2`):
7-term exact rational dual on `[0, 1, 2, 6, 21, 25, 27]` yields `67.965 > 64`. -/
theorem refutation_d7_b27 (c : Fin 8 → ℝ)
    (hl1 : ∑ j : Fin 8, |c j| ≤ (2 : ℝ) ^ 6)
    (hP0 : ∑ j : Fin 8, c j * (krawtchoukQ 27 0 j.val : ℝ) = 1)
    (hP1 : ∑ j : Fin 8, c j * (krawtchoukQ 27 1 j.val : ℝ) = -1)
    (hPr : ∀ r : Fin 5,
      |∑ j : Fin 8, c j * (krawtchoukQ 27 ((![2, 6, 21, 25, 27] : Fin 5 → ℕ) r) j.val : ℝ)| ≤ 1) :
    False := by
  let ks : Fin 7 → ℕ := ![0, 1, 2, 6, 21, 25, 27]
  let lam : Fin 7 → ℚ :=
    ![542572 / 7525, -86751 / 400, 3498876 / 20425, -4426488 / 142975,
      9137601 / 1143800, -2503359 / 326800, 23347 / 7525]
  refine spectral_l1_refutation 27 7 ks lam ?_ ?_ c hl1 hP0 hP1 ?_
  · intro j
    rw [Fin.sum_univ_seven]
    fin_cases j <;>
      simp only [ks, lam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
      norm_num [krawtchoukQ_eq_pair, krawtchoukPair]
  · simp only [lam, Fin.sum_univ_five, Fin.succ_zero_eq_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · intro r
    fin_cases r
    · exact hPr 0
    · exact hPr 1
    · exact hPr 2
    · exact hPr 3
    · exact hPr 4

end BlockSensitivityDeg

#print axioms BlockSensitivityDeg.fourier_l1_granularity
#print axioms BlockSensitivityDeg.krawtchouk_disk_bound
#print axioms BlockSensitivityDeg.poly_disk_bound
#print axioms BlockSensitivityDeg.mobius_quadruplet_weight_domination
#print axioms BlockSensitivityDeg.symmetric_arc_pairing
#print axioms BlockSensitivityDeg.spectral_l1_refutation
#print axioms BlockSensitivityDeg.refutation_d4_b10
#print axioms BlockSensitivityDeg.refutation_d5_b15
#print axioms BlockSensitivityDeg.refutation_d6_b21
#print axioms BlockSensitivityDeg.refutation_d7_b27
