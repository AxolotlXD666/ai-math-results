module

public import BlockSensitivityWignerBalayage

public section

/-!
# Wigner-Semicircle Degree-4 Balayage-Chebyshev Bound `bs(f) <= 0.49 deg(f)^2` (Solution)

Supplies complete, zero-`sorry`, zero-`native_decide` proofs for all 10 headline
theorems declared in `Challenge.lean` by delegating to `BlockSensitivityWignerBalayage`.
-/

namespace Balayage049

open Complex Real Finset BigOperators

theorem poly_unit_circle_le_l1_thm (d : ℕ) (a : Fin (d + 1) → ℂ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖∑ j : Fin (d + 1), a j * z ^ (j : ℕ)‖ ≤ ∑ j : Fin (d + 1), ‖a j‖ :=
  poly_unit_circle_le_l1 d a z hz

theorem poly_l1_le_sqrt_deg_mul_sup_thm (d : ℕ) (a : Fin (d + 1) → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hsup : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ j : Fin (d + 1), a j * z ^ (j : ℕ)‖ ≤ M) :
    (∑ j : Fin (d + 1), ‖a j‖) ^ 2 ≤ ((d + 1 : ℕ) : ℝ) * M ^ 2 :=
  poly_l1_le_sqrt_deg_mul_sup d a M hM hsup

theorem quadruplet_poly_factorization_thm (w ws : ℂ) (hw : w ≠ 0) (hws : ws ≠ 0) :
    let z : ℂ := (w + w⁻¹) / 2
    let zs : ℂ := (ws + ws⁻¹) / 2
    (z - zs) * (z + zs) * (z - starRingEnd ℂ zs) * (z + starRingEnd ℂ zs) =
      (((‖ws‖ ^ 4 : ℝ) : ℂ) / 16) * quadrupletB ws w * quadrupletB ws w⁻¹ :=
  quadruplet_poly_factorization w ws hw hws

theorem quadruplet_real_coefficients_thm (R ψ : ℝ) (hR : 0 < R) (w : ℂ) :
    quadrupletB ((R : ℂ) * Complex.exp (ψ * Complex.I)) w =
      1 - ((2 * Real.cos (2 * ψ) / R ^ 2 : ℝ) : ℂ) * w ^ 2 + ((1 / R ^ 4 : ℝ) : ℂ) * w ^ 4 :=
  quadruplet_real_coefficients R ψ hR w

theorem quadruplet_poisson_removal_formula_thm (R ψ : ℝ) (hR : 1 < R) :
    ((R ^ 2 - 1) / (R ^ 2 - 2 * R * Real.cos ψ + 1) +
     (R ^ 2 - 1) / (R ^ 2 + 2 * R * Real.cos ψ + 1)) / 2 =
    (R ^ 2 - 1) * (R ^ 2 + 1) / ((R ^ 2 + 1) ^ 2 - 4 * R ^ 2 * Real.cos ψ ^ 2) ∧
    0 < (R ^ 2 - 1) * (R ^ 2 + 1) / ((R ^ 2 + 1) ^ 2 - 4 * R ^ 2 * Real.cos ψ ^ 2) :=
  quadruplet_poisson_removal_formula R ψ hR

theorem semicircle_cdf_values_thm :
    semicircleCDF 0 = 0 ∧
    semicircleCDF (Real.pi / 2) = 1 / 2 ∧
    semicircleCDF Real.pi = 1 :=
  semicircle_cdf_values

theorem semicircle_cdf_deriv_thm (t : ℝ) :
    HasDerivAt semicircleCDF (2 * Real.sin t ^ 2 / Real.pi) t :=
  semicircle_cdf_deriv t

theorem semicircle_cdf_monotone_thm : Monotone semicircleCDF :=
  semicircle_cdf_monotone

theorem balayage_049_ceff_beats_chebyshev_thm (p0 : ℝ) (hp0 : (71474 / 100000 : ℝ) ≤ p0)
    (hp0_le : p0 ≤ 1) :
    (49 / 100 : ℝ) / (1 - (118 / 1000 : ℝ) * p0) ^ 2 > (5838 / 10000 : ℝ) :=
  balayage_049_ceff_beats_chebyshev p0 hp0 hp0_le

theorem balayage_049_above_spectral_l1_floor_thm :
    (58195 / 100000 : ℝ) * (91271 / 100000 : ℝ) ^ 2 < (4848 / 10000 : ℝ) :=
  balayage_049_above_spectral_l1_floor

end Balayage049
