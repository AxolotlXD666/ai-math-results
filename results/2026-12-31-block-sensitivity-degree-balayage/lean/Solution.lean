module

public import BlockSensitivityDegreeBalayage

public section

/-!
# Half-Quadratic Block Sensitivity Bound `bs(f) <= (1/2) deg(f)^2` (Solution)

Supplies complete, zero-`sorry`, zero-`native_decide` proofs for all 16 headline
theorems declared in `Challenge.lean` by delegating to `BlockSensitivityDegreeBalayage`.
-/

namespace BlockSensitivityDeg

open Finset BigOperators

theorem krawtchouk_disk_bound_thm (b : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∀ j : ℕ, j ≤ b → ‖krawtchoukC b z j‖ ≤ krawtchoukCap b j :=
  krawtchouk_disk_bound b z hz

theorem poly_disk_bound_thm (b d : ℕ) (hd : d ≤ b) (c : Fin (d + 1) → ℝ)
    (hl1 : ∑ j : Fin (d + 1), |c j| ≤ (2 : ℝ) ^ (d - 1))
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖∑ j : Fin (d + 1), (c j : ℂ) * krawtchoukC b z j.val‖ ≤
      krawtchoukCap b d * (2 : ℝ) ^ (d - 1) :=
  poly_disk_bound b d hd c hl1 z hz

theorem mobius_quadruplet_weight_domination_thm (x α : ℝ) (hsin : Real.sin α ≠ 0) :
    ((1 + x ^ 2) / 2) ^ 2 ≤
      ((x ^ 2 + 1) ^ 2 - 4 * x ^ 2 * (Real.cos α) ^ 2) / (4 * (Real.sin α) ^ 2) :=
  mobius_quadruplet_weight_domination x α hsin

theorem spectral_l1_refutation_thm {m : ℕ} (b d : ℕ)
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
    False :=
  spectral_l1_refutation b d ks lam hmom hobj c hl1 hP0 hP1 hPr

theorem refutation_d4_b10_thm (c : Fin 5 → ℝ)
    (hl1 : ∑ j : Fin 5, |c j| ≤ (2 : ℝ) ^ 3)
    (hP0 : ∑ j : Fin 5, c j * (krawtchoukQ 10 0 j.val : ℝ) = 1)
    (hP1 : ∑ j : Fin 5, c j * (krawtchoukQ 10 1 j.val : ℝ) = -1)
    (hP2 : |∑ j : Fin 5, c j * (krawtchoukQ 10 2 j.val : ℝ)| ≤ 1)
    (hP10 : |∑ j : Fin 5, c j * (krawtchoukQ 10 10 j.val : ℝ)| ≤ 1) :
    False :=
  refutation_d4_b10 c hl1 hP0 hP1 hP2 hP10

theorem refutation_d5_b15_thm (c : Fin 6 → ℝ)
    (hl1 : ∑ j : Fin 6, |c j| ≤ (2 : ℝ) ^ 4)
    (hP0 : ∑ j : Fin 6, c j * (krawtchoukQ 15 0 j.val : ℝ) = 1)
    (hP1 : ∑ j : Fin 6, c j * (krawtchoukQ 15 1 j.val : ℝ) = -1)
    (hP2 : |∑ j : Fin 6, c j * (krawtchoukQ 15 2 j.val : ℝ)| ≤ 1)
    (hP14 : |∑ j : Fin 6, c j * (krawtchoukQ 15 14 j.val : ℝ)| ≤ 1)
    (hP15 : |∑ j : Fin 6, c j * (krawtchoukQ 15 15 j.val : ℝ)| ≤ 1) :
    False :=
  refutation_d5_b15 c hl1 hP0 hP1 hP2 hP14 hP15

theorem refutation_d6_b21_thm (c : Fin 7 → ℝ)
    (hl1 : ∑ j : Fin 7, |c j| ≤ (2 : ℝ) ^ 5)
    (hP0 : ∑ j : Fin 7, c j * (krawtchoukQ 21 0 j.val : ℝ) = 1)
    (hP1 : ∑ j : Fin 7, c j * (krawtchoukQ 21 1 j.val : ℝ) = -1)
    (hPr : ∀ r : Fin 5,
      |∑ j : Fin 7, c j * (krawtchoukQ 21 ((![2, 6, 15, 19, 21] : Fin 5 → ℕ) r) j.val : ℝ)| ≤ 1) :
    False :=
  refutation_d6_b21 c hl1 hP0 hP1 hPr

theorem refutation_d7_b27_thm (c : Fin 8 → ℝ)
    (hl1 : ∑ j : Fin 8, |c j| ≤ (2 : ℝ) ^ 6)
    (hP0 : ∑ j : Fin 8, c j * (krawtchoukQ 27 0 j.val : ℝ) = 1)
    (hP1 : ∑ j : Fin 8, c j * (krawtchoukQ 27 1 j.val : ℝ) = -1)
    (hPr : ∀ r : Fin 5,
      |∑ j : Fin 8, c j * (krawtchoukQ 27 ((![2, 6, 21, 25, 27] : Fin 5 → ℕ) r) j.val : ℝ)| ≤ 1) :
    False :=
  refutation_d7_b27 c hl1 hP0 hP1 hPr

end BlockSensitivityDeg

namespace BooleanFourierL1

open Finset BigOperators

theorem boolean_fourier_granularity_thm {n : ℕ} (d : ℕ) (hd : 1 ≤ d)
    (g : (Fin n → Bool) → ℝ)
    (hbool : ∀ x, g x = 1 ∨ g x = -1)
    (hdeg : ∀ S : Finset (Fin n), d < S.card → fourierHat g S = 0) :
    ∀ S : Finset (Fin n), ∃ m : ℤ, (2 : ℝ) ^ (d - 1) * fourierHat g S = (m : ℝ) :=
  boolean_fourier_granularity d hd g hbool hdeg

theorem boolean_fourier_l1_bound_thm {n : ℕ} (d : ℕ) (hd : 1 ≤ d)
    (g : (Fin n → Bool) → ℝ)
    (hbool : ∀ x, g x = 1 ∨ g x = -1)
    (hdeg : ∀ S : Finset (Fin n), d < S.card → fourierHat g S = 0) :
    ∑ S : Finset (Fin n), |fourierHat g S| ≤ (2 : ℝ) ^ (d - 1) :=
  boolean_fourier_l1_bound d hd g hbool hdeg

theorem boolean_symmetrized_poly_disk_bound_thm (b d : ℕ) (hd1 : 1 ≤ d) (hdb : d ≤ b)
    (g : (Fin b → Bool) → ℝ)
    (hbool : ∀ x, g x = 1 ∨ g x = -1)
    (hdeg : ∀ S : Finset (Fin b), d < S.card → fourierHat g S = 0)
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖∑ j : Fin (d + 1), (levelSum g j.val : ℂ) * BlockSensitivityDeg.krawtchoukC b z j.val‖ ≤
      BlockSensitivityDeg.krawtchoukCap b d * (2 : ℝ) ^ (d - 1) :=
  boolean_symmetrized_poly_disk_bound b d hd1 hdb g hbool hdeg z hz

end BooleanFourierL1

namespace Balayage050

open Complex Real Finset BigOperators BlockSensitivityDeg

theorem balayage_degree2_singularity_free_thm (w : ℂ) (hw : w ≠ 0) :
    let z : ℂ := (w + w⁻¹) / 2
    let a : ℂ := (alpha : ℂ)
    z ^ 2 + 1 = (1 / (4 * a)) * (1 + a * w ^ 2) * (1 + a * (w⁻¹) ^ 2) :=
  balayage_degree2_singularity_free w hw

theorem balayage_degree2_unit_circle_cancellation_thm (θ : ℝ) :
    ‖(1 : ℂ) + (alpha : ℂ) * Complex.exp (2 * θ * Complex.I)‖ ^ 2 =
      4 * alpha * (1 + Real.cos θ ^ 2) :=
  balayage_degree2_unit_circle_cancellation θ

theorem balayage_degree2_poisson_identity_thm (θ : ℝ) :
    (1 - alpha ^ 2) / (1 + 2 * alpha * Real.cos (2 * θ) + alpha ^ 2) =
      Real.sqrt 2 / (1 + Real.cos θ ^ 2) :=
  balayage_degree2_poisson_identity θ

theorem balayage_050_ceff_beats_chebyshev_thm :
    (1 / 2 : ℝ) / (1 - (Real.sqrt 2 / 2) * (107 / 1000)) ^ 2 > (5835 / 10000 : ℝ) :=
  balayage_050_ceff_beats_chebyshev

theorem mixed_lagrange_refutation_thm {ι_r ι_c : Type*} [Fintype ι_r] [Fintype ι_c]
    (b d : ℕ) (hd : d ≤ b) (c : Fin (d + 1) → ℝ)
    (hl1 : ∑ j : Fin (d + 1), |c j| ≤ (2 : ℝ) ^ (d - 1))
    (z₀ : ℂ) (hz₀ : ‖z₀‖ ≤ 1)
    (x₀ x₁ : ℂ) (xr : ι_r → ℂ) (zc : ι_c → ℂ) (hzc : ∀ l, ‖zc l‖ ≤ 1)
    (ℓ₀ ℓ₁ : ℂ) (ℓr : ι_r → ℂ) (Lc : ι_c → ℂ)
    (hlag : krawtchoukPoly b d c z₀ =
      ℓ₀ * krawtchoukPoly b d c x₀ + ℓ₁ * krawtchoukPoly b d c x₁ +
      (∑ r : ι_r, ℓr r * krawtchoukPoly b d c (xr r)) +
      (∑ l : ι_c, Lc l * krawtchoukPoly b d c (zc l)))
    (hx₀ : krawtchoukPoly b d c x₀ = 1)
    (hx₁ : krawtchoukPoly b d c x₁ = -1)
    (hxr : ∀ r, ‖krawtchoukPoly b d c (xr r)‖ ≤ 1)
    (hgap : ‖ℓ₀ - ℓ₁‖ - ∑ r : ι_r, ‖ℓr r‖ >
      krawtchoukCap b d * (2 : ℝ) ^ (d - 1) * (1 + ∑ l : ι_c, ‖Lc l‖)) :
    False :=
  mixed_lagrange_refutation b d hd c hl1 z₀ hz₀ x₀ x₁ xr zc hzc ℓ₀ ℓ₁ ℓr Lc hlag hx₀ hx₁ hxr hgap

end Balayage050
