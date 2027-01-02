module

public import ChoresEfxInapprox

public section

/-!
# Tighter $\alpha$-EFX Inapproximability for Complement-Free Chores (Solution)

Supplies complete, zero-`sorry`, zero-`native_decide` proofs for all five
headline theorems declared in `Challenge.lean`, importing the full construction
and exhaustive kernel verification from `ChoresEfxInapprox`.
-/

namespace ChoresEfxInapprox

theorem exists_no_alphaEFX_subadditive_sqrt2 :
    ∃ c : Fin 3 → Finset (Fin 8) → ℝ,
      (∀ i : Fin 3, IsNormalized (c i) ∧ IsMonotone (c i) ∧ IsSubadditive (c i)) ∧
      ∀ α : ℝ, α < Real.sqrt 2 →
        ∀ X : Fin 3 → Finset (Fin 8), IsAllocation X → ¬ IsAlphaEFX α c X := by
  refine ⟨cost8, ?_, fun α hα => (no_alphaEFX_subadditive_sqrt2 α hα).2⟩
  exact (no_alphaEFX_subadditive_sqrt2 0 (Real.sqrt_pos.mpr (by norm_num))).1

theorem exists_no_alphaEFX_submodular_sqrt37 :
    ∃ c : Fin 3 → Finset (Fin 9) → ℝ,
      (∀ i : Fin 3, IsNormalized (c i) ∧ IsMonotone (c i) ∧
        IsSubmodular (c i) ∧ IsSubadditive (c i)) ∧
      ∀ α : ℝ, α < (1 + Real.sqrt 37) / 6 →
        ∀ X : Fin 3 → Finset (Fin 9), IsAllocation X → ¬ IsAlphaEFX α c X := by
  have hpos : (0 : ℝ) < (1 + Real.sqrt 37) / 6 := by
    have hsr : (0 : ℝ) < Real.sqrt 37 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  refine ⟨cost9, ?_, fun α hα => (no_alphaEFX_submodular_sqrt37 α hα).2⟩
  exact (no_alphaEFX_submodular_sqrt37 0 hpos).1

theorem exists_no_alphaEFX_submodular_4atom_sqrt3 :
    ∃ c : Fin 3 → Finset (Fin 7) → ℝ,
      (∀ i : Fin 3, IsNormalized (c i) ∧ IsMonotone (c i) ∧
        IsSubmodular (c i) ∧ IsSubadditive (c i)) ∧
      ∀ α : ℝ, α < 2 / Real.sqrt 3 →
        ∀ X : Fin 3 → Finset (Fin 7), IsAllocation X → ¬ IsAlphaEFX α c X := by
  have hpos : (0 : ℝ) < 2 / Real.sqrt 3 :=
    div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  refine ⟨cost7, ?_, fun α hα => (no_alphaEFX_submodular_4atom_sqrt3 α hα).2⟩
  exact (no_alphaEFX_submodular_4atom_sqrt3 0 hpos).1

theorem strictly_monotone_perturbation_thm {m : ℕ} (c : Finset (Fin m) → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hnorm : IsNormalized c) (hmono : IsMonotone c) :
    let c' : Finset (Fin m) → ℝ := fun S => c S + ε * (S.card : ℝ)
    IsNormalized c' ∧ IsStrictlyMonotone c' ∧
    (IsSubmodular c → IsSubmodular c') ∧
    (IsSubadditive c → IsSubadditive c') :=
  strictly_monotone_perturbation c ε hε hnorm hmono

theorem strictly_monotone_alphaEFX_transfer_thm {n m : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (c : Fin n → Finset (Fin m) → ℝ)
    (hmono : ∀ i, IsMonotone (c i))
    (hno : ∀ X : Fin n → Finset (Fin m), IsAllocation X → ¬ IsAlphaEFX α c X) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      let c' : Fin n → Finset (Fin m) → ℝ := fun i S => c i S + ε * (S.card : ℝ)
      (∀ i, IsStrictlyMonotone (c' i)) ∧
      (∀ X : Fin n → Finset (Fin m), IsAllocation X → ¬ IsAlphaEFX α c' X) ∧
      (∀ X : Fin n → Finset (Fin m), IsAllocation X → ¬ IsAlphaEFXPlus α c' X) :=
  strictly_monotone_alphaEFX_transfer hα c hmono hno

end ChoresEfxInapprox
