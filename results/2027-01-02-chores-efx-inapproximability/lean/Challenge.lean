module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# Tighter $\alpha$-EFX Inapproximability for Complement-Free Chores (Challenge)

This module contains the small, self-contained mathematical specification for
the three-agent chore $\alpha$-EFX inapproximability theorems and the strictly
monotone linear perturbation transfer theorems.

All definitions follow standard fair division conventions for indivisible chores:
cost functions $c_i : 2^M \to \mathbb{R}$ are normalized ($c_i(\emptyset) = 0$),
monotone, and either subadditive or submodular; complete allocations partition
all $m$ chores among $n$ agents (empty bundles permitted); and an allocation is
$\alpha$-EFX if removing any single chore from an agent's bundle leaves a cost
at most $\alpha$ times that agent's cost for any other agent's bundle.
-/

namespace ChoresEfxInapprox

/-- A chore cost function is normalized if the empty bundle has cost `0`. -/
def IsNormalized {m : ℕ} (c : Finset (Fin m) → ℝ) : Prop :=
  c ∅ = 0

/-- A chore cost function is monotone if adding chores never decreases cost. -/
def IsMonotone {m : ℕ} (c : Finset (Fin m) → ℝ) : Prop :=
  ∀ S T : Finset (Fin m), S ⊆ T → c S ≤ c T

/-- A chore cost function is strictly monotone if every strict superset has strictly higher cost. -/
def IsStrictlyMonotone {m : ℕ} (c : Finset (Fin m) → ℝ) : Prop :=
  ∀ S T : Finset (Fin m), S ⊂ T → c S < c T

/-- A chore cost function is subadditive if `c (S ∪ T) ≤ c S + c T` for all bundles `S, T`. -/
def IsSubadditive {m : ℕ} (c : Finset (Fin m) → ℝ) : Prop :=
  ∀ S T : Finset (Fin m), c (S ∪ T) ≤ c S + c T

/-- A chore cost function is submodular if `c (S ∪ T) + c (S ∩ T) ≤ c S + c T` for all `S, T`. -/
def IsSubmodular {m : ℕ} (c : Finset (Fin m) → ℝ) : Prop :=
  ∀ S T : Finset (Fin m), c (S ∪ T) + c (S ∩ T) ≤ c S + c T

/-- A complete allocation of `m` chores to `n` agents is a pairwise-disjoint cover of `Fin m`. -/
def IsAllocation {n m : ℕ} (X : Fin n → Finset (Fin m)) : Prop :=
  (∀ i j : Fin n, i ≠ j → Disjoint (X i) (X j)) ∧
  (Finset.univ.biUnion X = Finset.univ)

/-- `IsAlphaEFX α c X` states that for every agent `i`, every agent `j`, and every chore `e ∈ X i`,
    `c i (X i \ {e}) ≤ α * c i (X j)` (standard `α`-EFX₀ for chores). -/
def IsAlphaEFX {n m : ℕ} (α : ℝ) (c : Fin n → Finset (Fin m) → ℝ)
    (X : Fin n → Finset (Fin m)) : Prop :=
  ∀ i j : Fin n, ∀ e ∈ X i, c i ((X i).erase e) ≤ α * c i (X j)

/-- `IsAlphaEFXPlus α c X` restricts the `α`-EFX inequality to chores `e ∈ X i`
    with strictly positive marginal cost `c i (X i \ {e}) < c i (X i)`. -/
def IsAlphaEFXPlus {n m : ℕ} (α : ℝ) (c : Fin n → Finset (Fin m) → ℝ)
    (X : Fin n → Finset (Fin m)) : Prop :=
  ∀ (i j : Fin n) (e : Fin m), e ∈ X i →
    c i ((X i).erase e) < c i (X i) → c i ((X i).erase e) ≤ α * c i (X j)

/-- There exists a 3-agent, 8-chore normalized, monotone, subadditive instance that
    admits no `α`-EFX allocation for any `α < √2`. -/
theorem exists_no_alphaEFX_subadditive_sqrt2 :
    ∃ c : Fin 3 → Finset (Fin 8) → ℝ,
      (∀ i : Fin 3, IsNormalized (c i) ∧ IsMonotone (c i) ∧ IsSubadditive (c i)) ∧
      ∀ α : ℝ, α < Real.sqrt 2 →
        ∀ X : Fin 3 → Finset (Fin 8), IsAllocation X → ¬ IsAlphaEFX α c X := by
  sorry

/-- There exists a 3-agent, 9-chore normalized, monotone, submodular (and subadditive) instance
    that admits no `α`-EFX allocation for any `α < (1 + √37) / 6`. -/
theorem exists_no_alphaEFX_submodular_sqrt37 :
    ∃ c : Fin 3 → Finset (Fin 9) → ℝ,
      (∀ i : Fin 3, IsNormalized (c i) ∧ IsMonotone (c i) ∧
        IsSubmodular (c i) ∧ IsSubadditive (c i)) ∧
      ∀ α : ℝ, α < (1 + Real.sqrt 37) / 6 →
        ∀ X : Fin 3 → Finset (Fin 9), IsAllocation X → ¬ IsAlphaEFX α c X := by
  sorry

/-- There exists a compact 3-agent, 7-chore normalized, monotone, submodular (and subadditive)
    instance that admits no `α`-EFX allocation for any `α < 2 / √3`. -/
theorem exists_no_alphaEFX_submodular_4atom_sqrt3 :
    ∃ c : Fin 3 → Finset (Fin 7) → ℝ,
      (∀ i : Fin 3, IsNormalized (c i) ∧ IsMonotone (c i) ∧
        IsSubmodular (c i) ∧ IsSubadditive (c i)) ∧
      ∀ α : ℝ, α < 2 / Real.sqrt 3 →
        ∀ X : Fin 3 → Finset (Fin 7), IsAllocation X → ¬ IsAlphaEFX α c X := by
  sorry

/-- Adding `ε * |S|` (`ε > 0`) preserves normalization, submodularity, and subadditivity,
    and upgrades monotonicity to strict monotonicity. -/
theorem strictly_monotone_perturbation_thm {m : ℕ} (c : Finset (Fin m) → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hnorm : IsNormalized c) (hmono : IsMonotone c) :
    let c' : Finset (Fin m) → ℝ := fun S => c S + ε * (S.card : ℝ)
    IsNormalized c' ∧ IsStrictlyMonotone c' ∧
    (IsSubmodular c → IsSubmodular c') ∧
    (IsSubadditive c → IsSubadditive c') := by
  sorry

/-- Finite-allocation stability under linear perturbation: if no complete allocation is
    `α`-EFX (`α ≥ 0`) for `c`, then for all sufficiently small `ε > 0`, no complete allocation
    is `α`-EFX or `α`-EFX₊ for the strictly monotone perturbed costs `c_i(S) + ε * |S|`. -/
theorem strictly_monotone_alphaEFX_transfer_thm {n m : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (c : Fin n → Finset (Fin m) → ℝ)
    (hmono : ∀ i, IsMonotone (c i))
    (hno : ∀ X : Fin n → Finset (Fin m), IsAllocation X → ¬ IsAlphaEFX α c X) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      let c' : Fin n → Finset (Fin m) → ℝ := fun i S => c i S + ε * (S.card : ℝ)
      (∀ i, IsStrictlyMonotone (c' i)) ∧
      (∀ X : Fin n → Finset (Fin m), IsAllocation X → ¬ IsAlphaEFX α c' X) ∧
      (∀ X : Fin n → Finset (Fin m), IsAllocation X → ¬ IsAlphaEFXPlus α c' X) := by
  sorry

end ChoresEfxInapprox
