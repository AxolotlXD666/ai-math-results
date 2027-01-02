module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

@[expose] public section

/-!
# Tighter Inapproximability of EFX for Complement-Free Chores

This file provides a 100% end-to-end, zero-`sorry`, zero-`native_decide` Lean 4
formalization of three sharp finite counterexamples establishing new lower bounds
for approximate EFX (`α`-EFX) chore allocations with 3 agents:

1. **Subadditive chores (`m = 8`)**: No `α`-EFX allocation exists for any `α < √2 ≈ 1.41421`
   (3-level profile with values `{0, 1, √2, 2}`; improves `2^(1/3) ≈ 1.25992`).
2. **Weighted-coverage / submodular chores (`m = 9`, 6 atoms)**: No `α`-EFX allocation
   exists for any `α < (1 + √37) / 6 ≈ 1.18046` (improves `20/19 ≈ 1.05263`).
3. **Compact weighted-coverage / submodular chores (`m = 7`, 4 atoms)**: No `α`-EFX
   allocation exists for any `α < 2 / √3 ≈ 1.15470` (improves `20/19` with only 4 atoms).
4. **Strictly monotone perturbation & transfer**: Adding `ε * |S|` (`ε > 0`) preserves
   normalization, submodularity, and subadditivity while making every marginal strictly
   positive, and transfers non-existence of `α`-EFX (equivalently `α`-EFX₊) for all
   sufficiently small `ε > 0`.

Every theorem uses only the standard three axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace ChoresEfxInapprox

/-! ## 1. Standard Fair Division Definitions for Chores -/

def IsNormalized {m : ℕ} (c : Finset (Fin m) → ℝ) : Prop :=
  c ∅ = 0

def IsMonotone {m : ℕ} (c : Finset (Fin m) → ℝ) : Prop :=
  ∀ S T : Finset (Fin m), S ⊆ T → c S ≤ c T

def IsStrictlyMonotone {m : ℕ} (c : Finset (Fin m) → ℝ) : Prop :=
  ∀ S T : Finset (Fin m), S ⊂ T → c S < c T

def IsSubadditive {m : ℕ} (c : Finset (Fin m) → ℝ) : Prop :=
  ∀ S T : Finset (Fin m), c (S ∪ T) ≤ c S + c T

def IsSubmodular {m : ℕ} (c : Finset (Fin m) → ℝ) : Prop :=
  ∀ S T : Finset (Fin m), c (S ∪ T) + c (S ∩ T) ≤ c S + c T

def IsAllocation {n m : ℕ} (X : Fin n → Finset (Fin m)) : Prop :=
  (∀ i j : Fin n, i ≠ j → Disjoint (X i) (X j)) ∧
  (Finset.univ.biUnion X = Finset.univ)

def IsAlphaEFX {n m : ℕ} (α : ℝ) (c : Fin n → Finset (Fin m) → ℝ)
    (X : Fin n → Finset (Fin m)) : Prop :=
  ∀ i j : Fin n, ∀ e ∈ X i, c i ((X i).erase e) ≤ α * c i (X j)

/-! ## 2. Weighted-Coverage Cost Functions & Strictly Monotone Perturbations -/

noncomputable def hitInd {m : ℕ} (A S : Finset (Fin m)) : ℝ :=
  if (S ∩ A).Nonempty then 1 else 0

lemma hitInd_empty {m : ℕ} (A : Finset (Fin m)) : hitInd A ∅ = 0 := by
  simp [hitInd]

lemma hitInd_mono {m : ℕ} (A S T : Finset (Fin m)) (h : S ⊆ T) :
    hitInd A S ≤ hitInd A T := by
  unfold hitInd
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; exact h2 (h1.mono (Finset.inter_subset_inter_right h))
  · exact zero_le_one
  · exact le_rfl

lemma hitInd_submod {m : ℕ} (A S T : Finset (Fin m)) :
    hitInd A (S ∪ T) + hitInd A (S ∩ T) ≤ hitInd A S + hitInd A T := by
  unfold hitInd
  by_cases hS : (S ∩ A).Nonempty <;> by_cases hT : (T ∩ A).Nonempty
  · have hU : ((S ∪ T) ∩ A).Nonempty := hS.mono (Finset.inter_subset_inter_right Finset.subset_union_left)
    simp only [hS, hT, hU, ↓reduceIte]
    split_ifs <;> norm_num
  · have hU : ((S ∪ T) ∩ A).Nonempty := hS.mono (Finset.inter_subset_inter_right Finset.subset_union_left)
    have hI : ¬ ((S ∩ T) ∩ A).Nonempty := fun h => hT (h.mono (Finset.inter_subset_inter_right Finset.inter_subset_right))
    simp only [hS, hT, hU, hI, ↓reduceIte]; norm_num
  · have hU : ((S ∪ T) ∩ A).Nonempty := hT.mono (Finset.inter_subset_inter_right Finset.subset_union_right)
    have hI : ¬ ((S ∩ T) ∩ A).Nonempty := fun h => hS (h.mono (Finset.inter_subset_inter_right Finset.inter_subset_left))
    simp only [hS, hT, hU, hI, ↓reduceIte]; norm_num
  · have hU : ¬ ((S ∪ T) ∩ A).Nonempty := by
      rintro ⟨x, hx⟩
      rw [Finset.mem_inter, Finset.mem_union] at hx
      rcases hx.1 with hxs | hxt
      · exact hS ⟨x, Finset.mem_inter.mpr ⟨hxs, hx.2⟩⟩
      · exact hT ⟨x, Finset.mem_inter.mpr ⟨hxt, hx.2⟩⟩
    have hI : ¬ ((S ∩ T) ∩ A).Nonempty := fun h => hS (h.mono (Finset.inter_subset_inter_right Finset.inter_subset_left))
    simp only [hS, hT, hU, hI, ↓reduceIte]; norm_num

noncomputable def WeightedCoverage {m : ℕ} (atoms : List (Finset (Fin m) × ℝ))
    (S : Finset (Fin m)) : ℝ :=
  (atoms.map fun p => p.2 * hitInd p.1 S).sum

lemma weightedCoverage_normalized {m : ℕ} (atoms : List (Finset (Fin m) × ℝ)) :
    IsNormalized (WeightedCoverage atoms) := by
  unfold IsNormalized WeightedCoverage
  induction atoms with
  | nil => simp
  | cons hd tl ih => simp [hitInd_empty]

lemma weightedCoverage_monotone {m : ℕ} (atoms : List (Finset (Fin m) × ℝ))
    (hw : ∀ p ∈ atoms, 0 ≤ p.2) :
    IsMonotone (WeightedCoverage atoms) := by
  intro S T hST
  unfold WeightedCoverage
  induction atoms with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : 0 ≤ hd.2 := hw hd (by simp)
    have h2 : ∀ p ∈ tl, 0 ≤ p.2 := fun p hp => hw p (by simp [hp])
    linarith [mul_le_mul_of_nonneg_left (hitInd_mono hd.1 S T hST) h1, ih h2]

lemma weightedCoverage_submodular {m : ℕ} (atoms : List (Finset (Fin m) × ℝ))
    (hw : ∀ p ∈ atoms, 0 ≤ p.2) :
    IsSubmodular (WeightedCoverage atoms) := by
  intro S T
  unfold WeightedCoverage
  induction atoms with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : 0 ≤ hd.2 := hw hd (by simp)
    have h2 : ∀ p ∈ tl, 0 ≤ p.2 := fun p hp => hw p (by simp [hp])
    have hm := mul_le_mul_of_nonneg_left (hitInd_submod hd.1 S T) h1
    linarith [ih h2]

lemma submodular_to_subadditive {m : ℕ} (c : Finset (Fin m) → ℝ)
    (hnorm : IsNormalized c) (hmono : IsMonotone c) (hsubm : IsSubmodular c) :
    IsSubadditive c := by
  intro S T
  have h1 := hsubm S T
  have h2 : 0 ≤ c (S ∩ T) := by
    rw [← hnorm]
    exact hmono ∅ (S ∩ T) (Finset.empty_subset _)
  linarith

/-- Adding `ε * |S|` (`ε > 0`) preserves normalization, submodularity, and subadditivity,
    and upgrades monotonicity to strict monotonicity (so `EFX₀` and `EFX₊` coincide). -/
theorem strictly_monotone_perturbation {m : ℕ} (c : Finset (Fin m) → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hnorm : IsNormalized c) (hmono : IsMonotone c) :
    let c' : Finset (Fin m) → ℝ := fun S => c S + ε * (S.card : ℝ)
    IsNormalized c' ∧ IsStrictlyMonotone c' ∧
    (IsSubmodular c → IsSubmodular c') ∧
    (IsSubadditive c → IsSubadditive c') := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [IsNormalized, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero]
    exact hnorm
  · intro S T hST
    have hle : c S ≤ c T := hmono S T (le_of_lt hST)
    have hcard : (S.card : ℝ) < (T.card : ℝ) := Nat.cast_lt.mpr (Finset.card_lt_card hST)
    nlinarith
  · intro hsubm S T
    have h1 := hsubm S T
    have hcard : ((S ∪ T).card : ℝ) + ((S ∩ T).card : ℝ) = (S.card : ℝ) + (T.card : ℝ) := by
      exact_mod_cast Finset.card_union_add_card_inter S T
    nlinarith
  · intro hsuba S T
    have h1 := hsuba S T
    have hcard : ((S ∪ T).card : ℝ) ≤ (S.card : ℝ) + (T.card : ℝ) := by
      exact_mod_cast Finset.card_union_le S T
    nlinarith

/-- `IsAlphaEFXPlus α c X` requires `c i (X i \ {e}) ≤ α * c i (X j)` for all `e ∈ X i`
    with strictly positive marginal cost `c i (X i \ {e}) < c i (X i)`. -/
def IsAlphaEFXPlus {n m : ℕ} (α : ℝ) (c : Fin n → Finset (Fin m) → ℝ)
    (X : Fin n → Finset (Fin m)) : Prop :=
  ∀ (i j : Fin n) (e : Fin m), e ∈ X i →
    c i ((X i).erase e) < c i (X i) → c i ((X i).erase e) ≤ α * c i (X j)

/-- For strictly monotone costs, `EFX₀` (`IsAlphaEFX`) and `EFX₊` (`IsAlphaEFXPlus`) coincide. -/
theorem alphaEFX_iff_alphaEFXPlus_of_strictlyMonotone {n m : ℕ} {α : ℝ}
    {c : Fin n → Finset (Fin m) → ℝ} (hstrict : ∀ i, IsStrictlyMonotone (c i))
    (X : Fin n → Finset (Fin m)) :
    IsAlphaEFX α c X ↔ IsAlphaEFXPlus α c X := by
  constructor
  · intro h i j e he _; exact h i j e he
  · intro h i j e he; exact h i j e he (hstrict i _ _ (Finset.erase_ssubset he))

/-- Finite-allocation stability under linear perturbation: if no complete allocation is
    `α`-EFX (`α ≥ 0`) for `c`, then there exists `ε₀ > 0` such that for all `0 < ε < ε₀`,
    no complete allocation is `α`-EFX (equivalently `α`-EFX₊) for `c_i(S) + ε * |S|`. -/
theorem strictly_monotone_alphaEFX_transfer {n m : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (c : Fin n → Finset (Fin m) → ℝ)
    (hmono : ∀ i, IsMonotone (c i))
    (hno : ∀ X : Fin n → Finset (Fin m), IsAllocation X → ¬ IsAlphaEFX α c X) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      let c' : Fin n → Finset (Fin m) → ℝ := fun i S => c i S + ε * (S.card : ℝ)
      (∀ i, IsStrictlyMonotone (c' i)) ∧
      (∀ X : Fin n → Finset (Fin m), IsAllocation X → ¬ IsAlphaEFX α c' X) ∧
      (∀ X : Fin n → Finset (Fin m), IsAllocation X → ¬ IsAlphaEFXPlus α c' X) := by
  classical
  have hex : ∀ X : Fin n → Finset (Fin m), IsAllocation X →
      ∃ i j : Fin n, ∃ e : Fin m, e ∈ X i ∧ α * c i (X j) < c i ((X i).erase e) := by
    intro X hX
    have hnot := hno X hX
    unfold IsAlphaEFX at hnot
    push Not at hnot
    exact hnot
  let gap : (Fin n → Finset (Fin m)) → ℝ := fun X =>
    if hX : IsAllocation X then
      let i := (hex X hX).choose
      let j := (hex X hX).choose_spec.choose
      let e := (hex X hX).choose_spec.choose_spec.choose
      c i ((X i).erase e) - α * c i (X j)
    else 1
  have hgap_pos : ∀ X, 0 < gap X := by
    intro X
    dsimp only [gap]
    split_ifs with hX
    · have hlt := (hex X hX).choose_spec.choose_spec.choose_spec.2
      linarith
    · norm_num
  have hne : (Finset.univ : Finset (Fin n → Finset (Fin m))).Nonempty :=
    ⟨fun _ => ∅, Finset.mem_univ _⟩
  let δ : ℝ := Finset.univ.inf' hne gap
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr (fun X _ => hgap_pos X)
  have hden_pos : 0 < α * (m : ℝ) + 1 := by positivity
  refine ⟨δ / (α * (m : ℝ) + 1), div_pos hδ_pos hden_pos, ?_⟩
  intro ε hε_pos hε_lt
  dsimp only
  have hstrict : ∀ i, IsStrictlyMonotone (fun S => c i S + ε * (S.card : ℝ)) := by
    intro i S T hST
    have hle := hmono i S T (le_of_lt hST)
    have hcard : (S.card : ℝ) < (T.card : ℝ) := Nat.cast_lt.mpr (Finset.card_lt_card hST)
    nlinarith
  have hno' : ∀ X : Fin n → Finset (Fin m), IsAllocation X →
      ¬ IsAlphaEFX α (fun i S => c i S + ε * (S.card : ℝ)) X := by
    intro X hX hefx
    let i := (hex X hX).choose
    let j := (hex X hX).choose_spec.choose
    let e := (hex X hX).choose_spec.choose_spec.choose
    have he : e ∈ X i := (hex X hX).choose_spec.choose_spec.choose_spec.1
    have hδ_le : δ ≤ c i ((X i).erase e) - α * c i (X j) := by
      have hle := Finset.inf'_le gap (Finset.mem_univ X)
      simpa only [gap, hX, ↓reduceDIte] using hle
    have hε_bound : ε * (α * (m : ℝ) + 1) < δ := (lt_div_iff₀ hden_pos).mp hε_lt
    have hcard_j : ((X j).card : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Finset.card_le_univ (X j)).trans (by simp)
    have hcard_e : (0 : ℝ) ≤ (((X i).erase e).card : ℝ) := Nat.cast_nonneg _
    have hstep := hefx i j e he
    have hmul : ε * (α * ((X j).card : ℝ)) ≤ ε * (α * (m : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hε_pos)
      exact mul_le_mul_of_nonneg_left hcard_j hα
    nlinarith
  refine ⟨hstrict, hno', fun X hX hp => hno' X hX ((alphaEFX_iff_alphaEFXPlus_of_strictlyMonotone hstrict X).mpr hp)⟩

/-! ## 3. Bitmask Enumeration Bridge for 3-Agent Allocations -/

def allocOf {n m : ℕ} (f : Fin m → Fin n) (i : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun g => f g = i)

lemma exists_alloc_fn {n m : ℕ} (X : Fin n → Finset (Fin m)) (hX : IsAllocation X) :
    ∃ f : Fin m → Fin n, ∀ i, X i = allocOf f i := by
  have hcov : ∀ g : Fin m, ∃ i : Fin n, g ∈ X i := by
    intro g
    have hg : g ∈ Finset.univ.biUnion X := by rw [hX.2]; exact Finset.mem_univ g
    simpa using hg
  choose f hf using hcov
  refine ⟨f, fun i => ?_⟩
  ext g
  simp only [allocOf, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hg
    by_contra hne
    exact Finset.disjoint_left.mp (hX.1 (f g) i hne) (hf g) hg
  · intro hfg
    rw [← hfg]; exact hf g

def maskOf {m : ℕ} (S : Finset (Fin m)) : ℕ :=
  ∑ g ∈ S, 2 ^ g.val

lemma maskOf_erase {m : ℕ} (S : Finset (Fin m)) (g : Fin m) (hg : g ∈ S) :
    maskOf (S.erase g) + 2 ^ g.val = maskOf S := by
  have h := Finset.add_sum_erase S (fun x : Fin m => 2 ^ x.val) hg
  unfold maskOf; linarith

lemma testBit_lt_two_pow' {n k : ℕ} (h : n < 2 ^ k) : n.testBit k = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
  rfl

lemma bit_add_zero_carry : ∀ x y : ℕ, (∀ k, (x.testBit k && y.testBit k) = false) →
    ∀ k, (x + y).testBit k = (x.testBit k || y.testBit k) := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro y hdisj k
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hlt : x / 2 < x := Nat.div_lt_self (Nat.pos_of_ne_zero hx0) (by norm_num)
      have hdisj2 : ∀ j, ((x / 2).testBit j && (y / 2).testBit j) = false := by
        intro j
        have := hdisj (j + 1)
        simpa [Nat.testBit_succ] using this
      have h0 : (x.testBit 0 && y.testBit 0) = false := hdisj 0
      have hmod_lt : x % 2 + y % 2 < 2 := by
        rw [Nat.testBit_zero, Nat.testBit_zero] at h0
        have hx2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
        have hy2 : y % 2 = 0 ∨ y % 2 = 1 := by omega
        rcases hx2 with hx2 | hx2 <;> rcases hy2 with hy2 | hy2 <;> simp_all
      have hdiv : (x + y) / 2 = x / 2 + y / 2 := by omega
      have hmod : (x + y) % 2 = x % 2 + y % 2 := by omega
      cases k with
      | zero =>
        rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, hmod]
        have hx2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
        have hy2 : y % 2 = 0 ∨ y % 2 = 1 := by omega
        rcases hx2 with hx2 | hx2 <;> rcases hy2 with hy2 | hy2 <;> simp_all
      | succ j =>
        rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hdiv]
        exact ih (x / 2) hlt (y / 2) hdisj2 j

lemma testBit_maskOf {m : ℕ} (S : Finset (Fin m)) (g : Fin m) :
    (maskOf S).testBit g.val = decide (g ∈ S) := by
  have hdisj : ∀ (T : Finset (Fin m)) (k : ℕ),
      (∑ x ∈ T, 2 ^ x.val).testBit k = decide (∃ x ∈ T, x.val = k) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro k; simp
    | @insert a s ha ih =>
      intro k
      rw [Finset.sum_insert ha]
      have hdisj_bits : ∀ j, ((2 ^ a.val).testBit j && (∑ x ∈ s, 2 ^ x.val).testBit j) = false := by
        intro j
        rw [Nat.testBit_two_pow, ih j]
        by_cases hja : a.val = j
        · subst hja
          simp only [decide_true, Bool.true_and, decide_eq_false_iff_not, not_exists, not_and]
          intro x hxs hxa
          exact ha (by rwa [Fin.ext hxa] at hxs)
        · simp [hja]
      rw [bit_add_zero_carry _ _ hdisj_bits k, Nat.testBit_two_pow, ih k]
      by_cases hka : a.val = k
      · simp [hka]
      · simp only [hka, decide_false, Bool.false_or]
        congr 1; apply propext; constructor
        · rintro ⟨x, hx, hxv⟩; exact ⟨x, Finset.mem_insert_of_mem hx, hxv⟩
        · rintro ⟨x, hx, hxv⟩
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact absurd hxv hka
          · exact ⟨x, hxs, hxv⟩
  unfold maskOf
  rw [hdisj S g.val]
  congr 1; apply propext
  constructor
  · rintro ⟨x, hx, hxv⟩; rwa [← Fin.ext hxv]
  · intro hg; exact ⟨g, hg, rfl⟩

lemma sum_range_two_pow (m : ℕ) : ∑ i ∈ Finset.range m, 2 ^ i = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    omega

lemma maskOf_lt_pow {m : ℕ} (S : Finset (Fin m)) : maskOf S < 2 ^ m := by
  have hsub : maskOf S ≤ ∑ g : Fin m, 2 ^ g.val :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hsum : ∑ g : Fin m, 2 ^ g.val = 2 ^ m - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) m, sum_range_two_pow]
  have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
  omega

lemma land_nonzero_iff {m : ℕ} (A S : Finset (Fin m)) :
    (maskOf S &&& maskOf A != 0) = decide ((S ∩ A).Nonempty) := by
  by_cases h : (S ∩ A).Nonempty
  · rw [decide_eq_true h, bne_iff_ne]
    intro h0
    rcases h with ⟨g, hg⟩
    rw [Finset.mem_inter] at hg
    have hb := congrArg (fun n => n.testBit g.val) h0
    rw [Nat.testBit_and, Nat.zero_testBit, testBit_maskOf, testBit_maskOf] at hb
    simp [hg.1, hg.2] at hb
  · rw [decide_eq_false h, bne_eq_false_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hk : k < m
    · let g : Fin m := ⟨k, hk⟩
      rw [testBit_maskOf S g, testBit_maskOf A g]
      by_cases hs : g ∈ S
      · by_cases ha : g ∈ A
        · exfalso; exact h ⟨g, Finset.mem_inter.mpr ⟨hs, ha⟩⟩
        · simp [hs, ha]
      · simp [hs]
    · rw [testBit_lt_two_pow' (lt_of_lt_of_le (maskOf_lt_pow S) (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hk)))]
      simp

/-- Fast kernel branch-and-verify over all `3^k` assignments of chores `0 .. k-1` to 3 agents. -/
def checkBranch (ok : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, m0, m1, m2 => ok m0 m1 m2
  | k + 1, m0, m1, m2 =>
      let bit := 2 ^ k
      checkBranch ok k (m0 + bit) m1 m2 &&
      checkBranch ok k m0 (m1 + bit) m2 &&
      checkBranch ok k m0 m1 (m2 + bit)

lemma checkBranch_sound {m : ℕ} (ok : ℕ → ℕ → ℕ → Bool) (k : ℕ) (hk : k ≤ m)
    (b0 b1 b2 : ℕ) (hchk : checkBranch ok k b0 b1 b2 = true) (f : Fin m → Fin 3) :
    ok (b0 + ∑ g ∈ Finset.univ.filter (fun g : Fin m => g.val < k ∧ f g = 0), 2 ^ g.val)
       (b1 + ∑ g ∈ Finset.univ.filter (fun g : Fin m => g.val < k ∧ f g = 1), 2 ^ g.val)
       (b2 + ∑ g ∈ Finset.univ.filter (fun g : Fin m => g.val < k ∧ f g = 2), 2 ^ g.val) = true := by
  induction k generalizing b0 b1 b2 with
  | zero =>
    simp [checkBranch] at hchk ⊢
    exact hchk
  | succ k ih =>
    simp only [checkBranch, Bool.and_eq_true] at hchk
    let gk : Fin m := ⟨k, hk⟩
    have hsplit : ∀ i : Fin 3,
        Finset.univ.filter (fun g : Fin m => g.val < k + 1 ∧ f g = i) =
        if f gk = i then
          insert gk (Finset.univ.filter (fun g : Fin m => g.val < k ∧ f g = i))
        else
          Finset.univ.filter (fun g : Fin m => g.val < k ∧ f g = i) := by
      intro i
      ext g
      split_ifs with hfk
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro ⟨hglt, hfg⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hglt with hlt | heq
          · exact Or.inr ⟨hlt, hfg⟩
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | ⟨hlt, hfg⟩)
          · exact ⟨Nat.lt_succ_self k, hfk⟩
          · exact ⟨Nat.lt_succ_of_lt hlt, hfg⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ⟨hglt, hfg⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hglt with hlt | heq
          · exact ⟨hlt, hfg⟩
          · exfalso
            have hgeq : g = gk := Fin.ext heq
            exact hfk (by rwa [← hgeq])
        · intro ⟨hlt, hfg⟩; exact ⟨Nat.lt_succ_of_lt hlt, hfg⟩
    have hnotmem : ∀ i : Fin 3, gk ∉ Finset.univ.filter (fun g : Fin m => g.val < k ∧ f g = i) := by
      intro i; simp [gk]
    have hcases : f gk = 0 ∨ f gk = 1 ∨ f gk = 2 := by
      rcases f gk with ⟨v, hv⟩
      rcases v with _ | _ | _ | v3
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · omega
    rcases hcases with h0 | h1 | h2
    · have hrec := ih (Nat.le_of_succ_le hk) (b0 + 2 ^ k) b1 b2 hchk.1.1
      rw [hsplit 0, hsplit 1, hsplit 2, h0]
      simp only [↓reduceIte, Fin.reduceEq, Finset.sum_insert (hnotmem 0)]
      simpa [gk, add_assoc] using hrec
    · have hrec := ih (Nat.le_of_succ_le hk) b0 (b1 + 2 ^ k) b2 hchk.1.2
      rw [hsplit 0, hsplit 1, hsplit 2, h1]
      simp only [↓reduceIte, Fin.reduceEq, Finset.sum_insert (hnotmem 1)]
      simpa [gk, add_assoc] using hrec
    · have hrec := ih (Nat.le_of_succ_le hk) b0 b1 (b2 + 2 ^ k) hchk.2
      rw [hsplit 0, hsplit 1, hsplit 2, h2]
      simp only [↓reduceIte, Fin.reduceEq, Finset.sum_insert (hnotmem 2)]
      simpa [gk, add_assoc] using hrec

lemma checkAll_sound {m : ℕ} (ok : ℕ → ℕ → ℕ → Bool)
    (hchk : checkBranch ok m 0 0 0 = true) (f : Fin m → Fin 3) :
    ok (maskOf (allocOf f 0)) (maskOf (allocOf f 1)) (maskOf (allocOf f 2)) = true := by
  have h := checkBranch_sound ok m le_rfl 0 0 0 hchk f
  have hfilt : ∀ i : Fin 3,
      Finset.univ.filter (fun g : Fin m => g.val < m ∧ f g = i) = allocOf f i := by
    intro i; ext g; simp [allocOf]
  simpa only [zero_add, hfilt, maskOf] using h

lemma violation_refutes_alphaEFX {n m : ℕ} {α α₀ : ℝ} {c : Fin n → Finset (Fin m) → ℝ}
    {X : Fin n → Finset (Fin m)} (hα : α < α₀)
    (hnonneg : ∀ i S, 0 ≤ c i S)
    (i j : Fin n) (e : Fin m) (he : e ∈ X i)
    (hpos : 0 < c i ((X i).erase e))
    (hge : α₀ * c i (X j) ≤ c i ((X i).erase e)) :
    ¬ IsAlphaEFX α c X := by
  intro hefx
  have hle := hefx i j e he
  rcases eq_or_lt_of_le (hnonneg i (X j)) with hzero | hcj_pos
  · rw [← hzero, mul_zero] at hle; linarith
  · have hlt : α * c i (X j) < α₀ * c i (X j) := mul_lt_mul_of_pos_right hα hcj_pos
    linarith

def okAllocLoop (rk : ℕ → ℕ → ℕ) (beats : ℕ → ℕ → Bool) (i ai rj : ℕ) : ℕ → Bool
  | 0 => false
  | g + 1 => (ai.testBit g && beats (rk i (ai - 2 ^ g)) rj) || okAllocLoop rk beats i ai rj g

/-- Generic pure-Nat allocation checker using a rank function `rk i mask : ℕ` and
    a threshold predicate `beats r_sub r_aj : Bool` (requiring `r_sub > 0`). -/
def okAllocRank (m : ℕ) (rk : ℕ → ℕ → ℕ) (beats : ℕ → ℕ → Bool) (m0 m1 m2 : ℕ) : Bool :=
  okAllocLoop rk beats 0 m0 (rk 0 m1) m || okAllocLoop rk beats 0 m0 (rk 0 m2) m ||
  okAllocLoop rk beats 1 m1 (rk 1 m0) m || okAllocLoop rk beats 1 m1 (rk 1 m2) m ||
  okAllocLoop rk beats 2 m2 (rk 2 m0) m || okAllocLoop rk beats 2 m2 (rk 2 m1) m

lemma okAllocLoop_sound {m : ℕ} (rk : ℕ → ℕ → ℕ) (beats : ℕ → ℕ → Bool)
    (i ai rj : ℕ) (k : ℕ) (hk : k ≤ m)
    (h : okAllocLoop rk beats i ai rj k = true) :
    ∃ g : Fin m, ai.testBit g.val = true ∧ beats (rk i (ai - 2 ^ g.val)) rj = true := by
  induction k with
  | zero => simp [okAllocLoop] at h
  | succ k ih =>
    simp only [okAllocLoop, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨hbit, hbt⟩ | hrec
    · exact ⟨⟨k, hk⟩, hbit, hbt⟩
    · exact ih (Nat.le_of_succ_le hk) hrec

lemma okAllocRank_sound {m : ℕ} (rk : ℕ → ℕ → ℕ) (beats : ℕ → ℕ → Bool)
    (ms : Fin 3 → ℕ) (h : okAllocRank m rk beats (ms 0) (ms 1) (ms 2) = true) :
    ∃ i j : Fin 3, i ≠ j ∧ ∃ g : Fin m,
      (ms i).testBit g.val = true ∧
      beats (rk i.val (ms i - 2 ^ g.val)) (rk i.val (ms j)) = true := by
  unfold okAllocRank at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((((h01 | h02) | h10) | h12) | h20) | h21)
  · rcases okAllocLoop_sound rk beats 0 (ms 0) (rk 0 (ms 1)) m le_rfl h01 with ⟨g, hb, hbt⟩
    exact ⟨0, 1, by decide, g, hb, hbt⟩
  · rcases okAllocLoop_sound rk beats 0 (ms 0) (rk 0 (ms 2)) m le_rfl h02 with ⟨g, hb, hbt⟩
    exact ⟨0, 2, by decide, g, hb, hbt⟩
  · rcases okAllocLoop_sound rk beats 1 (ms 1) (rk 1 (ms 0)) m le_rfl h10 with ⟨g, hb, hbt⟩
    exact ⟨1, 0, by decide, g, hb, hbt⟩
  · rcases okAllocLoop_sound rk beats 1 (ms 1) (rk 1 (ms 2)) m le_rfl h12 with ⟨g, hb, hbt⟩
    exact ⟨1, 2, by decide, g, hb, hbt⟩
  · rcases okAllocLoop_sound rk beats 2 (ms 2) (rk 2 (ms 0)) m le_rfl h20 with ⟨g, hb, hbt⟩
    exact ⟨2, 0, by decide, g, hb, hbt⟩
  · rcases okAllocLoop_sound rk beats 2 (ms 2) (rk 2 (ms 1)) m le_rfl h21 with ⟨g, hb, hbt⟩
    exact ⟨2, 1, by decide, g, hb, hbt⟩

/-! ## 4. Theorem 3: Compact 4-Atom Weighted-Coverage Chores (`m = 7`, `α < 2 / √3`) -/

noncomputable def atoms7 (i : Fin 3) : List (Finset (Fin 7) × ℝ) :=
  let t0 : Finset (Fin 7) := {0, 1}
  let t1 : Finset (Fin 7) := {2, 3}
  let t2 : Finset (Fin 7) := {4, 5}
  let x  : Finset (Fin 7) := {6}
  let (own, u, v) := match i.val with
    | 0 => (t0, t1, t2)
    | 1 => (t1, t0, t2)
    | _ => (t2, t0, t1)
  [(u ∪ x, 2 - Real.sqrt 3), (v ∪ x, 2 - Real.sqrt 3),
   (own ∪ u, Real.sqrt 3 - 1), (own ∪ v, Real.sqrt 3 - 1)]

noncomputable def cost7 (i : Fin 3) (S : Finset (Fin 7)) : ℝ :=
  WeightedCoverage (atoms7 i) S

def rank7 (i : ℕ) (mask : ℕ) : ℕ :=
  let (own, u, v) := match i with
    | 0 => (3, 12, 48)
    | 1 => (12, 3, 48)
    | _ => (48, 3, 12)
  let c1 := (if mask &&& (u + 64) != 0 then 1 else 0) + (if mask &&& (v + 64) != 0 then 1 else 0)
  let c2 := (if mask &&& (own + u) != 0 then 1 else 0) + (if mask &&& (own + v) != 0 then 1 else 0)
  -- Distinct reachable (c1, c2) pairs map monotonically to ranks 0..6:
  -- (0,0)->0, (2,0)->1, (1,1)->2, (2,1)->3, (0,2)->4, (1,2)->5, (2,2)->6
  match c1, c2 with
  | 0, 0 => 0
  | 2, 0 => 1
  | 1, 1 => 2
  | 2, 1 => 3
  | 0, 2 => 4
  | 1, 2 => 5
  | _, _ => 6

noncomputable def val7 : ℕ → ℝ
  | 0 => 0
  | 1 => 4 - 2 * Real.sqrt 3
  | 2 => 1
  | 3 => 3 - Real.sqrt 3
  | 4 => 2 * Real.sqrt 3 - 2
  | 5 => Real.sqrt 3
  | _ => 2

lemma val7_fold_eq (p q r t : Bool)
    (h1 : r = false → t = false → p = q)
    (h2 : p = false → q = false → r = t) :
    (if p then (2 - Real.sqrt 3) else 0) + ((if q then (2 - Real.sqrt 3) else 0) +
    ((if r then (Real.sqrt 3 - 1) else 0) + (if t then (Real.sqrt 3 - 1) else 0))) =
    val7 (match (if p then 1 else 0) + (if q then 1 else 0),
                (if r then 1 else 0) + (if t then 1 else 0) with
          | 0, 0 => 0 | 2, 0 => 1 | 1, 1 => 2 | 2, 1 => 3 | 0, 2 => 4 | 1, 2 => 5 | _, _ => 6) := by
  cases p <;> cases q <;> cases r <;> cases t <;>
    simp_all [val7] <;> ring

lemma cost7_aux (S own u v x : Finset (Fin 7)) :
    (if (S ∩ (u ∪ x)).Nonempty then 2 - Real.sqrt 3 else 0) +
    ((if (S ∩ (v ∪ x)).Nonempty then 2 - Real.sqrt 3 else 0) +
    ((if (S ∩ (own ∪ u)).Nonempty then Real.sqrt 3 - 1 else 0) +
     (if (S ∩ (own ∪ v)).Nonempty then Real.sqrt 3 - 1 else 0))) =
    val7 (match (if decide ((S ∩ (u ∪ x)).Nonempty) then 1 else 0) +
                (if decide ((S ∩ (v ∪ x)).Nonempty) then 1 else 0),
                (if decide ((S ∩ (own ∪ u)).Nonempty) then 1 else 0) +
                (if decide ((S ∩ (own ∪ v)).Nonempty) then 1 else 0) with
          | 0, 0 => 0 | 2, 0 => 1 | 1, 1 => 2 | 2, 1 => 3 | 0, 2 => 4 | 1, 2 => 5 | _, _ => 6) := by
  have hcond : decide ((S ∩ (own ∪ u)).Nonempty) = false →
               decide ((S ∩ (own ∪ v)).Nonempty) = false →
               decide ((S ∩ (u ∪ x)).Nonempty) = decide ((S ∩ (v ∪ x)).Nonempty) := by
    simp only [decide_eq_false_iff_not, Finset.not_nonempty_iff_eq_empty]
    intro h1 h2
    have heq : (S ∩ (u ∪ x)).Nonempty ↔ (S ∩ (v ∪ x)).Nonempty := by
      constructor <;> rintro ⟨g, hg⟩ <;> rw [Finset.mem_inter, Finset.mem_union] at hg
      · rcases hg.2 with hgu | hgx
        · exfalso
          have : g ∈ S ∩ (own ∪ u) := Finset.mem_inter.mpr ⟨hg.1, Finset.mem_union_right _ hgu⟩
          rw [h1] at this; exact Finset.notMem_empty g this
        · exact ⟨g, Finset.mem_inter.mpr ⟨hg.1, Finset.mem_union_right _ hgx⟩⟩
      · rcases hg.2 with hgv | hgx
        · exfalso
          have : g ∈ S ∩ (own ∪ v) := Finset.mem_inter.mpr ⟨hg.1, Finset.mem_union_right _ hgv⟩
          rw [h2] at this; exact Finset.notMem_empty g this
        · exact ⟨g, Finset.mem_inter.mpr ⟨hg.1, Finset.mem_union_right _ hgx⟩⟩
    simp [heq]
  have hcond2 : decide ((S ∩ (u ∪ x)).Nonempty) = false →
                decide ((S ∩ (v ∪ x)).Nonempty) = false →
                decide ((S ∩ (own ∪ u)).Nonempty) = decide ((S ∩ (own ∪ v)).Nonempty) := by
    simp only [decide_eq_false_iff_not, Finset.not_nonempty_iff_eq_empty]
    intro h1 h2
    have heq : (S ∩ (own ∪ u)).Nonempty ↔ (S ∩ (own ∪ v)).Nonempty := by
      constructor <;> rintro ⟨g, hg⟩ <;> rw [Finset.mem_inter, Finset.mem_union] at hg
      · rcases hg.2 with hgown | hgu
        · exact ⟨g, Finset.mem_inter.mpr ⟨hg.1, Finset.mem_union_left _ hgown⟩⟩
        · exfalso
          have : g ∈ S ∩ (u ∪ x) := Finset.mem_inter.mpr ⟨hg.1, Finset.mem_union_left _ hgu⟩
          rw [h1] at this; exact Finset.notMem_empty g this
      · rcases hg.2 with hgown | hgv
        · exact ⟨g, Finset.mem_inter.mpr ⟨hg.1, Finset.mem_union_left _ hgown⟩⟩
        · exfalso
          have : g ∈ S ∩ (v ∪ x) := Finset.mem_inter.mpr ⟨hg.1, Finset.mem_union_left _ hgv⟩
          rw [h2] at this; exact Finset.notMem_empty g this
    simp [heq]
  have h := val7_fold_eq (decide ((S ∩ (u ∪ x)).Nonempty)) (decide ((S ∩ (v ∪ x)).Nonempty))
              (decide ((S ∩ (own ∪ u)).Nonempty)) (decide ((S ∩ (own ∪ v)).Nonempty)) hcond hcond2
  simpa only [decide_eq_true_eq] using h

lemma cost7_eq_val7 (i : Fin 3) (S : Finset (Fin 7)) :
    cost7 i S = val7 (rank7 i.val (maskOf S)) := by
  have h1x : maskOf (({2, 3} : Finset (Fin 7)) ∪ {6}) = 12 + 64 := by decide
  have h2x : maskOf (({4, 5} : Finset (Fin 7)) ∪ {6}) = 48 + 64 := by decide
  have h0x : maskOf (({0, 1} : Finset (Fin 7)) ∪ {6}) = 3 + 64 := by decide
  have h01 : maskOf (({0, 1} : Finset (Fin 7)) ∪ {2, 3}) = 3 + 12 := by decide
  have h02 : maskOf (({0, 1} : Finset (Fin 7)) ∪ {4, 5}) = 3 + 48 := by decide
  have h12 : maskOf (({2, 3} : Finset (Fin 7)) ∪ {4, 5}) = 12 + 48 := by decide
  have h10 : maskOf (({2, 3} : Finset (Fin 7)) ∪ {0, 1}) = 12 + 3 := by decide
  have h20 : maskOf (({4, 5} : Finset (Fin 7)) ∪ {0, 1}) = 48 + 3 := by decide
  have h21 : maskOf (({4, 5} : Finset (Fin 7)) ∪ {2, 3}) = 48 + 12 := by decide
  fin_cases i
  · simp only [cost7, WeightedCoverage, atoms7, rank7, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, hitInd, mul_ite, mul_one, mul_zero, add_zero]
    rw [← h1x, ← h2x, ← h01, ← h02, land_nonzero_iff, land_nonzero_iff, land_nonzero_iff, land_nonzero_iff]
    exact cost7_aux S {0, 1} {2, 3} {4, 5} {6}
  · simp only [cost7, WeightedCoverage, atoms7, rank7, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, hitInd, mul_ite, mul_one, mul_zero, add_zero]
    rw [← h0x, ← h2x, ← h10, ← h12, land_nonzero_iff, land_nonzero_iff, land_nonzero_iff, land_nonzero_iff]
    exact cost7_aux S {2, 3} {0, 1} {4, 5} {6}
  · simp only [cost7, WeightedCoverage, atoms7, rank7, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, hitInd, mul_ite, mul_one, mul_zero, add_zero]
    rw [← h0x, ← h1x, ← h20, ← h21, land_nonzero_iff, land_nonzero_iff, land_nonzero_iff, land_nonzero_iff]
    exact cost7_aux S {4, 5} {0, 1} {2, 3} {6}

lemma val7_pos (r : ℕ) (hr : 0 < r) : 0 < val7 r := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsr : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hlt2 : Real.sqrt 3 < 2 := by nlinarith
  have hgt1 : 1 < Real.sqrt 3 := by nlinarith
  rcases r with _ | _ | _ | _ | _ | _ | r6
  · omega
  · simp [val7]; linarith
  · simp [val7]
  · simp [val7]
  · simp [val7]; linarith
  · simp [val7]
  · simp [val7]

lemma val7_step_ge (r : ℕ) (hr : r ≤ 5) :
    (2 / Real.sqrt 3) * val7 r ≤ val7 (r + 1) := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsr : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hdiv : 2 / Real.sqrt 3 = 2 * Real.sqrt 3 / 3 := by
    field_simp [ne_of_gt hsr]; linarith
  rw [hdiv]
  interval_cases r <;> simp [val7] <;> nlinarith

lemma val7_mono (r s : ℕ) (hrs : r ≤ s) : val7 r ≤ val7 s := by
  induction hrs with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hsr : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hlt2 : Real.sqrt 3 < 2 := by nlinarith
    have hgt1 : 1 < Real.sqrt 3 := by nlinarith
    by_cases h5 : m ≤ 5
    · have hst := val7_step_ge m h5
      have hge1 : (1 : ℝ) ≤ 2 / Real.sqrt 3 := by
        rw [one_le_div hsr]; linarith
      have hnn : 0 ≤ val7 m := by
        rcases m with _ | m'
        · simp [val7]
        · exact le_of_lt (val7_pos _ (Nat.succ_pos _))
      nlinarith
    · have hm6 : m ≥ 6 := by omega
      have : val7 m = 2 ∧ val7 (m + 1) = 2 := by
        rcases m with _ | _ | _ | _ | _ | _ | m6 <;> try omega
        simp [val7]
      linarith

lemma val7_gt_ratio (r s : ℕ) (h : s < r) (hs : s ≤ 5) :
    (2 / Real.sqrt 3) * val7 s ≤ val7 r := by
  have h1 : (2 / Real.sqrt 3) * val7 s ≤ val7 (s + 1) := val7_step_ge s hs
  have h2 : val7 (s + 1) ≤ val7 r := val7_mono (s + 1) r h
  linarith

def beats7 (r_sub r_aj : ℕ) : Bool := decide (r_aj < r_sub)

lemma check7_all : checkBranch (okAllocRank 7 rank7 beats7) 7 0 0 0 = true := by decide

theorem no_alphaEFX_submodular_4atom_sqrt3 (α : ℝ) (hα : α < 2 / Real.sqrt 3) :
    (∀ i : Fin 3, IsNormalized (cost7 i) ∧ IsMonotone (cost7 i) ∧
      IsSubmodular (cost7 i) ∧ IsSubadditive (cost7 i)) ∧
    (∀ X : Fin 3 → Finset (Fin 7), IsAllocation X → ¬ IsAlphaEFX α cost7 X) := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsr : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hw1 : (0 : ℝ) ≤ 2 - Real.sqrt 3 := by nlinarith
  have hw2 : (0 : ℝ) ≤ Real.sqrt 3 - 1 := by nlinarith
  have hprops : ∀ i : Fin 3, IsNormalized (cost7 i) ∧ IsMonotone (cost7 i) ∧
      IsSubmodular (cost7 i) ∧ IsSubadditive (cost7 i) := by
    intro i
    have hw : ∀ p ∈ atoms7 i, 0 ≤ p.2 := by
      fin_cases i <;> intro p hp <;> simp [atoms7] at hp <;>
        rcases hp with rfl | rfl | rfl | rfl <;> assumption
    have hn := weightedCoverage_normalized (atoms7 i)
    have hm := weightedCoverage_monotone (atoms7 i) hw
    have hs := weightedCoverage_submodular (atoms7 i) hw
    exact ⟨hn, hm, hs, submodular_to_subadditive _ hn hm hs⟩
  refine ⟨hprops, fun X hX => ?_⟩
  rcases exists_alloc_fn X hX with ⟨f, hf⟩
  have hok := checkAll_sound (okAllocRank 7 rank7 beats7) check7_all f
  have hok' : okAllocRank 7 rank7 beats7 (maskOf (X 0)) (maskOf (X 1)) (maskOf (X 2)) = true := by
    simpa [hf 0, hf 1, hf 2] using hok
  rcases okAllocRank_sound rank7 beats7 (fun k => maskOf (X k)) hok' with ⟨i, j, hij, g, hgbit, hbt⟩
  have hgmem : g ∈ X i := by
    rwa [testBit_maskOf, decide_eq_true_eq] at hgbit
  have hsub_mask : maskOf ((X i).erase g) = maskOf (X i) - 2 ^ g.val := by
    have := maskOf_erase (X i) g hgmem; omega
  rw [← hsub_mask] at hbt
  simp only [beats7, decide_eq_true_eq] at hbt
  have hr_le6 : rank7 i.val (maskOf ((X i).erase g)) ≤ 6 := by
    unfold rank7; dsimp only; split <;> omega
  have hposR : 0 < cost7 i ((X i).erase g) := by
    rw [cost7_eq_val7]; exact val7_pos _ (by omega)
  have hgeR : (2 / Real.sqrt 3) * cost7 i (X j) ≤ cost7 i ((X i).erase g) := by
    rw [cost7_eq_val7, cost7_eq_val7]
    exact val7_gt_ratio _ _ hbt (by omega)
  have hnn : ∀ k S, 0 ≤ cost7 k S := fun k S => by
    rw [← (hprops k).1]; exact (hprops k).2.1 ∅ S (Finset.empty_subset S)
  exact violation_refutes_alphaEFX hα hnn i j g hgmem hposR hgeR

/-! ## 5. Theorem 1: 3-Level Subadditive Chores (`m = 8`, `α < √2`) -/

def bitCount2 (mask a b : ℕ) : ℕ :=
  (if mask.testBit a then 1 else 0) + (if mask.testBit b then 1 else 0)

def rank8 (i : ℕ) (mask : ℕ) : ℕ :=
  if mask == 0 then 0
  else
    let c0 := bitCount2 mask 0 1
    let c1 := bitCount2 mask 2 3
    let c2 := bitCount2 mask 4 5
    let (nT, nU, nV) := match i with
      | 0 => (c0, c1, c2)
      | 1 => (c1, c0, c2)
      | _ => (c2, c0, c1)
    let hx := mask.testBit 6
    let hy := mask.testBit 7
    if !hx && !hy then
      -- Only light items: Level 3 iff (nU=2 ∧ nV=2) or (nT=2 ∧ nU≥1 ∧ nV≥1); else Level 1
      if (nU == 2 && nV == 2) || (nT == 2 && nU ≥ 1 && nV ≥ 1) then 3 else 1
    else
      -- Contains x or y: Level 2 iff singleton {x} or {y}; else Level 3
      if c0 == 0 && c1 == 0 && c2 == 0 && (hx != hy) then 2 else 3

noncomputable def val8 : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => Real.sqrt 2
  | _ => 2

noncomputable def cost8 (i : Fin 3) (S : Finset (Fin 8)) : ℝ :=
  val8 (rank8 i.val (maskOf S))

/-- Binary-tree quantifier over `0 .. 2^k - 1` (depth `k`, avoids list recursion depth limits). -/
def allPow2 (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, acc => p acc
  | k + 1, acc => allPow2 p k acc && allPow2 p k (acc + 2 ^ k)

lemma allPow2_sound (p : ℕ → Bool) (k acc : ℕ) (h : allPow2 p k acc = true) :
    ∀ x, x < 2 ^ k → p (acc + x) = true := by
  induction k generalizing acc with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by omega
    subst hx0; simpa [allPow2] using h
  | succ k ih =>
    simp only [allPow2, Bool.and_eq_true] at h
    intro x hx
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    by_cases hxk : x < 2 ^ k
    · exact ih acc h.1 x hxk
    · have hx2 : x - 2 ^ k < 2 ^ k := by omega
      have hrec := ih (acc + 2 ^ k) h.2 (x - 2 ^ k) hx2
      have heq : acc + 2 ^ k + (x - 2 ^ k) = acc + x := by omega
      rwa [heq] at hrec

def checkMono8 (i : ℕ) : Bool :=
  allPow2 (fun s => allPow2 (fun g => decide (rank8 i s ≤ rank8 i (s ||| (2 ^ g)))) 3 0) 8 0

lemma checkMono8_all : checkMono8 0 && checkMono8 1 && checkMono8 2 = true := by decide

lemma maskOf_insert_or {m : ℕ} (S : Finset (Fin m)) (g : Fin m) :
    maskOf (insert g S) = maskOf S ||| (2 ^ g.val) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hk : k < m
  · let x : Fin m := ⟨k, hk⟩
    change (maskOf (insert g S)).testBit x.val = ((maskOf S).testBit x.val || decide (g.val = x.val))
    rw [testBit_maskOf (insert g S) x, testBit_maskOf S x]
    by_cases hgx : g.val = x.val
    · have : x = g := Fin.ext hgx.symm
      subst this; simp
    · have : x ≠ g := fun h => hgx (by rw [h])
      simp [hgx, this]
  · have hkge : m ≤ k := Nat.le_of_not_lt hk
    rw [testBit_lt_two_pow' (lt_of_lt_of_le (maskOf_lt_pow _) (Nat.pow_le_pow_right (by norm_num) hkge))]
    rw [testBit_lt_two_pow' (lt_of_lt_of_le (maskOf_lt_pow _) (Nat.pow_le_pow_right (by norm_num) hkge))]
    have : g.val ≠ k := by omega
    simp [this]

lemma rank8_mono (i : Fin 3) (S T : Finset (Fin 8)) (hST : S ⊆ T) :
    rank8 i.val (maskOf S) ≤ rank8 i.val (maskOf T) := by
  have hstep : ∀ (U : Finset (Fin 8)) (g : Fin 8),
      rank8 i.val (maskOf U) ≤ rank8 i.val (maskOf (insert g U)) := by
    intro U g
    rw [maskOf_insert_or]
    have hchk : checkMono8 i.val = true := by
      have hm := checkMono8_all
      simp only [Bool.and_eq_true] at hm
      fin_cases i
      · exact hm.1.1
      · exact hm.1.2
      · exact hm.2
    have h1 := allPow2_sound _ 8 0 hchk (maskOf U) (maskOf_lt_pow U)
    have h2 := allPow2_sound _ 3 0 (by simpa using h1) g.val g.isLt
    simpa using h2
  have hdiff : S ∪ (T \ S) = T := Finset.union_sdiff_of_subset hST
  rw [← hdiff]
  generalize T \ S = D
  induction D using Finset.induction_on with
  | empty => simp
  | @insert g D' hg ih =>
    rw [Finset.union_insert]
    exact le_trans ih (hstep (S ∪ D') g)

lemma val8_mono (r s : ℕ) (hrs : r ≤ s) : val8 r ≤ val8 s := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsr : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hgt1 : 1 < Real.sqrt 2 := by nlinarith
  have hlt2 : Real.sqrt 2 < 2 := by nlinarith
  induction hrs with
  | refl => exact le_rfl
  | @step m hm ih =>
    rcases m with _ | _ | _ | m3
    · simp [val8] at ih ⊢; linarith
    · simp [val8] at ih ⊢; linarith
    · simp [val8] at ih ⊢; linarith
    · simp [val8] at ih ⊢; linarith

lemma cost8_props (i : Fin 3) :
    IsNormalized (cost8 i) ∧ IsMonotone (cost8 i) ∧ IsSubadditive (cost8 i) := by
  have hnorm : IsNormalized (cost8 i) := by
    simp [IsNormalized, cost8, maskOf, rank8, val8]
  have hmono : IsMonotone (cost8 i) := fun S T hST =>
    val8_mono _ _ (rank8_mono i S T hST)
  have hsuba : IsSubadditive (cost8 i) := by
    intro S T
    by_cases hS : S = ∅
    · subst hS; simp [cost8, maskOf, rank8, val8]
    · by_cases hT : T = ∅
      · subst hT; simp [cost8, maskOf, rank8, val8]
      · have hSpos : maskOf S ≠ 0 := by
          rcases Finset.ne_empty_iff_nonempty.mp hS with ⟨g, hg⟩
          intro h0
          have hb := congrArg (fun n => n.testBit g.val) h0
          rw [testBit_maskOf, Nat.zero_testBit] at hb
          simp [hg] at hb
        have hTpos : maskOf T ≠ 0 := by
          rcases Finset.ne_empty_iff_nonempty.mp hT with ⟨g, hg⟩
          intro h0
          have hb := congrArg (fun n => n.testBit g.val) h0
          rw [testBit_maskOf, Nat.zero_testBit] at hb
          simp [hg] at hb
        have hge1 : ∀ M, M ≠ 0 → (1 : ℝ) ≤ val8 (rank8 i.val M) := by
          intro M hM
          have hr : 1 ≤ rank8 i.val M := by
            unfold rank8
            have hbeq : (M == 0) = false := beq_false_of_ne hM
            rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> omega
          exact le_trans (by simp [val8]) (val8_mono 1 _ hr)
        have hle2 : ∀ r, val8 r ≤ 2 := by
          intro r
          have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          have hsr : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
          rcases r with _ | _ | _ | r3
          · simp [val8]
          · simp [val8]
          · simp [val8]
          · simp [val8]
        have h1 := hge1 (maskOf S) hSpos
        have h2 := hge1 (maskOf T) hTpos
        have h3 := hle2 (rank8 i.val (maskOf (S ∪ T)))
        unfold cost8; linarith
  exact ⟨hnorm, hmono, hsuba⟩

def beats8 (r_sub r_aj : ℕ) : Bool := decide (r_aj < r_sub)

lemma check8_all : checkBranch (okAllocRank 8 rank8 beats8) 8 0 0 0 = true := by decide

theorem no_alphaEFX_subadditive_sqrt2 (α : ℝ) (hα : α < Real.sqrt 2) :
    (∀ i : Fin 3, IsNormalized (cost8 i) ∧ IsMonotone (cost8 i) ∧ IsSubadditive (cost8 i)) ∧
    (∀ X : Fin 3 → Finset (Fin 8), IsAllocation X → ¬ IsAlphaEFX α cost8 X) := by
  refine ⟨cost8_props, fun X hX => ?_⟩
  rcases exists_alloc_fn X hX with ⟨f, hf⟩
  have hok := checkAll_sound (okAllocRank 8 rank8 beats8) check8_all f
  have hok' : okAllocRank 8 rank8 beats8 (maskOf (X 0)) (maskOf (X 1)) (maskOf (X 2)) = true := by
    simpa [hf 0, hf 1, hf 2] using hok
  rcases okAllocRank_sound rank8 beats8 (fun k => maskOf (X k)) hok' with ⟨i, j, hij, g, hgbit, hbt⟩
  have hgmem : g ∈ X i := by
    rwa [testBit_maskOf, decide_eq_true_eq] at hgbit
  have hsub_mask : maskOf ((X i).erase g) = maskOf (X i) - 2 ^ g.val := by
    have := maskOf_erase (X i) g hgmem; omega
  rw [← hsub_mask] at hbt
  simp only [beats8, decide_eq_true_eq] at hbt
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsr : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hr_le3 : rank8 i.val (maskOf ((X i).erase g)) ≤ 3 := by
    unfold rank8; dsimp only; split_ifs <;> omega
  have hposR : 0 < cost8 i ((X i).erase g) := by
    unfold cost8
    have hr1 : 1 ≤ rank8 i.val (maskOf ((X i).erase g)) := by omega
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_trans (by simp [val8]) (val8_mono 1 _ hr1))
  have hgeR : Real.sqrt 2 * cost8 i (X j) ≤ cost8 i ((X i).erase g) := by
    unfold cost8
    set r1 := rank8 i.val (maskOf ((X i).erase g))
    set r2 := rank8 i.val (maskOf (X j))
    have hr2 : r2 ≤ 2 := by omega
    have hstep : Real.sqrt 2 * val8 r2 ≤ val8 (r2 + 1) := by
      interval_cases r2
      · simp [val8]
      · simp [val8]
      · simp [val8]
    exact le_trans hstep (val8_mono (r2 + 1) r1 hbt)
  have hnn : ∀ k S, 0 ≤ cost8 k S := fun k S => by
    rw [← (cost8_props k).1]; exact (cost8_props k).2.1 ∅ S (Finset.empty_subset S)
  exact violation_refutes_alphaEFX hα hnn i j g hgmem hposR hgeR

/-! ## 6. Theorem 2: 6-Atom Weighted-Coverage Chores (`m = 9`, `α < (1 + √37) / 6`) -/

noncomputable def atoms9 (i : Fin 3) : List (Finset (Fin 9) × ℝ) :=
  let t0 : Finset (Fin 9) := {0, 1}
  let t1 : Finset (Fin 9) := {2, 3}
  let t2 : Finset (Fin 9) := {4, 5}
  let x1 : Finset (Fin 9) := {6}
  let x2 : Finset (Fin 9) := {7}
  let y  : Finset (Fin 9) := {8}
  let (own, u, v) := match i.val with
    | 0 => (t0, t1, t2)
    | 1 => (t1, t0, t2)
    | _ => (t2, t0, t1)
  let w1 : ℝ := Real.sqrt 37 - 5
  let w2 : ℝ := 31 - 5 * Real.sqrt 37
  [(y, w1), (x1, w1), (x2, w1), (u ∪ x1 ∪ x2, w1), (v ∪ x1 ∪ x2, w1), (own ∪ y, w2)]

noncomputable def cost9 (i : Fin 3) (S : Finset (Fin 9)) : ℝ :=
  WeightedCoverage (atoms9 i) S

def rank9 (i : ℕ) (mask : ℕ) : ℕ :=
  let (own, u, v) := match i with
    | 0 => (3, 12, 48)
    | 1 => (12, 3, 48)
    | _ => (48, 3, 12)
  let k1 :=
    (if mask &&& 256 != 0 then 1 else 0) +
    (if mask &&& 64 != 0 then 1 else 0) +
    (if mask &&& 128 != 0 then 1 else 0) +
    (if mask &&& (u + 64 + 128) != 0 then 1 else 0) +
    (if mask &&& (v + 64 + 128) != 0 then 1 else 0)
  let k2 := if mask &&& (own + 256) != 0 then 1 else 0
  2 * k1 + k2

noncomputable def val9 (r : ℕ) : ℝ :=
  ((r / 2 : ℕ) : ℝ) * (Real.sqrt 37 - 5) + ((r % 2 : ℕ) : ℝ) * (31 - 5 * Real.sqrt 37)

lemma cost9_eq_val9 (i : Fin 3) (S : Finset (Fin 9)) :
    cost9 i S = val9 (rank9 i.val (maskOf S)) := by
  have h_y  : maskOf ({8} : Finset (Fin 9)) = 256 := by decide
  have h_x1 : maskOf ({6} : Finset (Fin 9)) = 64 := by decide
  have h_x2 : maskOf ({7} : Finset (Fin 9)) = 128 := by decide
  have h_0x : maskOf (({0, 1} : Finset (Fin 9)) ∪ {6} ∪ {7}) = 3 + 64 + 128 := by decide
  have h_1x : maskOf (({2, 3} : Finset (Fin 9)) ∪ {6} ∪ {7}) = 12 + 64 + 128 := by decide
  have h_2x : maskOf (({4, 5} : Finset (Fin 9)) ∪ {6} ∪ {7}) = 48 + 64 + 128 := by decide
  have h_0y : maskOf (({0, 1} : Finset (Fin 9)) ∪ {8}) = 3 + 256 := by decide
  have h_1y : maskOf (({2, 3} : Finset (Fin 9)) ∪ {8}) = 12 + 256 := by decide
  have h_2y : maskOf (({4, 5} : Finset (Fin 9)) ∪ {8}) = 48 + 256 := by decide
  have hfold : ∀ (b1 b2 b3 b4 b5 b6 : Bool),
      let w1 : ℝ := Real.sqrt 37 - 5
      let w2 : ℝ := 31 - 5 * Real.sqrt 37
      (if b1 then w1 else 0) + ((if b2 then w1 else 0) + ((if b3 then w1 else 0) +
      ((if b4 then w1 else 0) + ((if b5 then w1 else 0) + (if b6 then w2 else 0))))) =
      val9 (2 * ((if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) +
                 (if b4 then 1 else 0) + (if b5 then 1 else 0)) + (if b6 then 1 else 0)) := by
    intro b1 b2 b3 b4 b5 b6
    have hk : ∀ (k1 : ℕ) (b6 : Bool),
        (2 * k1 + (if b6 then 1 else 0)) / 2 = k1 ∧
        (2 * k1 + (if b6 then 1 else 0)) % 2 = (if b6 then 1 else 0) := by
      intro k1 b6; cases b6 <;> simp; omega
    unfold val9
    dsimp only
    rw [(hk _ b6).1, (hk _ b6).2]
    have hbit : ∀ (b : Bool) (w : ℝ),
        (if b = true then w else 0) = ((if b = true then 1 else 0 : ℕ) : ℝ) * w := by
      intro b w; cases b <;> simp
    rw [hbit b1, hbit b2, hbit b3, hbit b4, hbit b5, hbit b6]
    push_cast
    ring
  have hhit_mask : ∀ (A : Finset (Fin 9)) (w : ℝ),
      (if (S ∩ A).Nonempty then w else 0) =
      (if (maskOf S &&& maskOf A != 0) = true then w else 0) := by
    intro A w; rw [land_nonzero_iff]; by_cases h : (S ∩ A).Nonempty <;> simp [h]
  fin_cases i
  · change cost9 0 S = val9 (rank9 0 (maskOf S))
    simp only [cost9, WeightedCoverage, atoms9, rank9, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, hitInd, mul_ite, mul_one, mul_zero, add_zero, Fin.val_zero]
    rw [hhit_mask, hhit_mask, hhit_mask, hhit_mask, hhit_mask, hhit_mask,
      h_1x, h_2x, h_0y, h_y, h_x1, h_x2]
    exact hfold _ _ _ _ _ _
  · change cost9 1 S = val9 (rank9 1 (maskOf S))
    simp only [cost9, WeightedCoverage, atoms9, rank9, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, hitInd, mul_ite, mul_one, mul_zero, add_zero, Fin.val_one]
    rw [hhit_mask, hhit_mask, hhit_mask, hhit_mask, hhit_mask, hhit_mask,
      h_0x, h_2x, h_1y, h_y, h_x1, h_x2]
    exact hfold _ _ _ _ _ _
  · change cost9 2 S = val9 (rank9 2 (maskOf S))
    simp only [cost9, WeightedCoverage, atoms9, rank9, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, hitInd, mul_ite, mul_one, mul_zero, add_zero, Fin.val_two]
    rw [hhit_mask, hhit_mask, hhit_mask, hhit_mask, hhit_mask, hhit_mask,
      h_0x, h_1x, h_2y, h_y, h_x1, h_x2]
    exact hfold _ _ _ _ _ _

def minBeat37 (r : ℕ) : ℕ :=
  if r ≤ 6 then r + 1
  else if r ≤ 9 then r + 2
  else 12

def beats9 (r_sub r_aj : ℕ) : Bool :=
  decide (minBeat37 r_aj ≤ r_sub)

lemma val9_mono (r s : ℕ) (hrs : r ≤ s) : val9 r ≤ val9 s := by
  have hsq : Real.sqrt 37 * Real.sqrt 37 = 37 := Real.mul_self_sqrt (by norm_num)
  have hsr : 0 < Real.sqrt 37 := Real.sqrt_pos.mpr (by norm_num)
  have hw2 : 0 < 31 - 5 * Real.sqrt 37 := by nlinarith
  have hgap : 31 - 5 * Real.sqrt 37 < Real.sqrt 37 - 5 := by nlinarith
  induction hrs with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hstep : val9 m ≤ val9 (m + 1) := by
      unfold val9
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h1 : (k + k) / 2 = k := by omega
        have h2 : (k + k) % 2 = 0 := by omega
        have h3 : (k + k + 1) / 2 = k := by omega
        have h4 : (k + k + 1) % 2 = 1 := by omega
        rw [h1, h2, h3, h4]; simp; linarith
      · have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        have h3 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
        have h4 : (2 * k + 1 + 1) % 2 = 0 := by omega
        rw [h1, h2, h3, h4]; simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero, one_mul]
        linarith
    linarith

lemma val9_pos (r : ℕ) (hr : 1 ≤ r) : 0 < val9 r := by
  have hsq : Real.sqrt 37 * Real.sqrt 37 = 37 := Real.mul_self_sqrt (by norm_num)
  have hsr : 0 < Real.sqrt 37 := Real.sqrt_pos.mpr (by norm_num)
  have hv1 : 0 < val9 1 := by unfold val9; norm_num; nlinarith
  exact lt_of_lt_of_le hv1 (val9_mono 1 r hr)

lemma val9_beats_sound (r_sub r_aj : ℕ) (h : beats9 r_sub r_aj = true) (hsub_le : r_sub ≤ 11) :
    ((1 + Real.sqrt 37) / 6) * val9 r_aj ≤ val9 r_sub := by
  simp only [beats9, decide_eq_true_eq] at h
  have hr_aj_le9 : r_aj ≤ 9 := by
    unfold minBeat37 at h; split_ifs at h <;> omega
  have hmin : ((1 + Real.sqrt 37) / 6) * val9 r_aj ≤ val9 (minBeat37 r_aj) := by
    have hsq : Real.sqrt 37 * Real.sqrt 37 = 37 := Real.mul_self_sqrt (by norm_num)
    have hsr : 0 < Real.sqrt 37 := Real.sqrt_pos.mpr (by norm_num)
    interval_cases r_aj <;> simp [minBeat37, val9] <;> nlinarith
  exact le_trans hmin (val9_mono _ _ h)

-- Symmetry-reduced check for m = 9: by S₃ cyclic relabelling symmetry of the 3 agents
-- (which fixes y = chore 8 and permutes {0,1} -> {2,3} -> {4,5} and fixes x1=6, x2=7),
-- we only need to verify the 3^8 = 6561 allocations where chore 8 (y) is assigned to Agent 0!
lemma check9_y0 : checkBranch (okAllocRank 9 rank9 beats9) 8 256 0 0 = true := by decide

-- Cyclic relabelling on Fin 9: (0,1)->(2,3)->(4,5)->(0,1), fixing 6,7,8
def cyc9 (g : Fin 9) : Fin 9 :=
  match g.val with
  | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 0 | 5 => 1 | 6 => 6 | 7 => 7 | _ => 8

def cyc9Inv (g : Fin 9) : Fin 9 :=
  match g.val with
  | 0 => 4 | 1 => 5 | 2 => 0 | 3 => 1 | 4 => 2 | 5 => 3 | 6 => 6 | 7 => 7 | _ => 8

def cyc3 (i : Fin 3) : Fin 3 :=
  match i.val with | 0 => 1 | 1 => 2 | _ => 0

def cyc3Inv (i : Fin 3) : Fin 3 :=
  match i.val with | 0 => 2 | 1 => 0 | _ => 1

lemma cyc9_left_inv (g : Fin 9) : cyc9Inv (cyc9 g) = g := by fin_cases g <;> rfl
lemma cyc9_right_inv (g : Fin 9) : cyc9 (cyc9Inv g) = g := by fin_cases g <;> rfl
lemma cyc3_left_inv (i : Fin 3) : cyc3Inv (cyc3 i) = i := by fin_cases i <;> rfl
lemma cyc3_right_inv (i : Fin 3) : cyc3 (cyc3Inv i) = i := by fin_cases i <;> rfl

lemma cost9_cyc (i : Fin 3) (S : Finset (Fin 9)) :
    cost9 (cyc3 i) (S.image cyc9) = cost9 i S := by
  have himg : ∀ (A : Finset (Fin 9)),
      ((S.image cyc9) ∩ (A.image cyc9)).Nonempty ↔ (S ∩ A).Nonempty := by
    intro A
    constructor
    · rintro ⟨x, hx⟩
      rw [Finset.mem_inter, Finset.mem_image, Finset.mem_image] at hx
      rcases hx.1 with ⟨a, ha, rfl⟩
      rcases hx.2 with ⟨b, hb, hba⟩
      have hab : b = a := by
        have := congrArg cyc9Inv hba
        simpa [cyc9_left_inv] using this
      subst hab
      exact ⟨b, Finset.mem_inter.mpr ⟨ha, hb⟩⟩
    · rintro ⟨a, ha⟩
      rw [Finset.mem_inter] at ha
      exact ⟨cyc9 a, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem cyc9 ha.1, Finset.mem_image_of_mem cyc9 ha.2⟩⟩
  have hsets :
      ({8} : Finset (Fin 9)).image cyc9 = {8} ∧
      ({6} : Finset (Fin 9)).image cyc9 = {6} ∧
      ({7} : Finset (Fin 9)).image cyc9 = {7} ∧
      (({0, 1} : Finset (Fin 9)) ∪ {6} ∪ {7}).image cyc9 = ({2, 3} : Finset (Fin 9)) ∪ {6} ∪ {7} ∧
      (({2, 3} : Finset (Fin 9)) ∪ {6} ∪ {7}).image cyc9 = ({4, 5} : Finset (Fin 9)) ∪ {6} ∪ {7} ∧
      (({4, 5} : Finset (Fin 9)) ∪ {6} ∪ {7}).image cyc9 = ({0, 1} : Finset (Fin 9)) ∪ {6} ∪ {7} ∧
      (({0, 1} : Finset (Fin 9)) ∪ {8}).image cyc9 = ({2, 3} : Finset (Fin 9)) ∪ {8} ∧
      (({2, 3} : Finset (Fin 9)) ∪ {8}).image cyc9 = ({4, 5} : Finset (Fin 9)) ∪ {8} ∧
      (({4, 5} : Finset (Fin 9)) ∪ {8}).image cyc9 = ({0, 1} : Finset (Fin 9)) ∪ {8} := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hhit : ∀ A : Finset (Fin 9), hitInd (A.image cyc9) (S.image cyc9) = hitInd A S := by
    intro A; unfold hitInd; simp only [himg A]
  have h_y  : hitInd {8} (S.image cyc9) = hitInd {8} S := by
    conv_lhs => rw [← hsets.1]; exact hhit _
  have h_x1 : hitInd {6} (S.image cyc9) = hitInd {6} S := by
    conv_lhs => rw [← hsets.2.1]; exact hhit _
  have h_x2 : hitInd {7} (S.image cyc9) = hitInd {7} S := by
    conv_lhs => rw [← hsets.2.2.1]; exact hhit _
  have h_1x : hitInd (({2, 3} : Finset (Fin 9)) ∪ {6} ∪ {7}) (S.image cyc9) =
      hitInd (({0, 1} : Finset (Fin 9)) ∪ {6} ∪ {7}) S := by
    conv_lhs => rw [← hsets.2.2.2.1]; exact hhit _
  have h_2x : hitInd (({4, 5} : Finset (Fin 9)) ∪ {6} ∪ {7}) (S.image cyc9) =
      hitInd (({2, 3} : Finset (Fin 9)) ∪ {6} ∪ {7}) S := by
    conv_lhs => rw [← hsets.2.2.2.2.1]; exact hhit _
  have h_0x : hitInd (({0, 1} : Finset (Fin 9)) ∪ {6} ∪ {7}) (S.image cyc9) =
      hitInd (({4, 5} : Finset (Fin 9)) ∪ {6} ∪ {7}) S := by
    conv_lhs => rw [← hsets.2.2.2.2.2.1]; exact hhit _
  have h_1y : hitInd (({2, 3} : Finset (Fin 9)) ∪ {8}) (S.image cyc9) =
      hitInd (({0, 1} : Finset (Fin 9)) ∪ {8}) S := by
    conv_lhs => rw [← hsets.2.2.2.2.2.2.1]; exact hhit _
  have h_2y : hitInd (({4, 5} : Finset (Fin 9)) ∪ {8}) (S.image cyc9) =
      hitInd (({2, 3} : Finset (Fin 9)) ∪ {8}) S := by
    conv_lhs => rw [← hsets.2.2.2.2.2.2.2.1]; exact hhit _
  have h_0y : hitInd (({0, 1} : Finset (Fin 9)) ∪ {8}) (S.image cyc9) =
      hitInd (({4, 5} : Finset (Fin 9)) ∪ {8}) S := by
    conv_lhs => rw [← hsets.2.2.2.2.2.2.2.2]; exact hhit _
  fin_cases i
  · change cost9 1 (S.image cyc9) = cost9 0 S
    simp only [cost9, WeightedCoverage, atoms9, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Fin.val_zero, Fin.val_one]
    rw [h_y, h_x1, h_x2, h_0x, h_2x, h_1y]; ring
  · change cost9 2 (S.image cyc9) = cost9 1 S
    simp only [cost9, WeightedCoverage, atoms9, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Fin.val_one, Fin.val_two]
    rw [h_y, h_x1, h_x2, h_0x, h_1x, h_2y]; ring
  · change cost9 0 (S.image cyc9) = cost9 2 S
    simp only [cost9, WeightedCoverage, atoms9, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Fin.val_zero, Fin.val_two]
    rw [h_y, h_x1, h_x2, h_1x, h_2x, h_0y]

lemma alphaEFX_cyc9 {α : ℝ} {X : Fin 3 → Finset (Fin 9)} (h : IsAlphaEFX α cost9 X) :
    IsAlphaEFX α cost9 (fun i => (X (cyc3Inv i)).image cyc9) := by
  intro i j e he
  rw [Finset.mem_image] at he
  rcases he with ⟨e0, he0, rfl⟩
  have hinj : Function.Injective cyc9 := Function.LeftInverse.injective cyc9_left_inv
  have herase : ((X (cyc3Inv i)).image cyc9).erase (cyc9 e0) = ((X (cyc3Inv i)).erase e0).image cyc9 :=
    (Finset.image_erase hinj (X (cyc3Inv i)) e0).symm
  rw [herase]
  have h1 : cost9 i (((X (cyc3Inv i)).erase e0).image cyc9) = cost9 (cyc3Inv i) ((X (cyc3Inv i)).erase e0) := by
    have := cost9_cyc (cyc3Inv i) ((X (cyc3Inv i)).erase e0)
    rwa [cyc3_right_inv] at this
  have h2 : cost9 i ((X (cyc3Inv j)).image cyc9) = cost9 (cyc3Inv i) (X (cyc3Inv j)) := by
    have := cost9_cyc (cyc3Inv i) (X (cyc3Inv j))
    rwa [cyc3_right_inv] at this
  rw [h1, h2]
  exact h (cyc3Inv i) (cyc3Inv j) e0 he0

lemma alloc_cyc9 {X : Fin 3 → Finset (Fin 9)} (hX : IsAllocation X) :
    IsAllocation (fun i => (X (cyc3Inv i)).image cyc9) := by
  have hinj : Function.Injective cyc9 := Function.LeftInverse.injective cyc9_left_inv
  constructor
  · intro i j hij
    have hij' : cyc3Inv i ≠ cyc3Inv j := fun h => hij (by rw [← cyc3_right_inv i, ← cyc3_right_inv j, h])
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx1 hx2
    rcases hx1 with ⟨a, ha, rfl⟩
    rcases hx2 with ⟨b, hb, hba⟩
    have hab : b = a := hinj hba
    subst hab
    exact Finset.disjoint_left.mp (hX.1 _ _ hij') ha hb
  · ext g
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, iff_true]
    have hg : cyc9Inv g ∈ Finset.univ.biUnion X := by rw [hX.2]; exact Finset.mem_univ _
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hg
    rcases hg with ⟨i, hi⟩
    exact ⟨cyc3 i, cyc9Inv g, by rwa [cyc3_left_inv], cyc9_right_inv g⟩

lemma no_alphaEFX_submodular_sqrt37_y0 (α : ℝ) (hα : α < (1 + Real.sqrt 37) / 6)
    (X : Fin 3 → Finset (Fin 9)) (hX : IsAllocation X) (hy0 : (8 : Fin 9) ∈ X 0)
    (hnn : ∀ k S, 0 ≤ cost9 k S) :
    ¬ IsAlphaEFX α cost9 X := by
  rcases exists_alloc_fn X hX with ⟨f, hf⟩
  have hf8 : f 8 = 0 := by
    rw [hf 0] at hy0; simpa [allocOf] using hy0
  have hchk := checkBranch_sound (okAllocRank 9 rank9 beats9) 8 (by norm_num) 256 0 0 check9_y0 f
  have hfilt0 : 256 + ∑ g ∈ Finset.univ.filter (fun g : Fin 9 => g.val < 8 ∧ f g = 0), 2 ^ g.val =
      maskOf (X 0) := by
    rw [hf 0]
    have hsplit : allocOf f 0 = insert 8 (Finset.univ.filter (fun g : Fin 9 => g.val < 8 ∧ f g = 0)) := by
      ext g
      simp only [allocOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hfg
        by_cases hg8 : g = 8
        · exact Or.inl hg8
        · exact Or.inr ⟨by have := g.isLt; have : g.val ≠ 8 := fun h => hg8 (Fin.ext h); omega, hfg⟩
      · rintro (rfl | ⟨_, hfg⟩)
        · exact hf8
        · exact hfg
    have hnot8 : (8 : Fin 9) ∉ Finset.univ.filter (fun g : Fin 9 => g.val < 8 ∧ f g = 0) := by simp
    rw [hsplit, maskOf, Finset.sum_insert hnot8]; norm_num
  have hfilt1 : 0 + ∑ g ∈ Finset.univ.filter (fun g : Fin 9 => g.val < 8 ∧ f g = 1), 2 ^ g.val =
      maskOf (X 1) := by
    rw [hf 1, zero_add]
    congr 1; ext g
    simp only [allocOf, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro hfg
      refine ⟨?_, hfg⟩
      have hne : g ≠ 8 := fun h => by subst h; rw [hf8] at hfg; exact absurd hfg (by decide)
      have := g.isLt; have : g.val ≠ 8 := fun h => hne (Fin.ext h); omega
  have hfilt2 : 0 + ∑ g ∈ Finset.univ.filter (fun g : Fin 9 => g.val < 8 ∧ f g = 2), 2 ^ g.val =
      maskOf (X 2) := by
    rw [hf 2, zero_add]
    congr 1; ext g
    simp only [allocOf, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro hfg
      refine ⟨?_, hfg⟩
      have hne : g ≠ 8 := fun h => by subst h; rw [hf8] at hfg; exact absurd hfg (by decide)
      have := g.isLt; have : g.val ≠ 8 := fun h => hne (Fin.ext h); omega
  rw [hfilt0, hfilt1, hfilt2] at hchk
  rcases okAllocRank_sound rank9 beats9 (fun k => maskOf (X k)) hchk with ⟨i, j, hij, g, hgbit, hbt⟩
  have hgmem : g ∈ X i := by rwa [testBit_maskOf, decide_eq_true_eq] at hgbit
  have hsub_mask : maskOf ((X i).erase g) = maskOf (X i) - 2 ^ g.val := by
    have := maskOf_erase (X i) g hgmem; omega
  rw [← hsub_mask] at hbt
  have hr_le11 : rank9 i.val (maskOf ((X i).erase g)) ≤ 11 := by
    have hle1 : ∀ b : Bool, (if b = true then 1 else 0) ≤ 1 := fun b => by cases b <;> simp
    set M := maskOf ((X i).erase g)
    unfold rank9
    fin_cases i <;> dsimp only <;>
      linarith [hle1 ((M &&& 256) != 0),
                hle1 ((M &&& 64) != 0),
                hle1 ((M &&& 128) != 0),
                hle1 ((M &&& (12 + 64 + 128)) != 0),
                hle1 ((M &&& (48 + 64 + 128)) != 0),
                hle1 ((M &&& (3 + 64 + 128)) != 0),
                hle1 ((M &&& (3 + 256)) != 0),
                hle1 ((M &&& (12 + 256)) != 0),
                hle1 ((M &&& (48 + 256)) != 0)]
  have hposR : 0 < cost9 i ((X i).erase g) := by
    rw [cost9_eq_val9]
    simp only [beats9, decide_eq_true_eq] at hbt
    have hr1 : 1 ≤ rank9 i.val (maskOf ((X i).erase g)) := by
      unfold minBeat37 at hbt; split_ifs at hbt <;> omega
    exact val9_pos _ hr1
  have hgeR : ((1 + Real.sqrt 37) / 6) * cost9 i (X j) ≤ cost9 i ((X i).erase g) := by
    rw [cost9_eq_val9, cost9_eq_val9]
    exact val9_beats_sound _ _ hbt hr_le11
  exact violation_refutes_alphaEFX hα hnn i j g hgmem hposR hgeR

theorem no_alphaEFX_submodular_sqrt37 (α : ℝ) (hα : α < (1 + Real.sqrt 37) / 6) :
    (∀ i : Fin 3, IsNormalized (cost9 i) ∧ IsMonotone (cost9 i) ∧
      IsSubmodular (cost9 i) ∧ IsSubadditive (cost9 i)) ∧
    (∀ X : Fin 3 → Finset (Fin 9), IsAllocation X → ¬ IsAlphaEFX α cost9 X) := by
  have hsq : Real.sqrt 37 * Real.sqrt 37 = 37 := Real.mul_self_sqrt (by norm_num)
  have hsr : 0 < Real.sqrt 37 := Real.sqrt_pos.mpr (by norm_num)
  have hw1 : (0 : ℝ) ≤ Real.sqrt 37 - 5 := by nlinarith
  have hw2 : (0 : ℝ) ≤ 31 - 5 * Real.sqrt 37 := by nlinarith
  have hprops : ∀ i : Fin 3, IsNormalized (cost9 i) ∧ IsMonotone (cost9 i) ∧
      IsSubmodular (cost9 i) ∧ IsSubadditive (cost9 i) := by
    intro i
    have hw : ∀ p ∈ atoms9 i, 0 ≤ p.2 := by
      fin_cases i <;> intro p hp <;> simp [atoms9] at hp <;>
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hn := weightedCoverage_normalized (atoms9 i)
    have hm := weightedCoverage_monotone (atoms9 i) hw
    have hs := weightedCoverage_submodular (atoms9 i) hw
    exact ⟨hn, hm, hs, submodular_to_subadditive _ hn hm hs⟩
  have hnn : ∀ k S, 0 ≤ cost9 k S := fun k S => by
    rw [← (hprops k).1]; exact (hprops k).2.1 ∅ S (Finset.empty_subset S)
  refine ⟨hprops, fun X hX hefx => ?_⟩
  have h8mem : (8 : Fin 9) ∈ Finset.univ.biUnion X := by rw [hX.2]; exact Finset.mem_univ _
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at h8mem
  rcases h8mem with ⟨owner, h8⟩
  fin_cases owner
  · exact no_alphaEFX_submodular_sqrt37_y0 α hα X hX h8 hnn hefx
  · -- owner = 1: apply cyc9 twice so 8 lands in Agent 0
    let X1 := fun i => (X (cyc3Inv i)).image cyc9
    let X2 := fun i => (X1 (cyc3Inv i)).image cyc9
    have hX2 : IsAllocation X2 := alloc_cyc9 (alloc_cyc9 hX)
    have hefx2 : IsAlphaEFX α cost9 X2 := alphaEFX_cyc9 (alphaEFX_cyc9 hefx)
    have hy0 : (8 : Fin 9) ∈ X2 0 := by
      show (8 : Fin 9) ∈ ((X 1).image cyc9).image cyc9
      exact Finset.mem_image.mpr ⟨8, Finset.mem_image.mpr ⟨8, h8, rfl⟩, rfl⟩
    exact no_alphaEFX_submodular_sqrt37_y0 α hα X2 hX2 hy0 hnn hefx2
  · -- owner = 2: apply cyc9 once so 8 lands in Agent 0
    let X1 := fun i => (X (cyc3Inv i)).image cyc9
    have hX1 : IsAllocation X1 := alloc_cyc9 hX
    have hefx1 : IsAlphaEFX α cost9 X1 := alphaEFX_cyc9 hefx
    have hy0 : (8 : Fin 9) ∈ X1 0 := by
      show (8 : Fin 9) ∈ (X 2).image cyc9
      exact Finset.mem_image.mpr ⟨8, h8, rfl⟩
    exact no_alphaEFX_submodular_sqrt37_y0 α hα X1 hX1 hy0 hnn hefx1

end ChoresEfxInapprox
