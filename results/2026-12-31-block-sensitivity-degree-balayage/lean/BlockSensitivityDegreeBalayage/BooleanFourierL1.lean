module

public import Mathlib
public import BlockSensitivityDegreeBalayage.BlockSensitivityDeg

@[expose] public section

/-!
# End-to-End Boolean Function Fourier L1 Bound in Lean 4

Proves from first principles (zero `sorry`, zero custom axioms) that for EVERY
`±1`-valued Boolean function `g : (Fin n → Bool) → ℝ` of real polynomial degree `≤ d`
(with `1 ≤ d`):
  `∑ S : Finset (Fin n), |fourierHat g S| ≤ 2^(d - 1)`.

Steps:
1. Walsh-Fourier characters `chi S x` and orthogonality (`chi_orthog`).
2. Parseval's identity (`boolean_parseval`): `∑ S, (fourierHat g S)^2 = 1`.
3. Fourier expansion & subcube restriction identity (`fourier_restriction_sum`).
4. Parity of `±1` sums (`even_sum_pm_one`) and downward induction on `d - |S|`
   giving `2^(d - 1) * fourierHat g S ∈ ℤ` (`boolean_fourier_granularity`).
5. Combine with `BlockSensitivityDeg.fourier_l1_granularity` to conclude
   `boolean_fourier_l1_bound`.
-/

namespace BooleanFourierL1

open Finset BigOperators

/-- Sign encoding of a Boolean bit: `false ↦ +1`, `true ↦ -1`. -/
def boolSign (b : Bool) : ℝ := if b then -1 else 1

@[simp] lemma boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by
  cases b <;> norm_num [boolSign]

@[simp] lemma boolSign_false : boolSign false = 1 := rfl
@[simp] lemma boolSign_true : boolSign true = -1 := rfl

lemma boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> norm_num [boolSign]

/-- Walsh-Fourier character `χ_S(x) = ∏_{i ∈ S} (-1)^{x_i}`. -/
def chi {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, boolSign (x i)

lemma chi_mul {n : ℕ} (S T : Finset (Fin n)) (x : Fin n → Bool) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  classical
  simp only [chi]
  have hST : ∀ i : Fin n,
      (if i ∈ S then boolSign (x i) else 1) * (if i ∈ T then boolSign (x i) else 1) =
        if i ∈ symmDiff S T then boolSign (x i) else 1 := by
    intro i
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
      simp [hS, hT, Finset.mem_symmDiff, boolSign_mul_self]
  calc
    (∏ i ∈ S, boolSign (x i)) * (∏ i ∈ T, boolSign (x i))
        = (∏ i : Fin n, if i ∈ S then boolSign (x i) else 1) *
            (∏ i : Fin n, if i ∈ T then boolSign (x i) else 1) := by
          simp [Finset.prod_ite_mem]
    _ = ∏ i : Fin n, ((if i ∈ S then boolSign (x i) else 1) *
          (if i ∈ T then boolSign (x i) else 1)) := by
          rw [← Finset.prod_mul_distrib]
    _ = ∏ i : Fin n, (if i ∈ symmDiff S T then boolSign (x i) else 1) := by
          apply Finset.prod_congr rfl; intro i _; exact hST i
    _ = ∏ i ∈ symmDiff S T, boolSign (x i) := by
          simp [Finset.prod_ite_mem]

lemma sum_chi_eq {n : ℕ} (S : Finset (Fin n)) :
    ∑ x : Fin n → Bool, chi S x = if S = ∅ then (2 : ℝ) ^ n else 0 := by
  classical
  have hprod : ∑ x : Fin n → Bool, chi S x =
      ∏ i : Fin n, ∑ b : Bool, (if i ∈ S then boolSign b else 1) := by
    have h1 : ∀ x : Fin n → Bool, chi S x = ∏ i : Fin n, (if i ∈ S then boolSign (x i) else 1) := by
      intro x; simp [chi, Finset.prod_ite_mem]
    simp_rw [h1]
    exact (Fintype.prod_sum (fun i b => if i ∈ S then boolSign b else 1)).symm
  rw [hprod]
  by_cases hS : S = ∅
  · subst hS
    simp [Fintype.sum_bool]
  · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    rw [if_neg hS]
    apply Finset.prod_eq_zero (Finset.mem_univ i₀)
    simp [hi₀, Fintype.sum_bool, boolSign]

/-- Orthogonality of Walsh characters on `{0, 1}^n`. -/
theorem chi_orthog {n : ℕ} (S T : Finset (Fin n)) :
    ∑ x : Fin n → Bool, chi S x * chi T x = if S = T then (2 : ℝ) ^ n else 0 := by
  simp_rw [chi_mul]
  rw [sum_chi_eq]
  simp [symmDiff_eq_bot]

/-- Fourier coefficient `ĝ(S) = 2^{-n} ∑_x g(x) χ_S(x)`. -/
noncomputable def fourierHat {n : ℕ} (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  (∑ x : Fin n → Bool, g x * chi S x) / (2 : ℝ) ^ n

/-- Dual orthogonality: `∑_S χ_S(x) χ_S(y) = 2^n` if `x = y`, else `0`. -/
lemma sum_chi_dual {n : ℕ} (x y : Fin n → Bool) :
    ∑ S : Finset (Fin n), chi S x * chi S y = if x = y then (2 : ℝ) ^ n else 0 := by
  classical
  have h1 : ∀ S : Finset (Fin n), chi S x * chi S y = ∏ i ∈ S, (boolSign (x i) * boolSign (y i)) := by
    intro S; simp only [chi, Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [show (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset by simp]
  rw [← Finset.prod_one_add (s := (Finset.univ : Finset (Fin n)))
      (f := fun i => boolSign (x i) * boolSign (y i))]
  by_cases hxy : x = y
  · subst hxy
    simp only [boolSign_mul_self, if_true]
    norm_num
  · rw [if_neg hxy]
    have hne : ∃ i : Fin n, x i ≠ y i := by
      by_contra h
      push_neg at h
      exact hxy (funext h)
    rcases hne with ⟨i₀, hi₀⟩
    apply Finset.prod_eq_zero (Finset.mem_univ i₀)
    cases hx : x i₀ <;> cases hy : y i₀ <;> simp_all [boolSign]

/-- Fourier inversion formula: `g(x) = ∑_S ĝ(S) χ_S(x)`. -/
theorem fourier_inversion {n : ℕ} (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    ∑ S : Finset (Fin n), fourierHat g S * chi S x = g x := by
  classical
  have h2pos : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  simp only [fourierHat, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [div_eq_iff h2pos]
  calc
    ∑ S : Finset (Fin n), (∑ y : Fin n → Bool, g y * chi S y) * chi S x
        = ∑ S : Finset (Fin n), ∑ y : Fin n → Bool, g y * (chi S y * chi S x) := by
          apply Finset.sum_congr rfl; intro S _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro y _; ring
    _ = ∑ y : Fin n → Bool, g y * ∑ S : Finset (Fin n), chi S y * chi S x := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro y _
          rw [Finset.mul_sum]
    _ = ∑ y : Fin n → Bool, g y * (if y = x then (2 : ℝ) ^ n else 0) := by
          apply Finset.sum_congr rfl; intro y _; rw [sum_chi_dual]
    _ = g x * (2 : ℝ) ^ n := by
          simp

/-- **Parseval's Identity** for `±1`-valued Boolean functions: `∑_S ĝ(S)^2 = 1`. -/
theorem boolean_parseval {n : ℕ} (g : (Fin n → Bool) → ℝ)
    (hbool : ∀ x, g x = 1 ∨ g x = -1) :
    ∑ S : Finset (Fin n), (fourierHat g S) ^ 2 = 1 := by
  classical
  have h2pos : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  have hsq : ∀ x, g x ^ 2 = 1 := by
    intro x; rcases hbool x with h | h <;> rw [h] <;> norm_num
  have hsum_sq : ∑ x : Fin n → Bool, g x ^ 2 = (2 : ℝ) ^ n := by
    simp [hsq, Fintype.card_fun, Fintype.card_bool]
  have hL : ∑ S : Finset (Fin n), (fourierHat g S) ^ 2 * (2 : ℝ) ^ n =
      ∑ x : Fin n → Bool, g x ^ 2 := by
    calc
      ∑ S : Finset (Fin n), (fourierHat g S) ^ 2 * (2 : ℝ) ^ n
          = ∑ S : Finset (Fin n), fourierHat g S * (∑ x : Fin n → Bool, g x * chi S x) := by
            apply Finset.sum_congr rfl; intro S _
            simp only [fourierHat, sq]
            field_simp [h2pos]
      _ = ∑ S : Finset (Fin n), ∑ x : Fin n → Bool, g x * (fourierHat g S * chi S x) := by
            apply Finset.sum_congr rfl; intro S _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro x _; ring
      _ = ∑ x : Fin n → Bool, g x * (∑ S : Finset (Fin n), fourierHat g S * chi S x) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.mul_sum]
      _ = ∑ x : Fin n → Bool, g x ^ 2 := by
            apply Finset.sum_congr rfl; intro x _
            rw [fourier_inversion, sq]
  rw [← Finset.sum_mul] at hL
  rw [hsum_sq] at hL
  exact mul_right_cancel₀ h2pos (by simpa using hL)

/-! ## Subcube Restriction & Fourier Granularity (`2^(d-1) * ĝ(S) ∈ ℤ`) -/

/-- Restrict `x : T → Bool` to a full input `Fin n → Bool` by setting coordinates outside `T` to `false`. -/
def extendFalse {n : ℕ} (T : Finset (Fin n)) (y : T → Bool) : Fin n → Bool :=
  fun i => if hi : i ∈ T then y ⟨i, hi⟩ else false

lemma chi_extendFalse {n : ℕ} (T U : Finset (Fin n)) (y : T → Bool) :
    chi U (extendFalse T y) = ∏ i ∈ U ∩ T, boolSign (extendFalse T y i) := by
  classical
  simp only [chi]
  symm
  apply Finset.prod_subset Finset.inter_subset_left
  intro i hiU hiNotInter
  have hiNotT : i ∉ T := fun hT => hiNotInter (Finset.mem_inter.mpr ⟨hiU, hT⟩)
  simp [extendFalse, hiNotT]

/-- Subcube Fourier coefficient of `g` restricted to `T` at `S ⊆ T`. -/
noncomputable def subcubeSum {n : ℕ} (g : (Fin n → Bool) → ℝ)
    (T S : Finset (Fin n)) : ℝ :=
  ∑ y : T → Bool, g (extendFalse T y) * chi S (extendFalse T y)

/-- **Subcube Restriction Formula**:
For `S ⊆ T`, `2^{-|T|} ∑_{y : T → Bool} g(extendFalse T y) χ_S(y) = ∑_{U : U ∩ T = S} ĝ(U)`. -/
theorem subcube_fourier_sum {n : ℕ} (g : (Fin n → Bool) → ℝ)
    (T S : Finset (Fin n)) (hST : S ⊆ T) :
    subcubeSum g T S / (2 : ℝ) ^ T.card =
      ∑ U ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun U => U ∩ T = S), fourierHat g U := by
  classical
  have h2T : ((2 : ℝ) ^ T.card) ≠ 0 := by positivity
  rw [div_eq_iff h2T]
  -- Expand g(extendFalse T y) via Fourier inversion
  have hexp : subcubeSum g T S =
      ∑ U : Finset (Fin n), fourierHat g U *
        (∑ y : T → Bool, chi U (extendFalse T y) * chi S (extendFalse T y)) := by
    simp only [subcubeSum]
    calc
      ∑ y : T → Bool, g (extendFalse T y) * chi S (extendFalse T y)
          = ∑ y : T → Bool, (∑ U : Finset (Fin n), fourierHat g U * chi U (extendFalse T y)) *
              chi S (extendFalse T y) := by
            apply Finset.sum_congr rfl; intro y _; rw [fourier_inversion]
      _ = ∑ y : T → Bool, ∑ U : Finset (Fin n),
            fourierHat g U * (chi U (extendFalse T y) * chi S (extendFalse T y)) := by
            apply Finset.sum_congr rfl; intro y _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro U _; ring
      _ = ∑ U : Finset (Fin n), fourierHat g U *
            (∑ y : T → Bool, chi U (extendFalse T y) * chi S (extendFalse T y)) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro U _
            rw [Finset.mul_sum]
  rw [hexp]
  -- Evaluate inner sum over y : T → Bool
  have hinner : ∀ U : Finset (Fin n),
      ∑ y : T → Bool, chi U (extendFalse T y) * chi S (extendFalse T y) =
        if U ∩ T = S then (2 : ℝ) ^ T.card else 0 := by
    intro U
    have hprod_y : ∀ y : T → Bool,
        chi U (extendFalse T y) * chi S (extendFalse T y) =
          ∏ i : T, (if i.val ∈ symmDiff (U ∩ T) S then boolSign (y i) else 1) := by
      intro y
      rw [chi_extendFalse T U y, chi_extendFalse T S y]
      have hS_inter : S ∩ T = S := Finset.inter_eq_left.mpr hST
      rw [hS_inter]
      have hprod_sub : ∀ A : Finset (Fin n), A ⊆ T →
          (∏ i ∈ A, boolSign (extendFalse T y i)) =
            ∏ i : T, (if i.val ∈ A then boolSign (y i) else 1) := by
        intro A hAT
        rw [← Finset.prod_filter]
        refine Finset.prod_bij (fun i hi => (⟨i, hAT hi⟩ : T)) ?_ ?_ ?_ ?_
        · intro i hi; simp [hi]
        · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
        · intro b hb; refine ⟨b.val, (Finset.mem_filter.mp hb).2, rfl⟩
        · intro i hi; simp [extendFalse, hAT hi]
      rw [hprod_sub (U ∩ T) Finset.inter_subset_right, hprod_sub S hST, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro i _
      by_cases hA : i.val ∈ U ∩ T <;> by_cases hB : i.val ∈ S <;>
        simp [hA, hB, Finset.mem_symmDiff, boolSign_mul_self]
    simp_rw [hprod_y]
    rw [← Fintype.prod_sum (fun (i : T) (b : Bool) =>
      if i.val ∈ symmDiff (U ∩ T) S then boolSign b else 1)]
    by_cases heq : U ∩ T = S
    · rw [if_pos heq, heq, symmDiff_self]
      simp [Fintype.sum_bool]
    · rw [if_neg heq]
      have hne : (symmDiff (U ∩ T) S).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        exact heq (symmDiff_eq_bot.mp hemp)
      rcases hne with ⟨i₀, hi₀⟩
      have hi₀T : i₀ ∈ T := by
        rcases Finset.mem_symmDiff.mp hi₀ with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact (Finset.mem_inter.mp h1).2
        · exact hST h2
      apply Finset.prod_eq_zero (Finset.mem_univ ⟨i₀, hi₀T⟩)
      simp [hi₀, Fintype.sum_bool, boolSign]
  simp_rw [hinner]
  rw [Finset.sum_mul, Finset.sum_filter]
  apply Finset.sum_congr rfl; intro U _
  split_ifs <;> ring

/-- The sum of `2^k` values in `{+1, -1}` is even whenever `k ≥ 1`. -/
lemma even_subcubeSum_int {n : ℕ} (g : (Fin n → Bool) → ℝ)
    (hbool : ∀ x, g x = 1 ∨ g x = -1) (T S : Finset (Fin n)) (hT : 1 ≤ T.card) :
    ∃ m : ℤ, subcubeSum g T S = 2 * (m : ℝ) := by
  classical
  -- Each summand g(x) * chi S x is +1 or -1
  have hterm : ∀ y : T → Bool,
      g (extendFalse T y) * chi S (extendFalse T y) = 1 ∨
      g (extendFalse T y) * chi S (extendFalse T y) = -1 := by
    intro y
    have hchi : ∀ A : Finset (Fin n), ∀ z, chi A z = 1 ∨ chi A z = -1 := by
      intro A z
      induction A using Finset.induction_on with
      | empty => left; simp [chi]
      | insert a s ha ih =>
        rw [chi, Finset.prod_insert ha]
        rcases ih with h | h <;> cases z a <;> simp_all [chi, boolSign]
    rcases hbool (extendFalse T y) with hg | hg <;>
      rcases hchi S (extendFalse T y) with hc | hc <;>
      simp [hg, hc]
  -- Pick integer values z y ∈ {1, -1}
  choose z hz_eq hz_pm using fun y : T → Bool =>
    show ∃ v : ℤ, g (extendFalse T y) * chi S (extendFalse T y) = (v : ℝ) ∧ (v = 1 ∨ v = -1) by
      rcases hterm y with h | h
      · exact ⟨1, by simpa using h, Or.inl rfl⟩
      · exact ⟨-1, by simpa using h, Or.inr rfl⟩
  have hsum_cast : subcubeSum g T S = ((∑ y : T → Bool, z y : ℤ) : ℝ) := by
    simp only [subcubeSum, Int.cast_sum]
    apply Finset.sum_congr rfl; intro y _; exact hz_eq y
  -- Prove 2 ∣ ∑ y, z y since each z y ≡ 1 (mod 2) and |T → Bool| = 2^|T| is even
  have hodd : ∀ y : T → Bool, (z y - 1) % 2 = 0 := by
    intro y; rcases hz_pm y with h | h <;> simp [h]
  have heven_diff : 2 ∣ ∑ y : T → Bool, (z y - 1) := by
    apply Finset.dvd_sum; intro y _
    exact Int.dvd_of_emod_eq_zero (hodd y)
  have hcard_even : (2 : ℤ) ∣ (Fintype.card (T → Bool) : ℤ) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    have : 2 ^ T.card = 2 * 2 ^ (T.card - 1) := by
      cases hc : T.card with
      | zero => omega
      | succ k => simp [pow_succ, mul_comm]
    rw [this]; push_cast; exact dvd_mul_right 2 _
  have hsum_even : (2 : ℤ) ∣ ∑ y : T → Bool, z y := by
    have hsplit : ∑ y : T → Bool, z y = (∑ y : T → Bool, (z y - 1)) + (Fintype.card (T → Bool) : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      ring
    rw [hsplit]
    exact dvd_add heven_diff hcard_even
  rcases hsum_even with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  rw [hsum_cast, hm]
  push_cast
  ring

/-- **Fourier Granularity Theorem**:
For any `±1`-valued Boolean function `g : (Fin n → Bool) → ℝ` of degree `≤ d` (`1 ≤ d`),
every Fourier coefficient satisfies `2^(d - 1) * ĝ(S) ∈ ℤ`. -/
theorem boolean_fourier_granularity {n : ℕ} (d : ℕ) (hd : 1 ≤ d)
    (g : (Fin n → Bool) → ℝ)
    (hbool : ∀ x, g x = 1 ∨ g x = -1)
    (hdeg : ∀ S : Finset (Fin n), d < S.card → fourierHat g S = 0) :
    ∀ S : Finset (Fin n), ∃ m : ℤ, (2 : ℝ) ^ (d - 1) * fourierHat g S = (m : ℝ) := by
  classical
  -- Prove by strong induction on k = d - S.card (for S.card ≤ d)
  suffices hmain : ∀ k : ℕ, ∀ S : Finset (Fin n), S.card ≤ d → d - S.card = k →
      ∃ m : ℤ, (2 : ℝ) ^ (d - 1) * fourierHat g S = (m : ℝ) by
    intro S
    by_cases hle : S.card ≤ d
    · exact hmain (d - S.card) S hle rfl
    · refine ⟨0, ?_⟩
      rw [hdeg S (by omega)]
      simp
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hSle hk
    -- Handle n = 0 separately (g is constant ±1, so 2^(d-1) * ĝ(∅) = ±2^(d-1) ∈ ℤ)
    by_cases hn0 : n = 0
    · subst hn0
      have hSempty : S = ∅ := Finset.eq_empty_of_isEmpty S
      subst hSempty
      have h0 : fourierHat g ∅ = g Fin.elim0 := by
        simp only [fourierHat, chi, Finset.prod_empty, mul_one, pow_zero, div_one]
        rw [Fintype.sum_unique]
        congr 1
      rw [h0]
      rcases hbool Fin.elim0 with h | h
      · refine ⟨(2 : ℤ) ^ (d - 1), ?_⟩; rw [h]; push_cast; ring
      · refine ⟨-((2 : ℤ) ^ (d - 1)), ?_⟩; rw [h]; push_cast; ring
    -- Now n ≥ 1. Pick a superset T ⊇ S of size min(d, n) ≥ 1!
    have hn1 : 1 ≤ n := by omega
    have hT_exists : ∃ T : Finset (Fin n), S ⊆ T ∧ T.card = min d n := by
      have hsub_card : min d n - S.card ≤ (Finset.univ \ S).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        have : S.card ≤ n := by simpa using Finset.card_le_univ S
        omega
      obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hsub_card
      refine ⟨S ∪ A, Finset.subset_union_left, ?_⟩
      have hdisj : Disjoint S A := by
        rw [Finset.disjoint_left]
        intro x hxS hxA
        exact (Finset.mem_sdiff.mp (hAsub hxA)).2 hxS
      rw [Finset.card_union_of_disjoint hdisj, hAcard]
      have : S.card ≤ n := by simpa using Finset.card_le_univ S
      omega
    rcases hT_exists with ⟨T, hST, hTcard⟩
    have hT1 : 1 ≤ T.card := by omega
    have hTled : T.card ≤ d := by omega
    -- Subcube restriction formula: subcubeSum g T S / 2^|T| = ĝ(S) + ∑_{U ≠ S, U ∩ T = S} ĝ(U)
    have hres := subcube_fourier_sum g T S hST
    obtain ⟨m0, hm0⟩ := even_subcubeSum_int g hbool T S hT1
    have hLHS_int : ∃ mL : ℤ, (2 : ℝ) ^ (d - 1) * (subcubeSum g T S / (2 : ℝ) ^ T.card) = (mL : ℝ) := by
      refine ⟨m0 * (2 : ℤ) ^ (d - T.card), ?_⟩
      rw [hm0]
      have hpow : (2 : ℝ) ^ (d - 1) * (2 : ℝ) = (2 : ℝ) ^ (d - T.card) * (2 : ℝ) ^ T.card := by
        rw [← pow_succ, ← pow_add]
        congr 1; omega
      have h2T : ((2 : ℝ) ^ T.card) ≠ 0 := by positivity
      field_simp [h2T]
      push_cast
      linarith [mul_comm (m0 : ℝ) ((2 : ℝ) ^ (d - T.card)),
        show (2 : ℝ) ^ (d - 1) * (2 * (m0 : ℝ)) = (m0 : ℝ) * ((2 : ℝ) ^ (d - 1) * 2) by ring,
        show (2 : ℝ) ^ (d - 1) * 2 * (m0 : ℝ) = (2 : ℝ) ^ (d - T.card) * (2 : ℝ) ^ T.card * (m0 : ℝ) by rw [hpow]]
    -- Split the filter into {S} and the rest (where every U has |U| > |S|)
    let F := (Finset.univ : Finset (Finset (Fin n))).filter (fun U => U ∩ T = S)
    have hSinF : S ∈ F := by
      simp [F, Finset.inter_eq_left.mpr hST]
    have hsplit : ∑ U ∈ F, fourierHat g U = fourierHat g S + ∑ U ∈ F.erase S, fourierHat g U := by
      rw [← Finset.add_sum_erase F (fun U => fourierHat g U) hSinF]
    -- Every U ∈ F.erase S has S ⊂ U, hence |U| > |S|, so 2^(d-1)*ĝ(U) ∈ ℤ by IH (or 0 if |U| > d)!
    have hrest_int : ∃ mR : ℤ,
        (2 : ℝ) ^ (d - 1) * (∑ U ∈ F.erase S, fourierHat g U) = (mR : ℝ) := by
      rw [Finset.mul_sum]
      have hterm_int : ∀ U ∈ F.erase S, ∃ mU : ℤ, (2 : ℝ) ^ (d - 1) * fourierHat g U = (mU : ℝ) := by
        intro U hU
        have hUneS : U ≠ S := (Finset.mem_erase.mp hU).1
        have hUinter : U ∩ T = S := (Finset.mem_filter.mp (Finset.mem_erase.mp hU).2).2
        have hSsubU : S ⊆ U := by rw [← hUinter]; exact Finset.inter_subset_left
        have hScard_lt : S.card < U.card := by
          apply Finset.card_lt_card
          exact lt_of_le_of_ne hSsubU hUneS.symm
        by_cases hUle : U.card ≤ d
        · exact ih (d - U.card) (by omega) U hUle rfl
        · refine ⟨0, ?_⟩
          rw [hdeg U (by omega)]
          simp
      choose f hf using hterm_int
      refine ⟨∑ U ∈ (F.erase S).attach, f U.val U.property, ?_⟩
      rw [Int.cast_sum, ← Finset.sum_attach (F.erase S)]
      apply Finset.sum_congr rfl; intro U _
      exact hf U.val U.property
    rcases hLHS_int with ⟨mL, hmL⟩
    rcases hrest_int with ⟨mR, hmR⟩
    refine ⟨mL - mR, ?_⟩
    have hEq : (2 : ℝ) ^ (d - 1) * (subcubeSum g T S / (2 : ℝ) ^ T.card) =
        (2 : ℝ) ^ (d - 1) * fourierHat g S +
          (2 : ℝ) ^ (d - 1) * (∑ U ∈ F.erase S, fourierHat g U) := by
      rw [hres, hsplit, mul_add]
    push_cast
    linarith

/-- **END-TO-END BOOLEAN FUNCTION THEOREM**:
For EVERY `±1`-valued Boolean function `g : (Fin n → Bool) → ℝ` of degree `≤ d` (`1 ≤ d`),
its Fourier L1 norm is bounded by `2^(d - 1)`:
  `∑ S : Finset (Fin n), |fourierHat g S| ≤ 2^(d - 1)`. -/
theorem boolean_fourier_l1_bound {n : ℕ} (d : ℕ) (hd : 1 ≤ d)
    (g : (Fin n → Bool) → ℝ)
    (hbool : ∀ x, g x = 1 ∨ g x = -1)
    (hdeg : ∀ S : Finset (Fin n), d < S.card → fourierHat g S = 0) :
    ∑ S : Finset (Fin n), |fourierHat g S| ≤ (2 : ℝ) ^ (d - 1) :=
  BlockSensitivityDeg.fourier_l1_granularity d (fourierHat g)
    (boolean_parseval g hbool)
    (boolean_fourier_granularity d hd g hbool hdeg)

/-- Level-`j` Fourier sum `c_j = ∑_{|S| = j} g_hat(S)`. -/
noncomputable def levelSum {b : ℕ} (g : (Fin b → Bool) → ℝ) (j : ℕ) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin b) => S.card = j), fourierHat g S

/-- **END-TO-END BRIDGE TO KRAWTCHOUK UNIT-DISK BOUND**:
For EVERY `±1`-valued Boolean function `g : (Fin b → Bool) → ℝ` of degree `≤ d` (`1 ≤ d ≤ b`),
grouping its Fourier coefficients by level `c_j = ∑_{|S|=j} g_hat(S)` satisfies
`∑_{j=0}^d |c_j| ≤ 2^(d - 1)`, and therefore its symmetrized Krawtchouk polynomial satisfies
`‖∑_{j=0}^d c_j M_j(z)‖ ≤ krawtchoukCap b d * 2^(d - 1)` for EVERY `z ∈ ℂ` with `‖z‖ ≤ 1`! -/
theorem boolean_symmetrized_poly_disk_bound (b d : ℕ) (hd1 : 1 ≤ d) (hdb : d ≤ b)
    (g : (Fin b → Bool) → ℝ)
    (hbool : ∀ x, g x = 1 ∨ g x = -1)
    (hdeg : ∀ S : Finset (Fin b), d < S.card → fourierHat g S = 0)
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖∑ j : Fin (d + 1), (levelSum g j.val : ℂ) * BlockSensitivityDeg.krawtchoukC b z j.val‖ ≤
      BlockSensitivityDeg.krawtchoukCap b d * (2 : ℝ) ^ (d - 1) := by
  have hl1 : ∑ j : Fin (d + 1), |levelSum g j.val| ≤ (2 : ℝ) ^ (d - 1) := by
    have hstep1 : ∑ j : Fin (d + 1), |levelSum g j.val| ≤
        ∑ j : Fin (d + 1), ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin b) => S.card = j.val),
          |fourierHat g S| :=
      Finset.sum_le_sum (fun j _ => Finset.abs_sum_le_sum_abs _ _)
    have hstep2 : (∑ j : Fin (d + 1),
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin b) => S.card = j.val), |fourierHat g S|) ≤
        ∑ S : Finset (Fin b), |fourierHat g S| := by
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (d + 1)))
          (fun j : Fin (d + 1) => Finset.univ.filter (fun S : Finset (Fin b) => S.card = j.val)) := by
        intro i _ j _ hij
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro S hSi hSj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hSi hSj
        exact hij (Fin.ext (by omega))
      rw [← Finset.sum_biUnion hdisj]
      exact Finset.sum_le_univ_sum_of_nonneg (fun S => abs_nonneg _)
    exact le_trans hstep1 (le_trans hstep2 (boolean_fourier_l1_bound d hd1 g hbool hdeg))
  exact BlockSensitivityDeg.poly_disk_bound b d hdb (fun j => levelSum g j.val) hl1 z hz

end BooleanFourierL1

#print axioms BooleanFourierL1.chi_orthog
#print axioms BooleanFourierL1.fourier_inversion
#print axioms BooleanFourierL1.boolean_parseval
#print axioms BooleanFourierL1.subcube_fourier_sum
#print axioms BooleanFourierL1.boolean_fourier_granularity
#print axioms BooleanFourierL1.boolean_fourier_l1_bound
#print axioms BooleanFourierL1.boolean_symmetrized_poly_disk_bound
