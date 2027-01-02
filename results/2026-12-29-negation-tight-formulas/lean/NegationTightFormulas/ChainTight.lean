module

public import NegationTightFormulas.DoubleShadow
public import NegationTightFormulas.Formulas

@[expose] public section

/-!
# Theorem 2: Canonical Monotone Chain & Exact Negation-Optimal Formula Size

Proves:
1. Every chain-tight Boolean function `f : Q_n → Bool` with decrease count `k` admits a
   unique drop-potential `φ_f : Q_n → {0, ..., k}` and canonical strict-shadow-separated
   monotone chain `1 ≥ ρ_0 ≥ δ_1 ≥ ρ_1 ≥ ... ≥ δ_k ≥ ρ_k ≥ 0` representing `f`
   (and conversely, every such chain defines a chain-tight function with `d = k`).
2. **Exact Negation-Optimal Formula Size Identity (`chainTight_negBudget_formulaSize_eq`)**:
     `L^(k)(f) = ∑_{j=0}^k L_m*(ρ_j(f)) + ∑_{i=1}^k L_m*(δ_i(f))`,
   attained with depth-1 (parallel) negations.
-/

namespace NegationTightFormulas

/-- Finite sum `∑_{r=0}^{m-1} g r`. -/
def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | m + 1, g => sumRange m g + g m

theorem dropStep_le_one (a b : Bool) : dropStep a b ≤ 1 := by
  cases a <;> cases b <;> decide

theorem sumRange_succ_zero (m : Nat) (g : Nat → Nat) :
    sumRange (m + 1) g = g 0 + sumRange m (fun r => g (r + 1)) := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih =>
    have h1 : sumRange (m + 2) g = sumRange (m + 1) g + g (m + 1) := rfl
    have h2 : sumRange (m + 1) (fun r => g (r + 1)) = sumRange m (fun r => g (r + 1)) + g (m + 1) := rfl
    rw [h1, h2, ih]
    omega

theorem sumRange_congr {m : Nat} {g1 g2 : Nat → Nat} (h : ∀ r < m, g1 r = g2 r) :
    sumRange m g1 = sumRange m g2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    rw [ih (fun r hr => h r (by omega)), h m (Nat.lt_succ_self m)]

theorem sumRange_le {m : Nat} {g1 g2 : Nat → Nat} (h : ∀ r < m, g1 r ≤ g2 r) :
    sumRange m g1 ≤ sumRange m g2 := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [sumRange]
    exact Nat.add_le_add (ih (fun r hr => h r (by omega))) (h m (Nat.lt_succ_self m))

theorem sumRange_eq_list_sum (m : Nat) (g : Nat → Nat) :
    sumRange m g = ((List.range m).map g).sum := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp [sumRange, ih]

/-! ### Part 1: Drop-Potential & Canonical Monotone Chain -/

/-- Unique path-independent drop potential `φ_f(v) = drops_P(f)` for any chain-tight `f`. -/
noncomputable def potential {n : Nat} (f : Vert n → Bool) {k : Nat}
    (_hf : ChainTight f k) (v : Vert n) : Nat :=
  (Classical.choice (exists_mpath_from_zero v)).drops f

theorem potential_eq_drops {n : Nat} {f : Vert n → Bool} {k : Nat}
    (hf : ChainTight f k) {v : Vert n} (p : MPath (zeroVert n) v) :
    p.drops f = potential f hf v := by
  unfold potential
  rcases exists_mpath_to_one v with ⟨q⟩
  have h1 := hf (p.append q)
  have h2 := hf ((Classical.choice (exists_mpath_from_zero v)).append q)
  rw [MPath.drops_append] at h1 h2
  omega

theorem potential_zero {n : Nat} {f : Vert n → Bool} {k : Nat} (hf : ChainTight f k) :
    potential f hf (zeroVert n) = 0 := by
  rw [← potential_eq_drops hf (MPath.nil (zeroVert n))]
  rfl

theorem potential_one {n : Nat} {f : Vert n → Bool} {k : Nat} (hf : ChainTight f k) :
    potential f hf (oneVert n) = k := by
  rcases exists_maxChain n with ⟨C⟩
  rw [← potential_eq_drops hf C]
  exact hf C

theorem potential_path_add {n : Nat} {f : Vert n → Bool} {k : Nat}
    (hf : ChainTight f k) {u v : Vert n} (p : MPath u v) :
    potential f hf v = potential f hf u + p.drops f := by
  rcases exists_mpath_from_zero u with ⟨p0⟩
  rw [← potential_eq_drops hf p0, ← potential_eq_drops hf (p0.append p), MPath.drops_append]

theorem potential_cover {n : Nat} {f : Vert n → Bool} {k : Nat}
    (hf : ChainTight f k) {u v : Vert n} (hcov : Cover u v) :
    potential f hf v = potential f hf u + dropStep (f u) (f v) := by
  have h := potential_path_add hf (MPath.cons hcov (MPath.nil v))
  simpa [MPath.drops] using h

theorem potential_mono {n : Nat} {f : Vert n → Bool} {k : Nat}
    (hf : ChainTight f k) {u v : Vert n} (hble : Ble u v) :
    potential f hf u ≤ potential f hf v := by
  rcases exists_mpath_of_ble hble with ⟨p⟩
  have h := potential_path_add hf p
  omega

theorem potential_le_k {n : Nat} {f : Vert n → Bool} {k : Nat}
    (hf : ChainTight f k) (v : Vert n) :
    potential f hf v ≤ k := by
  have h1 := potential_mono hf (ble_one v)
  have h2 := potential_one hf
  omega

theorem potential_eq_imp_mono {n : Nat} {f : Vert n → Bool} {k : Nat}
    (hf : ChainTight f k) {u v : Vert n} (hble : Ble u v)
    (heq : potential f hf u = potential f hf v) (hfu : f u = true) :
    f v = true := by
  rcases exists_mpath_of_ble hble with ⟨p⟩
  have h := potential_path_add hf p
  have h0 : p.drops f = 0 := by omega
  exact p.drops_eq_zero_imp_le f h0 hfu

theorem potential_diff_le_one_of_dist_le_two {n : Nat} {f : Vert n → Bool} {k : Nat}
    (hf : ChainTight f k) {x b : Vert n} (hble : Ble x b) (hd : weight b - weight x ≤ 2) :
    potential f hf b ≤ potential f hf x + 1 := by
  have hwle := weight_mono hble
  have hcases : weight b = weight x ∨ weight b = weight x + 1 ∨ weight b = weight x + 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have heq := ble_eq_of_weight_eq hble h0.symm
    subst heq; omega
  · have hcov : Cover x b := (cover_iff_ble_weight x b).mpr ⟨hble, h1⟩
    have hp := potential_cover hf hcov
    have hds := dropStep_le_one (f x) (f b)
    omega
  · have hne : x ≠ b := by intro heq; subst heq; omega
    rcases exists_diff_of_ble_ne hble hne with ⟨i, hxi, hbi⟩
    let w := setBit x i true
    have hcov1 : Cover x w := ⟨i, hxi, rfl⟩
    have hble2 : Ble w b := by
      intro j hj
      by_cases hji : j = i
      · subst hji; exact hbi
      · simp [w, hji] at hj; exact hble j hj
    have hw2 : weight b = weight w + 1 := by
      have := cover_weight hcov1; omega
    have hcov2 : Cover w b := (cover_iff_ble_weight w b).mpr ⟨hble2, hw2⟩
    have hp := potential_path_add hf (MPath.cons hcov1 (MPath.cons hcov2 (MPath.nil b)))
    have hle := MPath.drops_le_one_of_two_steps f hcov1 hcov2
    omega

/-- Canonical `i`-th drop-threshold monotone function `δ_i(f)(x) = [φ_f(x) ≥ i]` (`1 ≤ i ≤ k`). -/
noncomputable def deltaFn {n : Nat} (f : Vert n → Bool) {k : Nat}
    (hf : ChainTight f k) (i : Nat) (x : Vert n) : Bool :=
  decide (i ≤ potential f hf x)

/-- Canonical `j`-th rise-threshold monotone function `ρ_j(f)(x) = [φ_f(x) > j ∨ (φ_f(x) = j ∧ f(x) = 1)]`. -/
noncomputable def rhoFn {n : Nat} (f : Vert n → Bool) {k : Nat}
    (hf : ChainTight f k) (j : Nat) (x : Vert n) : Bool :=
  decide (j < potential f hf x ∨ (potential f hf x = j ∧ f x = true))

theorem isMonotone_deltaFn {n : Nat} {f : Vert n → Bool} {k : Nat}
    (hf : ChainTight f k) (i : Nat) : IsMonotone (deltaFn f hf i) := by
  intro u v hble hu
  simp only [deltaFn, decide_eq_true_eq] at hu ⊢
  exact Nat.le_trans hu (potential_mono hf hble)

theorem isMonotone_rhoFn {n : Nat} {f : Vert n → Bool} {k : Nat}
    (hf : ChainTight f k) (j : Nat) : IsMonotone (rhoFn f hf j) := by
  intro u v hble hu
  simp only [rhoFn, decide_eq_true_eq] at hu ⊢
  have hpm := potential_mono hf hble
  rcases hu with hgt | ⟨heq, hfu⟩
  · left; omega
  · by_cases hlt : j < potential f hf v
    · left; exact hlt
    · right
      have hpeq : potential f hf u = potential f hf v := by omega
      exact ⟨by omega, potential_eq_imp_mono hf hble hpeq hfu⟩

/-- Strict-shadow conditions satisfied by the canonical monotone chain of any chain-tight `f`. -/
theorem strict_shadow_delta_rho {n : Nat} {f : Vert n → Bool} {k : Nat}
    (hf : ChainTight f k) (i : Nat) (hi : 1 ≤ i) {x b : Vert n} (hcov : Cover x b)
    (hb : deltaFn f hf i b = true) : rhoFn f hf (i - 1) x = true := by
  simp only [deltaFn, rhoFn, decide_eq_true_eq] at hb ⊢
  have hpc := potential_cover hf hcov
  by_cases hgt : i - 1 < potential f hf x
  · left; exact hgt
  · right
    cases hfx : f x <;> cases hfb : f b
    · simp [hfx, hfb, dropStep] at hpc; omega
    · simp [hfx, hfb, dropStep] at hpc; omega
    · simp [hfx, hfb, dropStep] at hpc; exact ⟨by omega, rfl⟩
    · simp [hfx, hfb, dropStep] at hpc; omega

theorem strict_shadow_rho_delta {n : Nat} {f : Vert n → Bool} {k : Nat}
    (hf : ChainTight f k) (i : Nat) {x b : Vert n} (hcov : Cover x b)
    (hb : rhoFn f hf i b = true) : deltaFn f hf i x = true := by
  simp only [deltaFn, rhoFn, decide_eq_true_eq] at hb ⊢
  have hpc := potential_cover hf hcov
  rcases hb with hgt | ⟨heq, hfb⟩
  · have hds := dropStep_le_one (f x) (f b)
    omega
  · cases hfx : f x
    · simp [hfx, hfb, dropStep] at hpc; omega
    · simp [hfx, hfb, dropStep] at hpc; omega

/-- Alternating representation of a chain-tight function from its canonical monotone chain. -/
def evalAltChain {n : Nat} (rho delta : Nat → Vert n → Bool) : Nat → Vert n → Bool
  | 0, x => rho 0 x
  | k + 1, x => evalAltChain rho delta k x || (rho (k + 1) x && !(delta (k + 1) x))

/-- Better indexed alternating formula: `⋁_{j=0}^{m-1} (ρ_j ∧ ¬δ_{j+1}) ∨ ρ_m`. -/
def evalCanonAlt {n : Nat} (rho delta : Nat → Vert n → Bool) (k : Nat) (x : Vert n) : Bool :=
  let rec loop : Nat → Bool
    | 0 => false
    | m + 1 => loop m || (rho m x && !(delta (m + 1) x))
  loop k || rho k x

theorem evalCanonAlt_loop_spec {n : Nat} (rho delta : Nat → Vert n → Bool) (x : Vert n) :
    ∀ m : Nat, evalCanonAlt.loop rho delta x m = true ↔
      ∃ j < m, rho j x = true ∧ delta (j + 1) x = false := by
  intro m
  induction m with
  | zero => simp [evalCanonAlt.loop]
  | succ m ih =>
    simp only [evalCanonAlt.loop, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', ih]
    constructor
    · rintro (⟨j, hj, hr, hd⟩ | ⟨hr, hd⟩)
      · exact ⟨j, by omega, hr, hd⟩
      · exact ⟨m, Nat.lt_succ_self m, hr, hd⟩
    · rintro ⟨j, hj, hr, hd⟩
      by_cases hjm : j < m
      · left; exact ⟨j, hjm, hr, hd⟩
      · right
        have heq : j = m := by omega
        rw [← heq]
        exact ⟨hr, hd⟩

/-- **Theorem 2 Part I (Forward)**: Every chain-tight `f` equals the alternating combination of its
    canonical monotone chain `(ρ_0, δ_1, ..., δ_k, ρ_k)`. -/
theorem chainTight_eval_eq_canonAlt {n : Nat} {f : Vert n → Bool} {k : Nat}
    (hf : ChainTight f k) (x : Vert n) :
    evalCanonAlt (rhoFn f hf) (deltaFn f hf) k x = f x := by
  unfold evalCanonAlt
  have hpk := potential_le_k hf x
  cases hfx : f x
  · apply Bool.eq_false_iff.mpr
    intro ht
    simp only [Bool.or_eq_true, evalCanonAlt_loop_spec, rhoFn, deltaFn,
               decide_eq_true_eq, decide_eq_false_iff_not] at ht
    rcases ht with ⟨j, _, hr, hd⟩ | hr
    · rcases hr with hgt | ⟨heq, hfx'⟩
      · exact hd (by omega)
      · rw [hfx] at hfx'; contradiction
    · rcases hr with hgt | ⟨heq, hfx'⟩
      · omega
      · rw [hfx] at hfx'; contradiction
  · simp only [Bool.or_eq_true, evalCanonAlt_loop_spec, rhoFn, deltaFn,
               decide_eq_true_eq, decide_eq_false_iff_not]
    by_cases hlt : potential f hf x < k
    · left
      exact ⟨potential f hf x, hlt, Or.inr ⟨rfl, hfx⟩, by omega⟩
    · right
      exact Or.inr ⟨by omega, hfx⟩

/-- Structure packaging a strict-shadow-separated monotone chain of order `k`. -/
structure StrictShadowChain (n k : Nat) where
  rho : Nat → Vert n → Bool
  delta : Nat → Vert n → Bool
  rho_mono : ∀ j ≤ k, IsMonotone (rho j)
  delta_mono : ∀ i, 1 ≤ i → i ≤ k → IsMonotone (delta i)
  delta_zero : ∀ i, 1 ≤ i → i ≤ k → delta i (zeroVert n) = false
  delta_one : ∀ i, 1 ≤ i → i ≤ k → delta i (oneVert n) = true
  rho_ge_delta : ∀ i, 1 ≤ i → i ≤ k → ∀ x, delta i x = true → rho (i - 1) x = true
  delta_ge_rho : ∀ i, 1 ≤ i → i ≤ k → ∀ x, rho i x = true → delta i x = true
  shadow_delta_rho : ∀ i, 1 ≤ i → i ≤ k → ∀ {x b}, Cover x b → delta i b = true → rho (i - 1) x = true
  shadow_rho_delta : ∀ i, 1 ≤ i → i ≤ k → ∀ {x b}, Cover x b → rho i b = true → delta i x = true

/-- Count of active `δ_i` (`1 ≤ i ≤ k`) at vertex `x` for a `StrictShadowChain`. -/
def StrictShadowChain.activeCount {n k : Nat} (C : StrictShadowChain n k) (x : Vert n) : Nat :=
  ((List.range k).filter (fun i => C.delta (i + 1) x)).length

theorem StrictShadowChain.delta_antitone {n k : Nat} (C : StrictShadowChain n k)
    {i j : Nat} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ k) (x : Vert n)
    (h : C.delta j x = true) : C.delta i x = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases heq : i = j + 1
    · subst heq; exact h
    · have hr : C.rho j x = true := C.rho_ge_delta (j + 1) (by omega) hj x h
      have hd : C.delta j x = true := C.delta_ge_rho j (by omega) (by omega) x hr
      exact ih (by omega) (by omega) hd

theorem StrictShadowChain.activeCount_spec {n k : Nat} (C : StrictShadowChain n k) (x : Vert n) :
    C.activeCount x ≤ k ∧
    (∀ i, 1 ≤ i → i ≤ k → (C.delta i x = true ↔ i ≤ C.activeCount x)) := by
  unfold StrictShadowChain.activeCount
  have hgen : ∀ m ≤ k,
      ((List.range m).filter (fun i => C.delta (i + 1) x)).length ≤ m ∧
      (∀ i, 1 ≤ i → i ≤ m →
        (C.delta i x = true ↔ i ≤ ((List.range m).filter (fun r => C.delta (r + 1) x)).length)) := by
    intro m hm
    induction m with
    | zero => exact ⟨Nat.le_refl 0, fun _ h1 h2 => by omega⟩
    | succ m ih =>
      rcases ih (by omega) with ⟨hlen, hiff⟩
      rw [List.range_succ, List.filter_append]
      simp only [List.length_append]
      cases hdm : C.delta (m + 1) x
      · simp only [List.filter, hdm, List.length_nil, Nat.add_zero]
        refine ⟨by omega, fun i hi1 him => ?_⟩
        by_cases him' : i ≤ m
        · exact hiff i hi1 him'
        · have heq : i = m + 1 := by omega
          subst heq
          constructor
          · intro ht; rw [hdm] at ht; contradiction
          · intro hle; omega
      · -- Since delta (m+1) x = true, all delta j x = true for 1 ≤ j ≤ m!
        have hall : ((List.range m).filter (fun r => C.delta (r + 1) x)).length = m := by
          have h1 := filter_length_eq_length_iff (fun r => C.delta (r + 1) x) (List.range m)
          rw [List.length_range] at h1
          rw [h1]
          intro r hr
          rw [List.mem_range] at hr
          exact C.delta_antitone (by omega) (by omega) hm x hdm
        simp only [List.filter, hdm, List.length_singleton, hall]
        refine ⟨by omega, fun i hi1 him => ?_⟩
        constructor
        · intro _; omega
        · intro _; exact C.delta_antitone hi1 him hm x hdm
  exact hgen k (Nat.le_refl k)

/-- **Theorem 2 Part I (Converse & Uniqueness)**:
    Every `StrictShadowChain n k` evaluates to a chain-tight function with decrease count `k`
    whose canonical chain recovers `(ρ, δ)` identically! -/
theorem strictShadowChain_chainTight {n k : Nat} (C : StrictShadowChain n k) :
    let f := evalCanonAlt C.rho C.delta k
    ∃ hf : ChainTight f k,
      (∀ i, 1 ≤ i → i ≤ k → deltaFn f hf i = C.delta i) ∧
      (∀ j ≤ k, rhoFn f hf j = C.rho j) := by
  intro f
  -- First show f x = C.rho (C.activeCount x) x!
  have hf_eq : ∀ x : Vert n, f x = C.rho (C.activeCount x) x := by
    intro x
    rcases C.activeCount_spec x with ⟨hac_le, hac_iff⟩
    cases hrx : C.rho (C.activeCount x) x
    · apply Bool.eq_false_iff.mpr
      intro ht
      simp only [f, evalCanonAlt, Bool.or_eq_true, evalCanonAlt_loop_spec] at ht
      rcases ht with ⟨j, hjk, hrj, hdj1⟩ | hrk
      · have hjge : C.activeCount x ≤ j := by
          apply Classical.byContradiction
          intro hlt
          have ht' := (hac_iff (j + 1) (by omega) (by omega)).mpr (by omega)
          rw [hdj1] at ht'; contradiction
        by_cases heq : j = C.activeCount x
        · subst heq; rw [hrx] at hrj; contradiction
        · have hd' : C.delta j x = true := C.delta_ge_rho j (by omega) (by omega) x hrj
          have hle := (hac_iff j (by omega) (by omega)).mp hd'
          omega
      · by_cases heq : C.activeCount x = k
        · rw [heq] at hrx; rw [hrx] at hrk; contradiction
        · have hd' : C.delta k x = true := C.delta_ge_rho k (by omega) (Nat.le_refl k) x hrk
          have hle := (hac_iff k (by omega) (Nat.le_refl k)).mp hd'
          omega
    · simp only [f, evalCanonAlt, Bool.or_eq_true, evalCanonAlt_loop_spec]
      by_cases hlt : C.activeCount x < k
      · left
        refine ⟨C.activeCount x, hlt, hrx, ?_⟩
        apply Bool.eq_false_iff.mpr
        intro ht
        have := (hac_iff (C.activeCount x + 1) (by omega) (by omega)).mp ht
        omega
      · right
        have heq : C.activeCount x = k := by omega
        rw [heq] at hrx
        exact hrx
  -- Next show along every Cover edge u ⋖ v, activeCount v = activeCount u + dropStep (f u) (f v)!
  have hstep : ∀ {u v : Vert n}, Cover u v →
      C.activeCount v = C.activeCount u + dropStep (f u) (f v) := by
    intro u v hcov
    rcases C.activeCount_spec u with ⟨hu_le, hu_iff⟩
    rcases C.activeCount_spec v with ⟨hv_le, hv_iff⟩
    have hble := cover_ble hcov
    have hmono : C.activeCount u ≤ C.activeCount v := by
      by_cases h0 : C.activeCount u = 0
      · omega
      · have hd := (hu_iff (C.activeCount u) (by omega) hu_le).mpr (Nat.le_refl _)
        have hdv := C.delta_mono (C.activeCount u) (by omega) hu_le u v hble hd
        exact (hv_iff (C.activeCount u) (by omega) hu_le).mp hdv
    have hle1 : C.activeCount v ≤ C.activeCount u + 1 := by
      by_cases hle : C.activeCount v ≤ 1
      · omega
      · have hd := (hv_iff (C.activeCount v) (by omega) hv_le).mpr (Nat.le_refl _)
        have hr := C.shadow_delta_rho (C.activeCount v) (by omega) hv_le hcov hd
        have hd_u := C.delta_ge_rho (C.activeCount v - 1) (by omega) (by omega) u hr
        have hle' := (hu_iff (C.activeCount v - 1) (by omega) (by omega)).mp hd_u
        omega
    by_cases heq : C.activeCount v = C.activeCount u
    · -- No drop possible since rho (activeCount u) is monotone!
      have hfu := hf_eq u
      have hfv := hf_eq v
      rw [heq] at hfv
      cases hru : C.rho (C.activeCount u) u
      · rw [hfu, hfv, hru]; simp [dropStep]; omega
      · have hrv := C.rho_mono (C.activeCount u) hu_le u v hble hru
        rw [hfu, hfv, hru, hrv]; simp [dropStep]; omega
    · -- activeCount v = activeCount u + 1: MUST drop 1 -> 0!
      have hinc : C.activeCount v = C.activeCount u + 1 := by omega
      have hdv : C.delta (C.activeCount u + 1) v = true :=
        (hv_iff (C.activeCount u + 1) (by omega) (by omega)).mpr (by omega)
      have hru : C.rho (C.activeCount u) u = true := by
        have := C.shadow_delta_rho (C.activeCount u + 1) (by omega) (by omega) hcov hdv
        simpa using this
      have hrv : C.rho (C.activeCount v) v = false := by
        apply Bool.eq_false_iff.mpr
        intro ht
        have hdu := C.shadow_rho_delta (C.activeCount v) (by omega) hv_le hcov ht
        have hle' := (hu_iff (C.activeCount v) (by omega) hv_le).mp hdu
        omega
      rw [hf_eq u, hf_eq v, hru, hrv]
      simp [dropStep]
      exact hinc
  -- Induction along any MPath gives drops(p) + activeCount u = activeCount v!
  have hpath : ∀ {u v : Vert n} (p : MPath u v),
      C.activeCount v = C.activeCount u + p.drops f := by
    intro u v p
    induction p with
    | nil _ => simp [MPath.drops]
    | @cons a b c hcov p ih =>
      simp only [MPath.drops]
      have hs := hstep hcov
      omega
  have h0 : C.activeCount (zeroVert n) = 0 := by
    rcases C.activeCount_spec (zeroVert n) with ⟨hle, hiff⟩
    by_cases hz : C.activeCount (zeroVert n) = 0
    · exact hz
    · have ht := (hiff 1 (by omega) (by omega)).mpr (by omega)
      have hf0 := C.delta_zero 1 (by omega) (by omega)
      rw [hf0] at ht; contradiction
  have h1 : C.activeCount (oneVert n) = k := by
    rcases C.activeCount_spec (oneVert n) with ⟨hle, hiff⟩
    by_cases hk0 : k = 0
    · omega
    · have ht := C.delta_one k (by omega) (Nat.le_refl k)
      have hge := (hiff k (by omega) (Nat.le_refl k)).mp ht
      omega
  have hf : ChainTight f k := by
    intro P
    have hp := hpath P
    rw [h0, h1] at hp
    omega
  have hphi : ∀ x : Vert n, potential f hf x = C.activeCount x := by
    intro x
    rcases exists_mpath_from_zero x with ⟨p⟩
    rw [← potential_eq_drops hf p]
    have hp := hpath p
    rw [h0] at hp
    omega
  refine ⟨hf, ?_, ?_⟩
  · intro i hi1 hik
    funext x
    simp only [deltaFn, hphi x]
    rcases C.activeCount_spec x with ⟨_, hiff⟩
    cases hdx : C.delta i x
    · simp only [decide_eq_false_iff_not]
      intro hle
      have := (hiff i hi1 hik).mpr hle
      rw [hdx] at this; contradiction
    · simp only [decide_eq_true_eq]
      exact (hiff i hi1 hik).mp hdx
  · intro j hjk
    funext x
    simp only [rhoFn, hphi x, hf_eq x]
    rcases C.activeCount_spec x with ⟨hle, hiff⟩
    by_cases hlt : j < C.activeCount x
    · have h1' : (decide (j < C.activeCount x ∨ C.activeCount x = j ∧ C.rho (C.activeCount x) x = true)) = true :=
        decide_eq_true (Or.inl hlt)
      rw [h1']
      have hd : C.delta (j + 1) x = true := (hiff (j + 1) (by omega) (by omega)).mpr (by omega)
      have hr : C.rho j x = true := by
        have := C.rho_ge_delta (j + 1) (by omega) (by omega) x hd
        simpa using this
      exact hr.symm
    · by_cases heq : C.activeCount x = j
      · subst heq
        cases C.rho (C.activeCount x) x <;> simp
      · have hgt : C.activeCount x < j := by omega
        have h0' : (decide (j < C.activeCount x ∨ C.activeCount x = j ∧ C.rho (C.activeCount x) x = true)) = false := by
          simp [hlt, heq]
        rw [h0']
        symm
        apply Bool.eq_false_iff.mpr
        intro hrj
        have hdj := C.delta_ge_rho j (by omega) hjk x hrj
        have hle' := (hiff j (by omega) hjk).mp hdj
        omega

/-! ### Part 2: Canonical Monotone Cost & Structural Induction -/

/-- Canonical monotone formula cost `Φ(f) = ∑_{j=0}^k L_m*(ρ_j(f)) + ∑_{i=1}^k L_m*(δ_i(f))`. -/
noncomputable def canonCost {n : Nat} (f : Vert n → Bool) {k : Nat}
    (hf : ChainTight f k) : Nat :=
  sumRange (k + 1) (fun j => monoFormulaSize (rhoFn f hf j)) +
  sumRange k (fun i => monoFormulaSize (deltaFn f hf (i + 1)))

/-- **Upper Bound (Depth-1 Parallel Negations)**:
    Every chain-tight `f` with `d(f) = k` has a formula of `negCount ≤ k` and `leafSize = canonCost f hf`. -/
theorem chainTight_upper_bound {n : Nat} {f : Vert n → Bool} {k : Nat} (hf : ChainTight f k) :
    ∃ F : Formula n, F.eval = f ∧ F.negCount ≤ k ∧ F.leafSize = canonCost f hf := by
  -- Build loop part `⋁_{j=0}^{m-1} (F_rho_j ∧ ¬F_delta_{j+1})` for m ≤ k
  have hloop : ∀ m : Nat,
      ∃ G : Formula n,
        (∀ x, G.eval x = evalCanonAlt.loop (rhoFn f hf) (deltaFn f hf) x m) ∧
        G.negCount ≤ m ∧
        G.leafSize = sumRange m (fun j => monoFormulaSize (rhoFn f hf j)) +
                     sumRange m (fun i => monoFormulaSize (deltaFn f hf (i + 1))) := by
    intro m
    induction m with
    | zero =>
      exact ⟨Formula.const false, fun _ => rfl, Nat.le_refl 0, rfl⟩
    | succ m ih =>
      rcases ih with ⟨Gm, hevG, hnG, hsG⟩
      rcases exists_opt_mono_formula (isMonotone_rhoFn hf m) with ⟨Fr, hevr, hnr, hsr⟩
      rcases exists_opt_mono_formula (isMonotone_deltaFn hf (m + 1)) with ⟨Fd, hevd, hnd, hsd⟩
      let G' := Formula.or Gm (Formula.and Fr (Formula.not Fd))
      refine ⟨G', ?_, ?_, ?_⟩
      · intro x
        simp only [G', Formula.eval, evalCanonAlt.loop, hevG x, hevr, hevd]
      · simp only [G', Formula.negCount, hnr, hnd]; omega
      · simp only [G', Formula.leafSize, hsG, hsr, hsd, sumRange]; omega
  rcases hloop k with ⟨Gk, hevGk, hnGk, hsGk⟩
  rcases exists_opt_mono_formula (isMonotone_rhoFn hf k) with ⟨Frk, hevrk, hnrk, hsrk⟩
  refine ⟨Formula.or Gk Frk, ?_, ?_, ?_⟩
  · funext x
    simp only [Formula.eval, hevGk x, hevrk]
    exact chainTight_eval_eq_canonAlt hf x
  · simp only [Formula.negCount, hnrk]; omega
  · unfold canonCost
    simp only [Formula.leafSize, hsGk, hsrk, sumRange]
    omega

/-- **Negation Shift Lemma (`H = ¬G`)**: `canonCost (¬G) = canonCost G`. -/
theorem canonCost_not {n : Nat} {g : Vert n → Bool} {k : Nat}
    (hg : ChainTight g k) (h0 : g (zeroVert n) = false)
    (hnot : ChainTight (fun x => !g x) (k + 1)) :
    canonCost (fun x => !g x) hnot = canonCost g hg := by
  have hphi : ∀ x : Vert n, potential (fun y => !g y) hnot x = potential g hg x + (if g x then 1 else 0) := by
    intro x
    rcases exists_mpath_from_zero x with ⟨p⟩
    rw [← potential_eq_drops hnot p, ← potential_eq_drops hg p, p.drops_not g]
    have htel := p.rises_add_start g
    rw [h0] at htel
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at htel
    exact htel
  have hdelta : ∀ i, 1 ≤ i → deltaFn (fun y => !g y) hnot i = rhoFn g hg (i - 1) := by
    intro i hi
    funext x
    simp only [deltaFn, rhoFn, hphi x]
    cases hgx : g x <;> simp only [↓reduceIte, Bool.false_eq_true, and_false, and_true, or_false, Nat.add_zero]
    · by_cases h : i ≤ potential g hg x
      · rw [decide_eq_true h, decide_eq_true (by omega)]
      · rw [decide_eq_false h, decide_eq_false (by omega)]
    · by_cases h : i ≤ potential g hg x + 1
      · rw [decide_eq_true h, decide_eq_true (by omega)]
      · rw [decide_eq_false h, decide_eq_false (by omega)]
  have hrho0 : rhoFn (fun y => !g y) hnot 0 = fun _ => true := by
    funext x
    simp only [rhoFn, hphi x]
    cases hgx : g x <;> simp <;> omega
  have hrhok1 : rhoFn (fun y => !g y) hnot (k + 1) = fun _ => false := by
    funext x
    simp only [rhoFn, hphi x]
    have hle := potential_le_k hg x
    cases hgx : g x <;> simp <;> omega
  have hrho_mid : ∀ j, 1 ≤ j → j ≤ k → rhoFn (fun y => !g y) hnot j = deltaFn g hg j := by
    intro j hj1 hjk
    funext x
    simp only [rhoFn, deltaFn, hphi x]
    cases hgx : g x <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.not_false, Bool.not_true,
                                   and_false, and_true, or_false, Nat.add_zero]
    · by_cases h : j ≤ potential g hg x
      · rw [decide_eq_true (by omega), decide_eq_true h]
      · rw [decide_eq_false (by omega), decide_eq_false h]
    · by_cases h : j ≤ potential g hg x
      · rw [decide_eq_true (by omega), decide_eq_true h]
      · rw [decide_eq_false (by omega), decide_eq_false h]
  unfold canonCost
  have hs1 : sumRange k (fun r => monoFormulaSize (rhoFn (fun y => !g y) hnot (r + 1))) =
             sumRange k (fun r => monoFormulaSize (deltaFn g hg (r + 1))) :=
    sumRange_congr (fun r hr => by rw [hrho_mid (r + 1) (by omega) (by omega)])
  have hs2 : sumRange (k + 1) (fun i => monoFormulaSize (deltaFn (fun y => !g y) hnot (i + 1))) =
             sumRange (k + 1) (fun i => monoFormulaSize (rhoFn g hg i)) :=
    sumRange_congr (fun i _ => by rw [hdelta (i + 1) (by omega)]; rfl)
  rw [sumRange_succ_zero (k + 1), hrho0, monoFormulaSize_const, Nat.zero_add, hs2]
  have hrk : sumRange (k + 1) (fun r => monoFormulaSize (rhoFn (fun y => !g y) hnot (r + 1))) =
             sumRange k (fun r => monoFormulaSize (rhoFn (fun y => !g y) hnot (r + 1))) +
             monoFormulaSize (rhoFn (fun y => !g y) hnot (k + 1)) := rfl
  rw [hrk, hrhok1, monoFormulaSize_const, Nat.add_zero, hs1]
  omega

/-- Key Level-Set Connectivity Lemma (using Theorem 1!):
    If `φ_H = φ_{H1} + φ_{H2}` for chain-tight `H, H1, H2`, then `φ_{H1}` and `φ_{H2}` are
    **constant** on every level set `S_r = {v : φ_H(v) = r}` (`0 ≤ r ≤ k`). -/
theorem level_const_of_potential_add {n k k1 k2 : Nat}
    {f f1 f2 : Vert n → Bool}
    (hf : ChainTight f k) (hf1 : ChainTight f1 k1) (hf2 : ChainTight f2 k2)
    (hadd : ∀ v : Vert n, potential f hf v = potential f1 hf1 v + potential f2 hf2 v) :
    ∃ a b : Nat → Nat,
      a 0 = 0 ∧ b 0 = 0 ∧ a k = k1 ∧ b k = k2 ∧
      (∀ r ≤ k, a r + b r = r) ∧
      (∀ v : Vert n, potential f1 hf1 v = a (potential f hf v) ∧
                     potential f2 hf2 v = b (potential f hf v)) ∧
      (∀ r < k, (a (r + 1) = a r + 1 ∧ b (r + 1) = b r) ∨
                (a (r + 1) = a r ∧ b (r + 1) = b r + 1)) := by
  -- First prove: along any ReachIn S_r u v, potential f1 u = potential f1 v!
  have hconst_reach : ∀ r : Nat, ∀ {u v : Vert n},
      ReachIn (fun w => potential f hf w = r) u v →
      potential f1 hf1 u = potential f1 hf1 v := by
    intro r u v hreach
    rcases hreach with ⟨d, hd⟩
    induction hd with
    | refl _ => rfl
    | @step x y z _ hx hadj hr ih =>
      have hy : potential f hf y = r := by
        cases hr with
        | refl hy' => exact hy'
        | step hy' _ _ => exact hy'
      have hxy : potential f1 hf1 x = potential f1 hf1 y := by
        rcases hadj with hcov | hcov
        · have h1 := potential_mono hf1 (cover_ble hcov)
          have h2 := potential_mono hf2 (cover_ble hcov)
          have hax := hadd x; have hay := hadd y
          omega
        · have h1 := potential_mono hf1 (cover_ble hcov)
          have h2 := potential_mono hf2 (cover_ble hcov)
          have hax := hadd x; have hay := hadd y
          omega
      rw [hxy, ih]
  -- Second: every level set S_r (r ≤ k) is connected in Q_n!
  have hconn : ∀ r ≤ k, ∀ {u v : Vert n},
      potential f hf u = r → potential f hf v = r →
      ReachIn (fun w => potential f hf w = r) u v := by
    intro r hrk u v hu hv
    by_cases hr0 : r = 0
    · -- S_0 is a downset containing 0^n: connect u -> 0^n <- v
      subst hr0
      have hto0 : ∀ w : Vert n, potential f hf w = 0 →
          ReachIn (fun z => potential f hf z = 0) (zeroVert n) w := by
        intro w hw
        rcases exists_mpath_from_zero w with ⟨p⟩
        suffices ∀ {x y : Vert n} (q : MPath x y), potential f hf y = 0 →
            ReachIn (fun z => potential f hf z = 0) x y from this p hw
        intro x y q
        induction q with
        | nil x => intro hx; exact ReachIn.refl hx
        | @cons x1 x2 x3 hcov q ih =>
          intro hx3
          have hx2 : potential f hf x2 = 0 := by
            have := potential_mono hf (ble_zero x2)
            have hle := potential_path_add hf q
            omega
          have hx1 : potential f hf x1 = 0 := by
            have hle := potential_mono hf (cover_ble hcov)
            omega
          rcases ih hx3 with ⟨d, hd⟩
          exact ⟨d + 1, ReachLen.step hx1 (Or.inl hcov) hd⟩
      exact (hto0 u hu).symm.trans (hto0 v hv)
    · by_cases hrtop : r = k
      · -- S_k is an upset containing 1^n: connect u -> 1^n <- v
        rw [hrtop] at hu hv ⊢
        have hto1 : ∀ w : Vert n, potential f hf w = k →
            ReachIn (fun z => potential f hf z = k) w (oneVert n) := by
          intro w hw
          rcases exists_mpath_to_one w with ⟨p⟩
          suffices ∀ {x y : Vert n} (q : MPath x y), potential f hf x = k →
              ReachIn (fun z => potential f hf z = k) x y from this p hw
          intro x y q
          induction q with
          | nil x => intro hx; exact ReachIn.refl hx
          | @cons x1 x2 x3 hcov q ih =>
            intro hx1
            have hx2 : potential f hf x2 = k := by
              have hle1 := potential_mono hf (cover_ble hcov)
              have hle2 := potential_le_k hf x2
              omega
            rcases ih hx2 with ⟨d, hd⟩
            exact ⟨d + 1, ReachLen.step hx1 (Or.inl hcov) hd⟩
        exact (hto1 u hu).trans (hto1 v hv).symm
      · -- Interior level 1 ≤ r ≤ k - 1: apply Theorem 1 (Double-Shadow Connectivity)!
        let A : Vert n → Prop := fun w => r ≤ potential f hf w
        let B : Vert n → Prop := fun w => r + 1 ≤ potential f hf w
        have hA : IsUpset A := fun x y hx hble => Nat.le_trans hx (potential_mono hf hble)
        have hB : IsUpset B := fun x y hx hble => Nat.le_trans hx (potential_mono hf hble)
        have hBne : ∃ b : Vert n, B b := ⟨oneVert n, by simp only [B, potential_one hf]; omega⟩
        have hDS : DoubleShadow A B := by
          intro b hb x hble hdist
          have h1 := potential_diff_le_one_of_dist_le_two hf hble hdist
          simp only [A, B] at hb ⊢
          omega
        have hreach := double_shadow_connected hA hB hBne hDS
          (u := u) (v := v) (by simp only [A, B]; omega) (by simp only [A, B]; omega)
        -- Notice A w ∧ ¬ B w ↔ potential f hf w = r!
        have heqS : (fun w => A w ∧ ¬ B w) = (fun w => potential f hf w = r) := by
          funext w; exact propext (by simp only [A, B]; omega)
        rwa [heqS] at hreach
  -- Third: every r ≤ k is attained by some vertex along any maximal chain!
  have hex_level : ∀ r ≤ k, ∃ v : Vert n, potential f hf v = r := by
    intro r hrk
    rcases exists_maxChain n with ⟨C⟩
    have hgen : ∀ {u v : Vert n} (p : MPath u v),
        ∀ r, potential f hf u ≤ r → r ≤ potential f hf v → ∃ w : Vert n, potential f hf w = r := by
      intro u v p
      induction p with
      | nil u => intro r h1 h2; exact ⟨u, by omega⟩
      | @cons a b c hcov p ih =>
        intro r h1 h2
        have hpc := potential_cover hf hcov
        by_cases ha : r = potential f hf a
        · exact ⟨a, ha.symm⟩
        · have hb : potential f hf b ≤ r := by
            have := dropStep_le_one (f a) (f b); omega
          exact ih r hb h2
    exact hgen C r (by rw [potential_zero hf]; exact Nat.zero_le r) (by rw [potential_one hf]; exact hrk)
  -- Define a r and b r via Classical.choose on hex_level!
  let a : Nat → Nat := fun r =>
    if h : r ≤ k then potential f1 hf1 (Classical.choose (hex_level r h)) else 0
  let b : Nat → Nat := fun r =>
    if h : r ≤ k then potential f2 hf2 (Classical.choose (hex_level r h)) else 0
  have hval : ∀ v : Vert n, potential f1 hf1 v = a (potential f hf v) ∧
                            potential f2 hf2 v = b (potential f hf v) := by
    intro v
    have hvle := potential_le_k hf v
    let r := potential f hf v
    have hspec : potential f hf (Classical.choose (hex_level r hvle)) = r :=
      Classical.choose_spec (hex_level r hvle)
    have h1 : potential f1 hf1 v = potential f1 hf1 (Classical.choose (hex_level r hvle)) :=
      hconst_reach r (hconn r hvle rfl hspec)
    have h2 : potential f2 hf2 v = potential f2 hf2 (Classical.choose (hex_level r hvle)) := by
      have ha1 := hadd v
      have ha2 := hadd (Classical.choose (hex_level r hvle))
      omega
    exact ⟨by simp only [a, dite_eq_left hvle]; exact h1,
           by simp only [b, dite_eq_left hvle]; exact h2⟩
  have hsum : ∀ r ≤ k, a r + b r = r := by
    intro r hrk
    rcases hex_level r hrk with ⟨v, hv⟩
    have hv' := hval v
    have ha := hadd v
    rw [hv] at hv' ha
    omega
  have ha0 : a 0 = 0 := by
    have := (hval (zeroVert n)).1
    rw [potential_zero hf, potential_zero hf1] at this
    exact this.symm
  have hb0 : b 0 = 0 := by
    have := (hval (zeroVert n)).2
    rw [potential_zero hf, potential_zero hf2] at this
    exact this.symm
  have hak : a k = k1 := by
    have := (hval (oneVert n)).1
    rw [potential_one hf, potential_one hf1] at this
    exact this.symm
  have hbk : b k = k2 := by
    have := (hval (oneVert n)).2
    rw [potential_one hf, potential_one hf2] at this
    exact this.symm
  -- Step increments: for r < k, find an edge from S_r to S_{r+1} along any maximal chain!
  have hinc : ∀ r < k, (a (r + 1) = a r + 1 ∧ b (r + 1) = b r) ∨
                       (a (r + 1) = a r ∧ b (r + 1) = b r + 1) := by
    intro r hrk
    rcases exists_maxChain n with ⟨C⟩
    have hex_edge : ∀ {u v : Vert n} (p : MPath u v),
        potential f hf u ≤ r → r + 1 ≤ potential f hf v →
        ∃ x y : Vert n, Cover x y ∧ potential f hf x = r ∧ potential f hf y = r + 1 := by
      intro u v p
      induction p with
      | nil _ => intro h1 h2; omega
      | @cons x y z hcov p ih =>
        intro h1 h2
        have hpc := potential_cover hf hcov
        by_cases hxr : potential f hf x = r
        · by_cases hyr : potential f hf y = r + 1
          · exact ⟨x, y, hcov, hxr, hyr⟩
          · have hyeq : potential f hf y = r := by
              have := dropStep_le_one (f x) (f y); omega
            exact ih (by omega) h2
        · have hyr : potential f hf y ≤ r := by
            have := dropStep_le_one (f x) (f y); omega
          exact ih hyr h2
    rcases hex_edge C (by rw [potential_zero hf]; exact Nat.zero_le r) (by rw [potential_one hf]; omega) with
      ⟨x, y, hcov, hx, hy⟩
    have h1 := potential_mono hf1 (cover_ble hcov)
    have h2 := potential_mono hf2 (cover_ble hcov)
    have hvx := hval x; rw [hx] at hvx
    have hvy := hval y; rw [hy] at hvy
    have hs1 := hsum r (by omega)
    have hs2 := hsum (r + 1) (by omega)
    omega
  exact ⟨a, b, ha0, hb0, hak, hbk, hsum, hval, hinc⟩

/-- Helper: walking upward from `x ∈ S_t` (`t < k`) hits a first exit edge `u' ⋖ v` into `S_{t+1}`
    on which `f` drops (`f v = false`). -/
theorem exists_upward_exit {n k : Nat} {f : Vert n → Bool} (hf : ChainTight f k)
    {x : Vert n} {t : Nat} (hx : potential f hf x = t) (htk : t < k) :
    ∃ v : Vert n, Ble x v ∧ potential f hf v = t + 1 ∧ f v = false := by
  rcases exists_mpath_to_one x with ⟨p⟩
  suffices ∀ {u w : Vert n} (q : MPath u w),
      potential f hf u = t → t + 1 ≤ potential f hf w →
      ∃ v : Vert n, Ble u v ∧ potential f hf v = t + 1 ∧ f v = false from
    this p hx (by rw [potential_one hf]; omega)
  intro u w q
  induction q with
  | nil _ => intro h1 h2; omega
  | @cons a b c hcov q ih =>
    intro ha hc
    have hpc := potential_cover hf hcov
    by_cases hbt : potential f hf b = t
    · rcases ih hbt hc with ⟨v, hble, hpv, hfv⟩
      exact ⟨v, ble_trans (cover_ble hcov) hble, hpv, hfv⟩
    · cases hfa : f a <;> cases hfb : f b
      · simp [hfa, hfb, dropStep] at hpc; omega
      · simp [hfa, hfb, dropStep] at hpc; omega
      · simp [hfa, hfb, dropStep] at hpc
        exact ⟨b, cover_ble hcov, by omega, hfb⟩
      · simp [hfa, hfb, dropStep] at hpc; omega

/-- Dual helper: walking downward from `x ∈ S_t` (`t ≥ 1`) hits a first entry edge `w ⋖ u'` from `S_{t-1}`
    on which `f` drops (`f w = true`). -/
theorem exists_downward_entry {n k : Nat} {f : Vert n → Bool} (hf : ChainTight f k)
    {x : Vert n} {t : Nat} (hx : potential f hf x = t) (ht1 : 1 ≤ t) :
    ∃ w : Vert n, Ble w x ∧ potential f hf w = t - 1 ∧ f w = true := by
  rcases exists_mpath_from_zero x with ⟨p⟩
  suffices ∀ {u v : Vert n} (q : MPath u v),
      potential f hf u ≤ t - 1 → potential f hf v = t →
      ∃ w : Vert n, Ble w v ∧ potential f hf w = t - 1 ∧ f w = true from
    this p (by rw [potential_zero hf]; exact Nat.zero_le _) hx
  intro u v q
  induction q with
  | nil _ => intro h1 h2; omega
  | @cons a b c hcov q ih =>
    intro ha hc
    have hpc := potential_cover hf hcov
    by_cases hbt : potential f hf b ≤ t - 1
    · exact ih hbt hc
    · have hble_bc : Ble b c := by
        clear hcov ih ha hc hpc hbt
        induction q with
        | nil _ => exact ble_refl _
        | cons h _ ihq => exact ble_trans (cover_ble h) ihq
      cases hfa : f a <;> cases hfb : f b
      · simp [hfa, hfb, dropStep] at hpc; omega
      · simp [hfa, hfb, dropStep] at hpc; omega
      · simp [hfa, hfb, dropStep] at hpc
        exact ⟨a, ble_trans (cover_ble hcov) hble_bc, by omega, hfa⟩
      · simp [hfa, hfb, dropStep] at hpc; omega

/-- Monotonicity of a step-sequence `a : Nat → Nat` satisfying `a (r + 1) ∈ {a r, a r + 1}`. -/
theorem step_seq_mono {k : Nat} {a : Nat → Nat}
    (hstep : ∀ r < k, a (r + 1) = a r ∨ a (r + 1) = a r + 1) :
    ∀ {r s : Nat}, r ≤ s → s ≤ k → a r ≤ a s := by
  intro r s hrs hsk
  induction s with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0; exact Nat.le_refl _
  | succ s ih =>
    by_cases hre : r = s + 1
    · subst hre; exact Nat.le_refl _
    · have h1 := ih (by omega) (by omega)
      have h2 := hstep s (by omega)
      omega

/-- **Disjunction Subadditivity (`H = H_1 ∨ H_2`)** (generalized over `f, k` so `omega` sees uniform atoms). -/
theorem canonCost_or_le_aux {n k k1 k2 : Nat} {f f1 f2 : Vert n → Bool}
    (hfeq : ∀ x, f x = (f1 x || f2 x)) (hkeq : k = k1 + k2)
    (hf1 : ChainTight f1 k1) (hf2 : ChainTight f2 k2) (hf : ChainTight f k) :
    canonCost f hf ≤ canonCost f1 hf1 + canonCost f2 hf2 := by
  have hf_fun : f = fun x => f1 x || f2 x := funext hfeq
  -- First prove φ_f = φ_{f1} + φ_{f2}
  have hadd : ∀ v : Vert n, potential f hf v = potential f1 hf1 v + potential f2 hf2 v := by
    intro v
    rcases exists_mpath_from_zero v with ⟨p⟩
    rcases exists_mpath_to_one v with ⟨q⟩
    have hp1 : p.drops f ≤ p.drops f1 + p.drops f2 := by rw [hf_fun]; exact p.drops_or_le f1 f2
    have hq1 : q.drops f ≤ q.drops f1 + q.drops f2 := by rw [hf_fun]; exact q.drops_or_le f1 f2
    have hC := hf (p.append q)
    have hC1 := hf1 (p.append q)
    have hC2 := hf2 (p.append q)
    rw [MPath.drops_append] at hC hC1 hC2
    rw [← potential_eq_drops hf p, ← potential_eq_drops hf1 p, ← potential_eq_drops hf2 p]
    omega
  rcases level_const_of_potential_add hf hf1 hf2 hadd with
    ⟨a, b, ha0, hb0, hak, hbk, hsum, hval, hinc⟩
  have ha_mono : ∀ {r s}, r ≤ s → s ≤ k → a r ≤ a s :=
    step_seq_mono (fun r hr => by rcases hinc r hr with h | h; exact Or.inr h.1; exact Or.inl h.1)
  have hb_mono : ∀ {r s}, r ≤ s → s ≤ k → b r ≤ b s :=
    step_seq_mono (fun r hr => by rcases hinc r hr with h | h; exact Or.inl h.2; exact Or.inr h.2)
  -- Zero-forcing lemma for disjunction:
  have hzf2 : ∀ {x : Vert n} {t : Nat}, potential f hf x = t → t < k → b (t + 1) = b t → f2 x = false := by
    intro x t hx htk hbt
    rcases exists_upward_exit hf hx htk with ⟨v, hble, hpv, hfv⟩
    have hf2v : f2 v = false := by
      rw [hfeq v] at hfv; simp only [Bool.or_eq_false_iff] at hfv; exact hfv.2
    have hpeq : potential f2 hf2 x = potential f2 hf2 v := by
      rw [(hval x).2, (hval v).2, hx, hpv, hbt]
    cases hfx2 : f2 x
    · rfl
    · have := potential_eq_imp_mono hf2 hble hpeq hfx2
      rw [hf2v] at this; contradiction
  have hzf1 : ∀ {x : Vert n} {t : Nat}, potential f hf x = t → t < k → a (t + 1) = a t → f1 x = false := by
    intro x t hx htk hat
    rcases exists_upward_exit hf hx htk with ⟨v, hble, hpv, hfv⟩
    have hf1v : f1 v = false := by
      rw [hfeq v] at hfv; simp only [Bool.or_eq_false_iff] at hfv; exact hfv.1
    have hpeq : potential f1 hf1 x = potential f1 hf1 v := by
      rw [(hval x).1, (hval v).1, hx, hpv, hat]
    cases hfx1 : f1 x
    · rfl
    · have := potential_eq_imp_mono hf1 hble hpeq hfx1
      rw [hf1v] at this; contradiction
  -- Inductive matching of delta sums and rho sums up to m ≤ k!
  have hdelta_sum : ∀ m ≤ k,
      sumRange m (fun r => monoFormulaSize (deltaFn f hf (r + 1))) =
      sumRange (a m) (fun i => monoFormulaSize (deltaFn f1 hf1 (i + 1))) +
      sumRange (b m) (fun j => monoFormulaSize (deltaFn f2 hf2 (j + 1))) := by
    intro m hm
    induction m with
    | zero => simp [sumRange, ha0, hb0]
    | succ m ih =>
      have ihm := ih (by omega)
      rcases hinc m (by omega) with ⟨ha_step, hb_step⟩ | ⟨ha_step, hb_step⟩
      · have hdeq : deltaFn f hf (m + 1) = deltaFn f1 hf1 (a m + 1) := by
          funext x
          simp only [deltaFn, (hval x).1]
          have hle := potential_le_k hf x
          by_cases hxm : m + 1 ≤ potential f hf x
          · have h1 := ha_mono hxm hle
            rw [decide_eq_true hxm, decide_eq_true (by omega)]
          · have h1 := ha_mono (r := potential f hf x) (s := m) (by omega) (by omega)
            rw [decide_eq_false hxm, decide_eq_false (by omega)]
        rw [ha_step, hb_step]
        simp only [sumRange, hdeq]
        omega
      · have hdeq : deltaFn f hf (m + 1) = deltaFn f2 hf2 (b m + 1) := by
          funext x
          simp only [deltaFn, (hval x).2]
          have hle := potential_le_k hf x
          by_cases hxm : m + 1 ≤ potential f hf x
          · have h1 := hb_mono hxm hle
            rw [decide_eq_true hxm, decide_eq_true (by omega)]
          · have h1 := hb_mono (r := potential f hf x) (s := m) (by omega) (by omega)
            rw [decide_eq_false hxm, decide_eq_false (by omega)]
        rw [ha_step, hb_step]
        simp only [sumRange, hdeq]
        omega
  have hrho_sum : ∀ m ≤ k,
      sumRange m (fun r => monoFormulaSize (rhoFn f hf r)) =
      sumRange (a m) (fun i => monoFormulaSize (rhoFn f1 hf1 i)) +
      sumRange (b m) (fun j => monoFormulaSize (rhoFn f2 hf2 j)) := by
    intro m hm
    induction m with
    | zero => simp [sumRange, ha0, hb0]
    | succ m ih =>
      have ihm := ih (by omega)
      rcases hinc m (by omega) with ⟨ha_step, hb_step⟩ | ⟨ha_step, hb_step⟩
      · have hreq : rhoFn f hf m = rhoFn f1 hf1 (a m) := by
          funext x
          simp only [rhoFn, (hval x).1]
          have hle := potential_le_k hf x
          by_cases hgt : m < potential f hf x
          · have h1 := ha_mono (r := m + 1) (s := potential f hf x) (by omega) hle
            rw [decide_eq_true (Or.inl hgt), decide_eq_true (Or.inl (by omega))]
          · by_cases heq : potential f hf x = m
            · have hf2x := hzf2 heq (by omega) hb_step
              have hfx : f x = f1 x := by rw [hfeq x, hf2x]; simp
              rw [heq, hfx]
              cases f1 x <;> simp
            · have hlt : potential f hf x < m := by omega
              have h1 := ha_mono (r := potential f hf x) (s := m) (by omega) (by omega)
              rw [decide_eq_false (by omega)]
              by_cases haeq : a (potential f hf x) = a m
              · have h1' := ha_mono (r := potential f hf x + 1) (s := m) (by omega) (by omega)
                have h2' := ha_mono (r := potential f hf x) (s := potential f hf x + 1) (by omega) (by omega)
                have hat : a (potential f hf x + 1) = a (potential f hf x) := by omega
                have hf1x := hzf1 rfl (by omega) hat
                rw [decide_eq_false (by simp [hf1x]; omega)]
              · rw [decide_eq_false (by omega)]
        rw [ha_step, hb_step]
        simp only [sumRange, hreq]
        omega
      · have hreq : rhoFn f hf m = rhoFn f2 hf2 (b m) := by
          funext x
          simp only [rhoFn, (hval x).2]
          have hle := potential_le_k hf x
          by_cases hgt : m < potential f hf x
          · have h1 := hb_mono (r := m + 1) (s := potential f hf x) (by omega) hle
            rw [decide_eq_true (Or.inl hgt), decide_eq_true (Or.inl (by omega))]
          · by_cases heq : potential f hf x = m
            · have hf1x := hzf1 heq (by omega) ha_step
              have hfx : f x = f2 x := by rw [hfeq x, hf1x]; simp
              rw [heq, hfx]
              cases f2 x <;> simp
            · have hlt : potential f hf x < m := by omega
              have h1 := hb_mono (r := potential f hf x) (s := m) (by omega) (by omega)
              rw [decide_eq_false (by omega)]
              by_cases hbeq : b (potential f hf x) = b m
              · have h1' := hb_mono (r := potential f hf x + 1) (s := m) (by omega) (by omega)
                have h2' := hb_mono (r := potential f hf x) (s := potential f hf x + 1) (by omega) (by omega)
                have hbt : b (potential f hf x + 1) = b (potential f hf x) := by omega
                have hf2x := hzf2 rfl (by omega) hbt
                rw [decide_eq_false (by simp [hf2x]; omega)]
              · rw [decide_eq_false (by omega)]
        rw [ha_step, hb_step]
        simp only [sumRange, hreq]
        omega
  -- Top interval: rhoFn f hf k = rhoFn f1 hf1 k1 || rhoFn f2 hf2 k2!
  have hrho_top : rhoFn f hf k = fun x => rhoFn f1 hf1 k1 x || rhoFn f2 hf2 k2 x := by
    funext x
    simp only [rhoFn, (hval x).1, (hval x).2]
    have hle := potential_le_k hf x
    have hle1 := potential_le_k hf1 x; rw [(hval x).1] at hle1
    have hle2 := potential_le_k hf2 x; rw [(hval x).2] at hle2
    by_cases htk : potential f hf x = k
    · rw [htk, hak, hbk, hfeq x]
      cases f1 x <;> cases f2 x <;> simp
    · have hlt : potential f hf x < k := by omega
      rw [decide_eq_false (by omega)]
      have h1 : decide (k1 < a (potential f hf x) ∨ a (potential f hf x) = k1 ∧ f1 x = true) = false := by
        by_cases haeq : a (potential f hf x) = k1
        · have h1' := ha_mono (r := potential f hf x + 1) (s := k) (by omega) (Nat.le_refl k)
          have h2' := ha_mono (r := potential f hf x) (s := potential f hf x + 1) (by omega) (by omega)
          have hat : a (potential f hf x + 1) = a (potential f hf x) := by omega
          have hf1x := hzf1 rfl hlt hat
          rw [decide_eq_false (by simp [hf1x]; omega)]
        · rw [decide_eq_false (by omega)]
      have h2 : decide (k2 < b (potential f hf x) ∨ b (potential f hf x) = k2 ∧ f2 x = true) = false := by
        by_cases hbeq : b (potential f hf x) = k2
        · have h1' := hb_mono (r := potential f hf x + 1) (s := k) (by omega) (Nat.le_refl k)
          have h2' := hb_mono (r := potential f hf x) (s := potential f hf x + 1) (by omega) (by omega)
          have hbt : b (potential f hf x + 1) = b (potential f hf x) := by omega
          have hf2x := hzf2 rfl hlt hbt
          rw [decide_eq_false (by simp [hf2x]; omega)]
        · rw [decide_eq_false (by omega)]
      rw [h1, h2]; rfl
  have htop_le := monoFormulaSize_or_le (isMonotone_rhoFn hf1 k1) (isMonotone_rhoFn hf2 k2)
  rw [← hrho_top] at htop_le
  have hd := hdelta_sum k (Nat.le_refl k); rw [hak, hbk] at hd
  have hr := hrho_sum k (Nat.le_refl k); rw [hak, hbk] at hr
  unfold canonCost
  simp only [sumRange]
  omega

theorem canonCost_or_le {n k1 k2 : Nat} {f1 f2 : Vert n → Bool}
    (hf1 : ChainTight f1 k1) (hf2 : ChainTight f2 k2)
    (hf : ChainTight (fun x => f1 x || f2 x) (k1 + k2)) :
    canonCost (fun x => f1 x || f2 x) hf ≤ canonCost f1 hf1 + canonCost f2 hf2 :=
  canonCost_or_le_aux (fun _ => rfl) rfl hf1 hf2 hf

/-- **Conjunction Subadditivity (`H = H_1 ∧ H_2`)** (generalized over `f, k`). -/
theorem canonCost_and_le_aux {n k k1 k2 : Nat} {f f1 f2 : Vert n → Bool}
    (hfeq : ∀ x, f x = (f1 x && f2 x)) (hkeq : k = k1 + k2)
    (hf1 : ChainTight f1 k1) (hf2 : ChainTight f2 k2) (hf : ChainTight f k) :
    canonCost f hf ≤ canonCost f1 hf1 + canonCost f2 hf2 := by
  have hf_fun : f = fun x => f1 x && f2 x := funext hfeq
  have hadd : ∀ v : Vert n, potential f hf v = potential f1 hf1 v + potential f2 hf2 v := by
    intro v
    rcases exists_mpath_from_zero v with ⟨p⟩
    rcases exists_mpath_to_one v with ⟨q⟩
    have hp1 : p.drops f ≤ p.drops f1 + p.drops f2 := by rw [hf_fun]; exact p.drops_and_le f1 f2
    have hq1 : q.drops f ≤ q.drops f1 + q.drops f2 := by rw [hf_fun]; exact q.drops_and_le f1 f2
    have hC := hf (p.append q)
    have hC1 := hf1 (p.append q)
    have hC2 := hf2 (p.append q)
    rw [MPath.drops_append] at hC hC1 hC2
    rw [← potential_eq_drops hf p, ← potential_eq_drops hf1 p, ← potential_eq_drops hf2 p]
    omega
  rcases level_const_of_potential_add hf hf1 hf2 hadd with
    ⟨a, b, ha0, hb0, hak, hbk, hsum, hval, hinc⟩
  have ha_mono : ∀ {r s}, r ≤ s → s ≤ k → a r ≤ a s :=
    step_seq_mono (fun r hr => by rcases hinc r hr with h | h; exact Or.inr h.1; exact Or.inl h.1)
  have hb_mono : ∀ {r s}, r ≤ s → s ≤ k → b r ≤ b s :=
    step_seq_mono (fun r hr => by rcases hinc r hr with h | h; exact Or.inl h.2; exact Or.inr h.2)
  -- Dual one-forcing lemma for conjunction:
  have hof2 : ∀ {x : Vert n} {t : Nat}, potential f hf x = t → 1 ≤ t → b t = b (t - 1) → f2 x = true := by
    intro x t hx ht1 hbt
    rcases exists_downward_entry hf hx ht1 with ⟨w, hble, hpw, hfw⟩
    have hf2w : f2 w = true := by
      rw [hfeq w] at hfw; simp only [Bool.and_eq_true] at hfw; exact hfw.2
    have hpeq : potential f2 hf2 w = potential f2 hf2 x := by
      rw [(hval w).2, (hval x).2, hpw, hx, hbt]
    exact potential_eq_imp_mono hf2 hble hpeq hf2w
  have hof1 : ∀ {x : Vert n} {t : Nat}, potential f hf x = t → 1 ≤ t → a t = a (t - 1) → f1 x = true := by
    intro x t hx ht1 hat
    rcases exists_downward_entry hf hx ht1 with ⟨w, hble, hpw, hfw⟩
    have hf1w : f1 w = true := by
      rw [hfeq w] at hfw; simp only [Bool.and_eq_true] at hfw; exact hfw.1
    have hpeq : potential f1 hf1 w = potential f1 hf1 x := by
      rw [(hval w).1, (hval x).1, hpw, hx, hat]
    exact potential_eq_imp_mono hf1 hble hpeq hf1w
  -- Delta sum identity
  have hdelta_sum : ∀ m ≤ k,
      sumRange m (fun r => monoFormulaSize (deltaFn f hf (r + 1))) =
      sumRange (a m) (fun i => monoFormulaSize (deltaFn f1 hf1 (i + 1))) +
      sumRange (b m) (fun j => monoFormulaSize (deltaFn f2 hf2 (j + 1))) := by
    intro m hm
    induction m with
    | zero => simp [sumRange, ha0, hb0]
    | succ m ih =>
      have ihm := ih (by omega)
      rcases hinc m (by omega) with ⟨ha_step, hb_step⟩ | ⟨ha_step, hb_step⟩
      · have hdeq : deltaFn f hf (m + 1) = deltaFn f1 hf1 (a m + 1) := by
          funext x
          simp only [deltaFn, (hval x).1]
          have hle := potential_le_k hf x
          by_cases hxm : m + 1 ≤ potential f hf x
          · have h1 := ha_mono hxm hle
            rw [decide_eq_true hxm, decide_eq_true (by omega)]
          · have h1 := ha_mono (r := potential f hf x) (s := m) (by omega) (by omega)
            rw [decide_eq_false hxm, decide_eq_false (by omega)]
        rw [ha_step, hb_step]; simp only [sumRange, hdeq]; omega
      · have hdeq : deltaFn f hf (m + 1) = deltaFn f2 hf2 (b m + 1) := by
          funext x
          simp only [deltaFn, (hval x).2]
          have hle := potential_le_k hf x
          by_cases hxm : m + 1 ≤ potential f hf x
          · have h1 := hb_mono hxm hle
            rw [decide_eq_true hxm, decide_eq_true (by omega)]
          · have h1 := hb_mono (r := potential f hf x) (s := m) (by omega) (by omega)
            rw [decide_eq_false hxm, decide_eq_false (by omega)]
        rw [ha_step, hb_step]; simp only [sumRange, hdeq]; omega
  -- Rho sum identity for indices 1..m:
  have hrho_sum : ∀ m ≤ k,
      sumRange m (fun r => monoFormulaSize (rhoFn f hf (r + 1))) =
      sumRange (a m) (fun i => monoFormulaSize (rhoFn f1 hf1 (i + 1))) +
      sumRange (b m) (fun j => monoFormulaSize (rhoFn f2 hf2 (j + 1))) := by
    intro m hm
    induction m with
    | zero => simp [sumRange, ha0, hb0]
    | succ m ih =>
      have ihm := ih (by omega)
      rcases hinc m (by omega) with ⟨ha_step, hb_step⟩ | ⟨ha_step, hb_step⟩
      · have hreq : rhoFn f hf (m + 1) = rhoFn f1 hf1 (a m + 1) := by
          funext x
          simp only [rhoFn, (hval x).1]
          have hle := potential_le_k hf x
          by_cases hlt : potential f hf x < m + 1
          · have h1 := ha_mono (r := potential f hf x) (s := m) (by omega) (by omega)
            rw [decide_eq_false (by omega), decide_eq_false (by omega)]
          · by_cases heq : potential f hf x = m + 1
            · have hf2x := hof2 heq (by omega) (by simpa using hb_step)
              have hfx : f x = f1 x := by rw [hfeq x, hf2x]; simp
              rw [heq, ha_step, hfx]
              cases f1 x <;> simp
            · have hgt : m + 1 < potential f hf x := by omega
              have h1 := ha_mono (r := m + 1) (s := potential f hf x) (by omega) hle
              rw [decide_eq_true (Or.inl hgt)]
              by_cases haeq : a (potential f hf x) = a m + 1
              · have h1' := ha_mono (r := m + 1) (s := potential f hf x - 1) (by omega) (by omega)
                have h2' := ha_mono (r := potential f hf x - 1) (s := potential f hf x) (by omega) hle
                have hat : a (potential f hf x) = a (potential f hf x - 1) := by omega
                have hf1x := hof1 rfl (by omega) hat
                rw [decide_eq_true (Or.inr ⟨haeq, hf1x⟩)]
              · rw [decide_eq_true (Or.inl (by omega))]
        rw [ha_step, hb_step]; simp only [sumRange, hreq]; omega
      · have hreq : rhoFn f hf (m + 1) = rhoFn f2 hf2 (b m + 1) := by
          funext x
          simp only [rhoFn, (hval x).2]
          have hle := potential_le_k hf x
          by_cases hlt : potential f hf x < m + 1
          · have h1 := hb_mono (r := potential f hf x) (s := m) (by omega) (by omega)
            rw [decide_eq_false (by omega), decide_eq_false (by omega)]
          · by_cases heq : potential f hf x = m + 1
            · have hf1x := hof1 heq (by omega) (by simpa using ha_step)
              have hfx : f x = f2 x := by rw [hfeq x, hf1x]; simp
              rw [heq, hb_step, hfx]
              cases f2 x <;> simp
            · have hgt : m + 1 < potential f hf x := by omega
              have h1 := hb_mono (r := m + 1) (s := potential f hf x) (by omega) hle
              rw [decide_eq_true (Or.inl hgt)]
              by_cases hbeq : b (potential f hf x) = b m + 1
              · have h1' := hb_mono (r := m + 1) (s := potential f hf x - 1) (by omega) (by omega)
                have h2' := hb_mono (r := potential f hf x - 1) (s := potential f hf x) (by omega) hle
                have hbt : b (potential f hf x) = b (potential f hf x - 1) := by omega
                have hf2x := hof2 rfl (by omega) hbt
                rw [decide_eq_true (Or.inr ⟨hbeq, hf2x⟩)]
              · rw [decide_eq_true (Or.inl (by omega))]
        rw [ha_step, hb_step]; simp only [sumRange, hreq]; omega
  -- Bottom interval: rhoFn f hf 0 = rhoFn f1 hf1 0 && rhoFn f2 hf2 0!
  have hrho_bot : rhoFn f hf 0 = fun x => rhoFn f1 hf1 0 x && rhoFn f2 hf2 0 x := by
    funext x
    simp only [rhoFn, (hval x).1, (hval x).2]
    have hle := potential_le_k hf x
    by_cases ht0 : potential f hf x = 0
    · rw [ht0, ha0, hb0, hfeq x]
      cases f1 x <;> cases f2 x <;> simp
    · have hpos : 0 < potential f hf x := by omega
      rw [decide_eq_true (Or.inl hpos)]
      have h1 : decide (0 < a (potential f hf x) ∨ a (potential f hf x) = 0 ∧ f1 x = true) = true := by
        by_cases ha0' : a (potential f hf x) = 0
        · have h2' := ha_mono (r := potential f hf x - 1) (s := potential f hf x) (by omega) hle
          have hat : a (potential f hf x) = a (potential f hf x - 1) := by omega
          have hf1x := hof1 rfl (by omega) hat
          rw [decide_eq_true (Or.inr ⟨ha0', hf1x⟩)]
        · rw [decide_eq_true (Or.inl (by omega))]
      have h2 : decide (0 < b (potential f hf x) ∨ b (potential f hf x) = 0 ∧ f2 x = true) = true := by
        by_cases hb0' : b (potential f hf x) = 0
        · have h2' := hb_mono (r := potential f hf x - 1) (s := potential f hf x) (by omega) hle
          have hbt : b (potential f hf x) = b (potential f hf x - 1) := by omega
          have hf2x := hof2 rfl (by omega) hbt
          rw [decide_eq_true (Or.inr ⟨hb0', hf2x⟩)]
        · rw [decide_eq_true (Or.inl (by omega))]
      rw [h1, h2]; rfl
  have hbot_le := monoFormulaSize_and_le (isMonotone_rhoFn hf1 0) (isMonotone_rhoFn hf2 0)
  rw [← hrho_bot] at hbot_le
  have hd := hdelta_sum k (Nat.le_refl k); rw [hak, hbk] at hd
  have hr := hrho_sum k (Nat.le_refl k); rw [hak, hbk] at hr
  unfold canonCost
  rw [sumRange_succ_zero k, sumRange_succ_zero k1, sumRange_succ_zero k2]
  omega

theorem canonCost_and_le {n k1 k2 : Nat} {f1 f2 : Vert n → Bool}
    (hf1 : ChainTight f1 k1) (hf2 : ChainTight f2 k2)
    (hf : ChainTight (fun x => f1 x && f2 x) (k1 + k2)) :
    canonCost (fun x => f1 x && f2 x) hf ≤ canonCost f1 hf1 + canonCost f2 hf2 :=
  canonCost_and_le_aux (fun _ => rfl) rfl hf1 hf2 hf

theorem canonCost_zero {n : Nat} {f : Vert n → Bool} (hf : ChainTight f 0) :
    canonCost f hf = monoFormulaSize f := by
  unfold canonCost
  simp only [sumRange, Nat.zero_add, Nat.add_zero]
  have hr : rhoFn f hf 0 = f := by
    funext x
    have h0 : potential f hf x = 0 := by
      have := potential_le_k hf x; omega
    simp only [rhoFn, h0]
    cases f x <;> decide
  rw [hr]

/-- **Main Lower Bound by Structural Induction**:
    Every formula `F` computing a chain-tight function with `neg(F) = d(F)` has `L(F) ≥ canonCost(F)`. -/
theorem chainTight_formula_leafSize_ge {n : Nat} (F : Formula n)
    (hF : ChainTight F.eval F.negCount) :
    canonCost F.eval hF ≤ F.leafSize := by
  induction F with
  | const b =>
    calc canonCost (Formula.const b).eval hF
        = monoFormulaSize (Formula.const b).eval := canonCost_zero hF
      _ = 0 := monoFormulaSize_const n b
      _ ≤ (Formula.const b).leafSize := Nat.zero_le _
  | var i =>
    calc canonCost (Formula.var i).eval hF
        = monoFormulaSize (Formula.var i).eval := canonCost_zero hF
      _ = 1 := monoFormulaSize_var i
      _ ≤ (Formula.var i).leafSize := Nat.le_refl 1
  | and l r ihl ihr =>
    rcases chainTight_and_children hF with ⟨hl, hr⟩
    have hsub := canonCost_and_le hl hr hF
    calc canonCost (Formula.and l r).eval hF
        ≤ canonCost l.eval hl + canonCost r.eval hr := hsub
      _ ≤ l.leafSize + r.leafSize := Nat.add_le_add (ihl hl) (ihr hr)
      _ = (Formula.and l r).leafSize := rfl
  | or l r ihl ihr =>
    rcases chainTight_or_children hF with ⟨hl, hr⟩
    have hsub := canonCost_or_le hl hr hF
    calc canonCost (Formula.or l r).eval hF
        ≤ canonCost l.eval hl + canonCost r.eval hr := hsub
      _ ≤ l.leafSize + r.leafSize := Nat.add_le_add (ihl hl) (ihr hr)
      _ = (Formula.or l r).leafSize := rfl
  | not g ih =>
    rcases chainTight_not_child hF with ⟨hg, hg0, _⟩
    have hshift := canonCost_not hg hg0 hF
    calc canonCost (Formula.not g).eval hF
        = canonCost g.eval hg := hshift
      _ ≤ g.leafSize := ih hg
      _ = (Formula.not g).leafSize := rfl

/-- **Theorem 2 Part II (Exact Negation-Optimal Formula Size Identity)**:
    For every chain-tight Boolean function `f : Q_n → Bool` with decrease count `k = d(f)`,
      `L^(k)(f) = ∑_{j=0}^k L_m*(ρ_j(f)) + ∑_{i=1}^k L_m*(δ_i(f))`. -/
theorem chainTight_negBudget_formulaSize_eq {n : Nat} {f : Vert n → Bool} {k : Nat}
    (hf : ChainTight f k) :
    formulaSizeNegBudget f k = canonCost f hf := by
  rcases chainTight_upper_bound hf with ⟨Fopt, hevOpt, hnegOpt, hszOpt⟩
  have hle : formulaSizeNegBudget f k ≤ canonCost f hf := by
    rw [← hszOpt]
    exact formulaSizeNegBudget_le Fopt hevOpt hnegOpt
  have hge : canonCost f hf ≤ formulaSizeNegBudget f k := by
    apply formulaSizeNegBudget_ge ⟨Fopt, hevOpt, hnegOpt⟩
    intro F hev hneg
    have hnk : k ≤ F.negCount := chainTight_negCount_ge hf hev
    have hneq : F.negCount = k := by omega
    have hF : ChainTight F.eval F.negCount := by rw [hev, hneq]; exact hf
    have hlb := chainTight_formula_leafSize_ge F hF
    -- canonCost only depends on the function and k, independent of the proof hf:
    have hcc : canonCost f hf = canonCost F.eval hF := by
      subst hev; subst hneq; rfl
    rw [hcc]
    exact hlb
  omega

end NegationTightFormulas
