module

public import RecMaj3Shrinkage.Sharpness

@[expose] public section

namespace RecMaj3Shrinkage

/-- Explicit 5-leaf monotone formula computing `MAJ_3`. -/
def maj3Formula : Formula (Fin 3) :=
  .node .or
    (.node .and (.lit ⟨0, by decide⟩ true) (.lit ⟨1, by decide⟩ true))
    (.node .and (.lit ⟨2, by decide⟩ true)
      (.node .or (.lit ⟨0, by decide⟩ true) (.lit ⟨1, by decide⟩ true)))

theorem maj3Formula_size : maj3Formula.size = 5 := rfl

theorem maj3Formula_isMonotone : maj3Formula.IsMonotone := ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

theorem maj3Formula_eval : maj3Formula.eval = maj3 := by
  funext env
  simp only [maj3Formula, maj3, maj3Val, Formula.eval, GateOp.eval, Formula.evalLit_true]
  rfl

/-! ## Properties of `brecMaj3 h` -/

theorem brecMaj3_not_const (h : Nat) : ¬ IsConstant (brecMaj3 h) := by
  induction h with
  | zero =>
    intro ⟨b, hb⟩
    have h0 := hb (fun _ => false)
    have h1 := hb (fun _ => true)
    simp only [brecMaj3] at h0 h1
    rw [← h0] at h1
    cases h1
  | succ h ih =>
    exact comp_maj3_not_const ih

theorem brecMaj3_isMonotone (h : Nat) : IsMonotoneFn (brecMaj3 h) := by
  induction h with
  | zero =>
    intro e₁ e₂ hle h0
    exact hle ⟨0, by decide⟩ h0
  | succ h ih =>
    exact comp_isMonotone ih maj3_isMonotone

theorem brecMaj3_hasFormula (h : Nat) : HasFormula (brecMaj3 h) :=
  hasFormula_fin (Nat.pow_pos (by decide)) (brecMaj3 h)

theorem brecMaj3_hasMonoFormula (h : Nat) : HasMonoFormula (brecMaj3 h) :=
  hasMonoFormula_fin (brecMaj3 h) (brecMaj3_isMonotone h) (brecMaj3_not_const h)

/-- `brecMaj3 1` equals `maj3`. -/
theorem brecMaj3_one_eq_maj3 : brecMaj3 1 = maj3 := by
  funext env
  simp only [brecMaj3, comp, maj3]
  congr 1

/-- Recursive `5^h`-leaf monotone formula for `brecMaj3 h`. -/
def brecMaj3Formula : (h : Nat) → Formula (Fin (3 ^ h))
  | 0 => .lit ⟨0, by decide⟩ true
  | h + 1 => (brecMaj3Formula h).subst (fun i => maj3Formula.mapVars (blockIdx i))

theorem brecMaj3Formula_eval (h : Nat) : (brecMaj3Formula h).eval = brecMaj3 h := by
  induction h with
  | zero =>
    funext env; rfl
  | succ h ih =>
    funext env
    simp only [brecMaj3Formula, brecMaj3, comp, Formula.eval_subst, ih]
    apply congrArg (brecMaj3 h)
    funext i
    exact (Formula.eval_mapVars (blockIdx i) maj3Formula env).trans (congrFun maj3Formula_eval _)

theorem brecMaj3Formula_isMonotone (h : Nat) : (brecMaj3Formula h).IsMonotone := by
  induction h with
  | zero => rfl
  | succ h ih =>
    exact Formula.isMonotone_subst _ (fun i => Formula.isMonotone_mapVars _ maj3Formula_isMonotone) ih

theorem brecMaj3Formula_size_le (h : Nat) : (brecMaj3Formula h).size ≤ 5 ^ h := by
  induction h with
  | zero => simp [brecMaj3Formula, Formula.size]
  | succ h ih =>
    have hsub := Formula.size_subst_le
      (fun i : Fin (3 ^ h) => maj3Formula.mapVars (blockIdx i)) 5
      (fun i => by simp [maj3Formula_size]) (brecMaj3Formula h)
    have hmul := Nat.mul_le_mul_right 5 ih
    show (Formula.subst (fun i => Formula.mapVars (blockIdx i) maj3Formula) (brecMaj3Formula h)).size ≤ 5 ^ (h + 1)
    rw [Nat.pow_succ 5 h]
    exact Nat.le_trans hsub hmul

theorem brecMaj3_formulaSize_le (h : Nat) : formulaSize (brecMaj3 h) ≤ 5 ^ h :=
  Nat.le_trans (formulaSize_le (brecMaj3Formula h) (brecMaj3Formula_eval h))
    (brecMaj3Formula_size_le h)

theorem brecMaj3_monoFormulaSize_le (h : Nat) : monoFormulaSize (brecMaj3 h) ≤ 5 ^ h :=
  Nat.le_trans
    (monoFormulaSize_le (brecMaj3Formula h) (brecMaj3Formula_isMonotone h) (brecMaj3Formula_eval h))
    (brecMaj3Formula_size_le h)

/-! ## Theorem 3a: Exact `L(MAJ_3) = L_m(MAJ_3) = 5` as an immediate corollary of Theorem 1 -/

theorem brecMaj3_zero_formulaSize : formulaSize (brecMaj3 0) = 1 := by
  have hle : formulaSize (brecMaj3 0) ≤ 1 := by simpa using brecMaj3_formulaSize_le 0
  rcases exists_min_formula (brecMaj3_hasFormula 0) with ⟨T, _, hsz⟩
  have hpos := T.size_pos
  omega

theorem brecMaj3_zero_monoFormulaSize : monoFormulaSize (brecMaj3 0) = 1 := by
  have hle : monoFormulaSize (brecMaj3 0) ≤ 1 := by simpa using brecMaj3_monoFormulaSize_le 0
  rcases exists_min_mono_formula (brecMaj3_hasMonoFormula 0) with ⟨T, _, _, hsz⟩
  have hpos := T.size_pos
  omega

theorem maj3_formulaSize : formulaSize maj3 = 5 := by
  have hle : formulaSize maj3 ≤ 5 := formulaSize_le maj3Formula maj3Formula_eval
  have hge : 9 * formulaSize (brecMaj3 0) ≤ 2 * formulaSize (brecMaj3 1) :=
    formulaSize_comp_maj3_ge (brecMaj3 0) (brecMaj3_not_const 0)
  rw [brecMaj3_zero_formulaSize, brecMaj3_one_eq_maj3] at hge
  omega

theorem maj3_monoFormulaSize : monoFormulaSize maj3 = 5 := by
  have hle : monoFormulaSize maj3 ≤ 5 :=
    monoFormulaSize_le maj3Formula maj3Formula_isMonotone maj3Formula_eval
  have hge : formulaSize maj3 ≤ monoFormulaSize maj3 :=
    formulaSize_le_monoFormulaSize ⟨maj3Formula, maj3Formula_isMonotone, maj3Formula_eval⟩
  rw [maj3_formulaSize] at hge
  omega

/-! ## Theorem 3b: Unconditional all-`h` Exponential Lower Bounds (`(9/2)^h`) and Super-Spectral Separation -/

theorem brecMaj3_step_ge (h : Nat) :
    9 * formulaSize (brecMaj3 h) ≤ 2 * formulaSize (brecMaj3 (h + 1)) :=
  formulaSize_comp_maj3_ge (brecMaj3 h) (brecMaj3_not_const h)

theorem brecMaj3_mono_step_ge (h : Nat) :
    9 * monoFormulaSize (brecMaj3 h) ≤ 2 * monoFormulaSize (brecMaj3 (h + 1)) :=
  monoFormulaSize_comp_maj3_ge (brecMaj3 h) (brecMaj3_isMonotone h) (brecMaj3_not_const h)

/-- Unconditional all-`h` non-monotone bound: `L(BRecMAJ_3^h) ≥ 5 * (9/2)^(h-1)` (`h ≥ 1`). -/
theorem brecMaj3_formulaSize_ge (h : Nat) (hh : 1 ≤ h) :
    5 * 9 ^ (h - 1) ≤ 2 ^ (h - 1) * formulaSize (brecMaj3 h) := by
  induction h with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      change 5 * 9 ^ 0 ≤ 2 ^ 0 * formulaSize (brecMaj3 1)
      rw [brecMaj3_one_eq_maj3, maj3_formulaSize]
      decide
    | succ m =>
      have ih' : 5 * 9 ^ m ≤ 2 ^ m * formulaSize (brecMaj3 (m + 1)) := ih (by omega)
      have hstep := brecMaj3_step_ge (m + 1)
      have h1 := Nat.mul_le_mul_left 9 ih'
      have h2 := Nat.mul_le_mul_left (2 ^ m) hstep
      have hsub : m + 1 + 1 - 1 = m + 1 := by omega
      rw [hsub, Nat.pow_succ 9 m, Nat.pow_succ 2 m]
      have eqL : 5 * (9 ^ m * 9) = 9 * (5 * 9 ^ m) := by ac_rfl
      have eqM : 9 * (2 ^ m * formulaSize (brecMaj3 (m + 1))) =
          2 ^ m * (9 * formulaSize (brecMaj3 (m + 1))) := by ac_rfl
      have eqR : 2 ^ m * (2 * formulaSize (brecMaj3 (m + 1 + 1))) =
          2 ^ m * 2 * formulaSize (brecMaj3 (m + 1 + 1)) := by ac_rfl
      omega

/-- Unconditional all-`h` monotone bound: `L_m(BRecMAJ_3^h) ≥ 5 * (9/2)^(h-1)` (`h ≥ 1`). -/
theorem brecMaj3_monoFormulaSize_ge (h : Nat) (hh : 1 ≤ h) :
    5 * 9 ^ (h - 1) ≤ 2 ^ (h - 1) * monoFormulaSize (brecMaj3 h) := by
  have h1 := brecMaj3_formulaSize_ge h hh
  have h2 := formulaSize_le_monoFormulaSize (brecMaj3_hasMonoFormula h)
  have h3 := Nat.mul_le_mul_left (2 ^ (h - 1)) h2
  exact Nat.le_trans h1 h3

/-- Closed-form unconditional bound: `10 * 9^h ≤ 9 * 2^h * L(BRecMAJ_3^h)` (`h ≥ 1`). -/
theorem brecMaj3_formulaSize_ge_closed (h : Nat) (hh : 1 ≤ h) :
    10 * 9 ^ h ≤ 9 * 2 ^ h * formulaSize (brecMaj3 h) := by
  have hbase := brecMaj3_formulaSize_ge h hh
  have hmul := Nat.mul_le_mul_left 18 hbase
  have h9 : 9 ^ h = 9 * 9 ^ (h - 1) := by
    have heq : h - 1 + 1 = h := by omega
    have h1 : 9 ^ (h - 1 + 1) = 9 ^ (h - 1) * 9 := Nat.pow_succ 9 (h - 1)
    rw [heq] at h1; rw [h1, Nat.mul_comm]
  have h2 : 2 ^ h = 2 * 2 ^ (h - 1) := by
    have heq : h - 1 + 1 = h := by omega
    have h1 : 2 ^ (h - 1 + 1) = 2 ^ (h - 1) * 2 := Nat.pow_succ 2 (h - 1)
    rw [heq] at h1; rw [h1, Nat.mul_comm]
  rw [h9, h2]
  have h109 : 10 * 9 = 18 * 5 := rfl
  have h92 : 9 * 2 = 18 := rfl
  have eqL : 10 * (9 * 9 ^ (h - 1)) = 18 * (5 * 9 ^ (h - 1)) := by
    rw [← Nat.mul_assoc 10 9, h109, Nat.mul_assoc 18 5]
  have eqR : 9 * (2 * 2 ^ (h - 1)) * formulaSize (brecMaj3 h) =
      18 * (2 ^ (h - 1) * formulaSize (brecMaj3 h)) := by
    rw [← Nat.mul_assoc 9 2, h92, Nat.mul_assoc 18]
  omega

/-- Concrete unconditional integer-rounded bounds for `h = 2` and `h = 3`. -/
theorem brecMaj3_2_ge_23 : 23 ≤ formulaSize (brecMaj3 2) := by
  have h : 9 * formulaSize (brecMaj3 1) ≤ 2 * formulaSize (brecMaj3 2) := brecMaj3_step_ge 1
  rw [brecMaj3_one_eq_maj3, maj3_formulaSize] at h
  omega

theorem brecMaj3_3_ge_104 : 104 ≤ formulaSize (brecMaj3 3) := by
  have h2 := brecMaj3_2_ge_23
  have h3 : 9 * formulaSize (brecMaj3 2) ≤ 2 * formulaSize (brecMaj3 3) := brecMaj3_step_ge 2
  omega

/-- Unconditional super-spectral KW communication depth at `h = 3`: `d(BRecMAJ_3^3) ≥ 7 > 6 = 2*3`. -/
theorem brecMaj3_3_depth_ge_7 : 7 ≤ formulaDepth (brecMaj3 3) := by
  have hsz := brecMaj3_3_ge_104
  have hpow := formulaSize_le_two_pow_depth (brecMaj3_hasFormula 3)
  apply Classical.byContradiction
  intro hlt
  have hle : formulaDepth (brecMaj3 3) ≤ 6 := by omega
  have h64 : 2 ^ formulaDepth (brecMaj3 3) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) hle
  have h26 : 2 ^ 6 = 64 := by decide
  omega

/-- Pure-`Nat` exponential domination: `∀ K, ∃ m, K * 8^m < 9^m`. -/
private theorem exists_pow9_gt_mul_pow8 (K : Nat) : ∃ m : Nat, K * 8 ^ m < 9 ^ m := by
  -- Since `9^6 = 531441 > 524288 = 2 * 8^6`, by induction `2^r * 8^(6*r) ≤ 9^(6*r)` for all `r`,
  -- and `K < 2^K` for all `K`!
  have hstep6 : 2 * 8 ^ 6 ≤ 9 ^ 6 := by decide
  have hpow2 : ∀ r : Nat, 2 ^ r * 8 ^ (6 * r) ≤ 9 ^ (6 * r) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have hmul := Nat.mul_le_mul ih hstep6
      have h8 : 8 ^ (6 * (r + 1)) = 8 ^ (6 * r) * 8 ^ 6 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
      have h9 : 9 ^ (6 * (r + 1)) = 9 ^ (6 * r) * 9 ^ 6 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
      rw [Nat.pow_succ, h8, h9]
      have eqL : 2 ^ r * 2 * (8 ^ (6 * r) * 8 ^ 6) = (2 ^ r * 8 ^ (6 * r)) * (2 * 8 ^ 6) := by ac_rfl
      omega
  have hlt2 : ∀ n : Nat, n < 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.pow_succ]; omega
  refine ⟨6 * K, ?_⟩
  have h1 : K * 8 ^ (6 * K) < 2 ^ K * 8 ^ (6 * K) :=
    Nat.mul_lt_mul_of_pos_right (hlt2 K) (Nat.pow_pos (by decide))
  have h2 := hpow2 K
  omega

/-- Unconditional super-spectral exponential divergence: `L(BRecMAJ_3^h) / 4^h → ∞`. -/
theorem brecMaj3_super_spectral : ∀ K : Nat, ∃ h : Nat, K * 4 ^ h < formulaSize (brecMaj3 h) := by
  intro K
  obtain ⟨m, hm⟩ := exists_pow9_gt_mul_pow8 (4 * K)
  refine ⟨m + 1, ?_⟩
  have hge := brecMaj3_formulaSize_ge (m + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hge
  -- From `4*K * 8^m < 9^m`, multiply by `5`: `5 * (4*K * 8^m) < 5 * 9^m ≤ 2^m * L(m+1)`.
  -- Note `K * 4^(m+1) * 2^m = 4 * K * 8^m < 5 * (4 * K * 8^m)` when `K > 0`; handle cleanly via `4*K*8^m < 9^m ≤ 5*9^m`!
  have h4pow : 2 ^ m * (K * 4 ^ (m + 1)) = (4 * K) * 8 ^ m := by
    have h8 : 8 ^ m = 2 ^ m * 4 ^ m := by
      have : (8 : Nat) = 2 * 4 := by decide
      rw [this, Nat.mul_pow]
    rw [h8, Nat.pow_succ 4 m]
    ac_rfl
  have hlt : 2 ^ m * (K * 4 ^ (m + 1)) < 2 ^ m * formulaSize (brecMaj3 (m + 1)) := by
    have h1 : 9 ^ m ≤ 5 * 9 ^ m := by omega
    omega
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- Unconditional super-linear KW depth separation: `∀ C, ∃ h, 2*h + C < d(BRecMAJ_3^h)`. -/
theorem brecMaj3_depth_super_linear : ∀ C : Nat, ∃ h : Nat, 2 * h + C < formulaDepth (brecMaj3 h) := by
  intro C
  obtain ⟨h, hh⟩ := brecMaj3_super_spectral (2 ^ C)
  refine ⟨h, ?_⟩
  have hpow := formulaSize_le_two_pow_depth (brecMaj3_hasFormula h)
  have h24 : 2 ^ (2 * h + C) = 2 ^ C * 4 ^ h := by
    rw [Nat.pow_add, Nat.pow_mul, Nat.mul_comm]
  have hlt : 2 ^ (2 * h + C) < 2 ^ formulaDepth (brecMaj3 h) := by omega
  apply Classical.byContradiction
  intro hle
  have hle' : formulaDepth (brecMaj3 h) ≤ 2 * h + C := by omega
  have hge' : 2 ^ formulaDepth (brecMaj3 h) ≤ 2 ^ (2 * h + C) :=
    Nat.pow_le_pow_right (by decide) hle'
  omega

/-! ## Theorem 3c: M01-Boosted Exponential Lower Bounds (from `L(BRecMAJ_3^2) ≥ 25`) -/

theorem brecMaj3_formulaSize_ge_from2 (h : Nat) (hh : 2 ≤ h)
    (h2 : 25 ≤ formulaSize (brecMaj3 2)) :
    25 * 9 ^ (h - 2) ≤ 2 ^ (h - 2) * formulaSize (brecMaj3 h) := by
  induction h with
  | zero => omega
  | succ k ih =>
    by_cases hk2 : k = 1
    · subst hk2
      simpa using h2
    · have hkge : 2 ≤ k := by omega
      have ih' := ih hkge
      have hstep := brecMaj3_step_ge k
      have h1 := Nat.mul_le_mul_left 9 ih'
      have h2' := Nat.mul_le_mul_left (2 ^ (k - 2)) hstep
      have hsub : k + 1 - 2 = (k - 2) + 1 := by omega
      rw [hsub, Nat.pow_succ 9 (k - 2), Nat.pow_succ 2 (k - 2)]
      have eqL : 25 * (9 ^ (k - 2) * 9) = 9 * (25 * 9 ^ (k - 2)) := by ac_rfl
      have eqM : 9 * (2 ^ (k - 2) * formulaSize (brecMaj3 k)) =
          2 ^ (k - 2) * (9 * formulaSize (brecMaj3 k)) := by ac_rfl
      have eqR : 2 ^ (k - 2) * (2 * formulaSize (brecMaj3 (k + 1))) =
          2 ^ (k - 2) * 2 * formulaSize (brecMaj3 (k + 1)) := by ac_rfl
      omega

theorem brecMaj3_formulaSize_ge_from2_closed (h : Nat) (hh : 2 ≤ h)
    (h2 : 25 ≤ formulaSize (brecMaj3 2)) :
    100 * 9 ^ h ≤ 81 * 2 ^ h * formulaSize (brecMaj3 h) := by
  have hbase := brecMaj3_formulaSize_ge_from2 h hh h2
  have hmul := Nat.mul_le_mul_left 324 hbase
  have h9 : 9 ^ h = 81 * 9 ^ (h - 2) := by
    have heq : h - 2 + 2 = h := by omega
    have h1 : 9 ^ (h - 2 + 2) = 9 ^ (h - 2) * 9 ^ 2 := Nat.pow_add 9 (h - 2) 2
    rw [heq] at h1; rw [h1, Nat.mul_comm]
  have h2pow : 2 ^ h = 4 * 2 ^ (h - 2) := by
    have heq : h - 2 + 2 = h := by omega
    have h1 : 2 ^ (h - 2 + 2) = 2 ^ (h - 2) * 2 ^ 2 := Nat.pow_add 2 (h - 2) 2
    rw [heq] at h1; rw [h1, Nat.mul_comm]
  rw [h9, h2pow]
  have h10081 : 100 * 81 = 324 * 25 := rfl
  have h814 : 81 * 4 = 324 := rfl
  have eqL : 100 * (81 * 9 ^ (h - 2)) = 324 * (25 * 9 ^ (h - 2)) := by
    rw [← Nat.mul_assoc 100 81, h10081, Nat.mul_assoc 324 25]
  have eqR : 81 * (4 * 2 ^ (h - 2)) * formulaSize (brecMaj3 h) =
      324 * (2 ^ (h - 2) * formulaSize (brecMaj3 h)) := by
    rw [← Nat.mul_assoc 81 4, h814, Nat.mul_assoc 324]
  omega

theorem brecMaj3_3_ge_113 (h2 : 25 ≤ formulaSize (brecMaj3 2)) :
    113 ≤ formulaSize (brecMaj3 3) := by
  have h : 9 * formulaSize (brecMaj3 2) ≤ 2 * formulaSize (brecMaj3 3) := brecMaj3_step_ge 2
  omega

theorem brecMaj3_4_ge_509 (h2 : 25 ≤ formulaSize (brecMaj3 2)) :
    509 ≤ formulaSize (brecMaj3 4) := by
  have h3 := brecMaj3_3_ge_113 h2
  have h : 9 * formulaSize (brecMaj3 3) ≤ 2 * formulaSize (brecMaj3 4) := brecMaj3_step_ge 3
  omega

theorem brecMaj3_5_ge_2291 (h2 : 25 ≤ formulaSize (brecMaj3 2)) :
    2291 ≤ formulaSize (brecMaj3 5) := by
  have h4 := brecMaj3_4_ge_509 h2
  have h : 9 * formulaSize (brecMaj3 4) ≤ 2 * formulaSize (brecMaj3 5) := brecMaj3_step_ge 4
  omega

end RecMaj3Shrinkage
