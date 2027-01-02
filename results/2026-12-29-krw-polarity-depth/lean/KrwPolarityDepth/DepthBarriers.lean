module

public import KrwPolarityDepth.ReverseFamilies

@[expose] public section

namespace KrwPolarityDepth

open Formula

/-!
# Depth-3 Cherry-Parity Barrier, Exact Sizes of `J_5` and `J_6`, and Minimal-Arity (`n = 6`) Monotone vs Non-Monotone Depth Separation

Zero external dependencies (pure Lean 4 `v4.37.0-rc1`, NO `native_decide`).

Proves:
1. General Cherry-Parity Barrier on full depth-3 formulas (`size = 8`, `depth ≤ 3`).
2. Proposition C.6: `L(MAJ_3(Y) ∨ (z₁ ∧ (z₂ ∨ z₃))) = 8` and `d(MAJ_3(Y) ∨ (z₁ ∧ (z₂ ∨ z₃))) = 4`.
3. Exact sizes via `positive_leaf_ancestor_chain`: `L(J_5) = 9`, `L(J_6) = L_m(J_6) = 11`.
4. Exact non-monotone depth `d(J_6) = 4` (via explicit 16-leaf 1-negation witness) and `d(J_6^d) = 4`.
5. Exact monotone depth `d_m(J_6) = 5` and strict separation `d(J_6) < d_m(J_6)` (pure cherry-parity
   reduction + kernel-checked Pareto depth-2 dominance certificate, strictly standard axioms).
-/

/-! ## Part 1: Full Depth-3 Four-Cherry Decomposition & Structural Absorption -/

/-- A subtree predicate recording that some node inside `T` collapses to a constant under `assign`
    while containing at least one variable from `U`. -/
def KillsPositiveIn {α : Type} [DecidableEq α] (U : List α) (assign : α → Option Bool) :
    Formula α → Prop
  | .lit _ _ => False
  | .node op l r =>
    (match (Formula.node op l r).restrict assign with
     | .inl _ => 1 ≤ (Formula.node op l r).varCountSum U
     | .inr _ => False) ∨
    KillsPositiveIn U assign l ∨ KillsPositiveIn U assign r

theorem varCountSum_pos_of_kills {α : Type} [DecidableEq α] (U : List α)
    (assign : α → Option Bool) (T : Formula α) (hk : KillsPositiveIn U assign T) :
    1 ≤ T.varCountSum U := by
  induction T with
  | lit _ _ => exact False.elim hk
  | node op l r ihl ihr =>
    rcases hk with htop | hl | hr
    · cases hres : (Formula.node op l r).restrict assign with
      | inl b => simp [hres] at htop; exact htop
      | inr _ => simp [hres] at htop
    · have := ihl hl; rw [Formula.varCountSum_node]; omega
    · have := ihr hr; rw [Formula.varCountSum_node]; omega

theorem varCountSum_restrict_le {α : Type} [DecidableEq α] (U : List α)
    (assign : α → Option Bool) (T T' : Formula α) (hres : T.restrict assign = .inr T') :
    T'.varCountSum U ≤ T.varCountSum U := by
  induction U with
  | nil => simp [Formula.varCountSum]
  | cons x xs ih =>
    simp only [Formula.varCountSum_cons]
    have := Formula.varCount_restrict_le assign x T T' hres; omega

/-- If `T` has a subtree with `varCountSum U ≥ 1` that collapses to a constant under `assign`,
    then `T'` loses strictly at least one `U`-leaf. -/
theorem varCountSum_restrict_lt_of_kills {α : Type} [DecidableEq α] (U : List α)
    (assign : α → Option Bool) (T T' : Formula α) (hres : T.restrict assign = .inr T')
    (hk : KillsPositiveIn U assign T) :
    T'.varCountSum U < T.varCountSum U := by
  induction T generalizing T' with
  | lit _ _ => exact False.elim hk
  | node op l r ihl ihr =>
    rcases hk with htop | hkl | hkr
    · rw [hres] at htop; exact False.elim htop
    · simp only [Formula.restrict] at hres
      cases hl : l.restrict assign with
      | inl b =>
        cases hr : r.restrict assign with
        | inl c => simp [hl, hr] at hres
        | inr r' =>
          have hpos := varCountSum_pos_of_kills U assign l hkl
          have hle := varCountSum_restrict_le U assign r r' hr
          simp only [hl, hr] at hres
          split at hres <;> cases hres
          rw [Formula.varCountSum_node]; omega
      | inr l' =>
        cases hr : r.restrict assign with
        | inl c =>
          have hlt := ihl l' hl hkl
          simp only [hl, hr] at hres
          split at hres <;> cases hres
          rw [Formula.varCountSum_node]; omega
        | inr r' =>
          simp only [hl, hr] at hres; cases hres
          have hlt := ihl l' hl hkl
          have hle := varCountSum_restrict_le U assign r r' hr
          rw [Formula.varCountSum_node, Formula.varCountSum_node]; omega
    · simp only [Formula.restrict] at hres
      cases hl : l.restrict assign with
      | inl b =>
        cases hr : r.restrict assign with
        | inl c => simp [hl, hr] at hres
        | inr r' =>
          have hlt := ihr r' hr hkr
          simp only [hl, hr] at hres
          split at hres <;> cases hres
          rw [Formula.varCountSum_node]; omega
      | inr l' =>
        cases hr : r.restrict assign with
        | inl c =>
          have hpos := varCountSum_pos_of_kills U assign r hkr
          have hle := varCountSum_restrict_le U assign l l' hl
          simp only [hl, hr] at hres
          split at hres <;> cases hres
          rw [Formula.varCountSum_node]; omega
        | inr r' =>
          simp only [hl, hr] at hres; cases hres
          have hle := varCountSum_restrict_le U assign l l' hl
          have hlt := ihr r' hr hkr
          rw [Formula.varCountSum_node, Formula.varCountSum_node]; omega

/-- Predicate: `T` contains a cherry subtree `(.node cop (.lit u pu) (.lit v pv))`
    (with leaves in either order). -/
def ContainsCherry {α : Type} (cop : GateOp) (u v : α) (pu pv : Bool) : Formula α → Prop
  | .lit _ _ => False
  | .node op l r =>
    (op = cop ∧ ((l = .lit u pu ∧ r = .lit v pv) ∨ (l = .lit v pv ∧ r = .lit u pu))) ∨
    ContainsCherry cop u v pu pv l ∨ ContainsCherry cop u v pu pv r

theorem containsCherry_implies_kills {α : Type} [DecidableEq α]
    (U : List α) (hU : U.Nodup) (assign : α → Option Bool)
    (cop : GateOp) (u v : α) (pu pv : Bool) (huU : u ∈ U)
    (b : Bool) (hv : assign v = some b) (habs : evalLit pv b = cop.absorb)
    (T : Formula α) (hc : ContainsCherry cop u v pu pv T) :
    KillsPositiveIn U assign T := by
  induction T with
  | lit _ _ => exact False.elim hc
  | node op l r ihl ihr =>
    rcases hc with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | hcl | hcr
    · left
      have hres : (Formula.node op (.lit u pu) (.lit v pv)).restrict assign = .inl op.absorb := by
        simp only [Formula.restrict, hv, habs]
        cases ha : assign u <;> simp
      rw [hres]
      rw [Formula.varCountSum_node, Formula.varCountSum_lit_of_nodup hU,
          Formula.varCountSum_lit_of_nodup hU]
      simp [huU]
    · left
      have hres : (Formula.node op (.lit v pv) (.lit u pu)).restrict assign = .inl op.absorb := by
        simp only [Formula.restrict, hv, habs]
        cases ha : assign u <;> simp
      rw [hres]
      rw [Formula.varCountSum_node, Formula.varCountSum_lit_of_nodup hU,
          Formula.varCountSum_lit_of_nodup hU]
      simp [huU]
    · exact Or.inr (Or.inl (ihl hcl))
    · exact Or.inr (Or.inr (ihr hcr))

theorem containsCherry_varCount_pos {α : Type} [DecidableEq α]
    (cop : GateOp) (u v : α) (pu pv : Bool) (T : Formula α)
    (hc : ContainsCherry cop u v pu pv T) :
    1 ≤ T.varCount u := by
  induction T with
  | lit _ _ => exact False.elim hc
  | node op l r ihl ihr =>
    rcases hc with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | hcl | hcr
    · simp [Formula.varCount]
    · simp [Formula.varCount]
    · have := ihl hcl; simp [Formula.varCount]; omega
    · have := ihr hcr; simp [Formula.varCount]; omega

theorem containsCherry_pol_true_of_isMonotone {α : Type}
    (cop : GateOp) (u v : α) (pu pv : Bool) (T : Formula α)
    (hm : T.isMonotone = true) (hc : ContainsCherry cop u v pu pv T) :
    pu = true ∧ pv = true := by
  induction T with
  | lit _ _ => exact False.elim hc
  | node op l r ihl ihr =>
    simp only [Formula.isMonotone, Bool.and_eq_true] at hm
    rcases hc with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | hcl | hcr
    · exact hm
    · exact ⟨hm.2, hm.1⟩
    · exact ihl hm.1 hcl
    · exact ihr hm.2 hcr

/-- If variable `u` occurs ONLY ONCE in `T` and sits inside a cherry `u op v` (with polarities
    `pu, pv`), then whenever `v` evaluates to the absorbing value of `op`, `T.eval` is independent of `u`. -/
theorem eval_indep_of_unique_in_cherry {α : Type} [DecidableEq α]
    (cop : GateOp) (u v : α) (pu pv : Bool) (huv : u ≠ v)
    (T : Formula α) (hcnt : T.varCount u = 1) (hc : ContainsCherry cop u v pu pv T)
    (env : α → Bool) (habs : evalLit pv (env v) = cop.absorb) :
    T.eval (updateEnv env u false) = T.eval (updateEnv env u true) := by
  induction T with
  | lit _ _ => exact False.elim hc
  | node op l r ihl ihr =>
    simp only [Formula.varCount] at hcnt
    rcases hc with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | hcl | hcr
    · simp [Formula.eval, updateEnv, huv.symm, habs]
    · simp [Formula.eval, updateEnv, huv.symm, habs]
    · have hlpos := containsCherry_varCount_pos cop u v pu pv l hcl
      have hl1 : l.varCount u = 1 := by omega
      have hr0 : r.varCount u = 0 := by omega
      simp [Formula.eval, ihl hl1 hcl, eval_updateEnv_of_varCount_zero u r hr0 env]
    · have hrpos := containsCherry_varCount_pos cop u v pu pv r hcr
      have hr1 : r.varCount u = 1 := by omega
      have hl0 : l.varCount u = 0 := by omega
      simp [Formula.eval, ihr hr1 hcr, eval_updateEnv_of_varCount_zero u l hl0 env]

private theorem full_depth1_eq_cherry {α : Type} (T : Formula α) (hd : T.depth ≤ 1) (hsz : T.size = 2) :
    ∃ op u pu v pv, T = .node op (.lit u pu) (.lit v pv) := by
  cases T with
  | lit _ _ => simp [Formula.size] at hsz
  | node op l r =>
    simp only [Formula.size, Formula.depth] at hsz hd
    have hl1 : l.size = 1 := by have := l.size_pos; have := r.size_pos; omega
    have hr1 : r.size = 1 := by have := l.size_pos; have := r.size_pos; omega
    cases l with
    | node _ ll lr => simp [Formula.size] at hl1; have := ll.size_pos; have := lr.size_pos; omega
    | lit u pu =>
      cases r with
      | node _ rl rr => simp [Formula.size] at hr1; have := rl.size_pos; have := rr.size_pos; omega
      | lit v pv => exact ⟨op, u, pu, v, pv, rfl⟩

/-- **Cherry-Parity Extraction Lemma**:
    In any full depth-3 formula (`T.depth ≤ 3`, `T.size = 8`), if `T.varCountSum U` is ODD
    (for a `Nodup` list `U`), then `T` contains a mixed cherry with one variable in `U` and
    one variable outside `U`. -/
theorem exists_mixed_cherry_of_depth3_odd {α : Type} [DecidableEq α]
    (U : List α) (hU : U.Nodup) (T : Formula α)
    (hd : T.depth ≤ 3) (hsz : T.size = 8) (hodd : T.varCountSum U % 2 = 1) :
    ∃ cop u v pu pv, u ∈ U ∧ v ∉ U ∧ ContainsCherry cop u v pu pv T := by
  have cherry_odd : ∀ (C : Formula α), C.depth ≤ 1 → C.size = 2 → C.varCountSum U % 2 = 1 →
      ∃ cop u v pu pv, u ∈ U ∧ v ∉ U ∧ ContainsCherry cop u v pu pv C := by
    intro C hCd hCsz hCodd
    obtain ⟨op, a, pa, b, pb, rfl⟩ := full_depth1_eq_cherry C hCd hCsz
    rw [Formula.varCountSum_node, Formula.varCountSum_lit_of_nodup hU,
        Formula.varCountSum_lit_of_nodup hU] at hCodd
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
    · simp [ha, hb] at hCodd
    · exact ⟨op, a, b, pa, pb, ha, hb, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
    · exact ⟨op, b, a, pb, pa, hb, ha, Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩
    · simp [ha, hb] at hCodd
  have d2_odd : ∀ (D : Formula α), D.depth ≤ 2 → D.size = 4 → D.varCountSum U % 2 = 1 →
      ∃ cop u v pu pv, u ∈ U ∧ v ∉ U ∧ ContainsCherry cop u v pu pv D := by
    intro D hDd hDsz hDodd
    cases D with
    | lit _ _ => simp [Formula.size] at hDsz
    | node op l r =>
      simp only [Formula.depth, Formula.size] at hDd hDsz
      have hld : l.depth ≤ 1 := by omega
      have hrd : r.depth ≤ 1 := by omega
      have hls : l.size ≤ 2 := by
        have := l.size_le_two_pow_depth
        have : 2 ^ l.depth ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hld; omega
      have hrs : r.size ≤ 2 := by
        have := r.size_le_two_pow_depth
        have : 2 ^ r.depth ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hrd; omega
      have hle2 : l.size = 2 := by omega
      have hre2 : r.size = 2 := by omega
      rw [Formula.varCountSum_node] at hDodd
      by_cases hlodd : l.varCountSum U % 2 = 1
      · obtain ⟨cop, u, v, pu, pv, hu, hv, hc⟩ := cherry_odd l hld hle2 hlodd
        exact ⟨cop, u, v, pu, pv, hu, hv, Or.inr (Or.inl hc)⟩
      · have hrodd : r.varCountSum U % 2 = 1 := by omega
        obtain ⟨cop, u, v, pu, pv, hu, hv, hc⟩ := cherry_odd r hrd hre2 hrodd
        exact ⟨cop, u, v, pu, pv, hu, hv, Or.inr (Or.inr hc)⟩
  cases T with
  | lit _ _ => simp [Formula.size] at hsz
  | node op l r =>
    simp only [Formula.depth, Formula.size] at hd hsz
    have hld : l.depth ≤ 2 := by omega
    have hrd : r.depth ≤ 2 := by omega
    have hls : l.size ≤ 4 := by
      have := l.size_le_two_pow_depth
      have : 2 ^ l.depth ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hld; omega
    have hrs : r.size ≤ 4 := by
      have := r.size_le_two_pow_depth
      have : 2 ^ r.depth ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hrd; omega
    have hle4 : l.size = 4 := by omega
    have hre4 : r.size = 4 := by omega
    rw [Formula.varCountSum_node] at hodd
    by_cases hlodd : l.varCountSum U % 2 = 1
    · obtain ⟨cop, u, v, pu, pv, hu, hv, hc⟩ := d2_odd l hld hle4 hlodd
      exact ⟨cop, u, v, pu, pv, hu, hv, Or.inr (Or.inl hc)⟩
    · have hrodd : r.varCountSum U % 2 = 1 := by omega
      obtain ⟨cop, u, v, pu, pv, hu, hv, hc⟩ := d2_odd r hrd hre4 hrodd
      exact ⟨cop, u, v, pu, pv, hu, hv, Or.inr (Or.inr hc)⟩

/-! ## Proposition C.6: Depth-3 Cherry-Parity Barrier on `MAJ_3(Y) ∨ (z₁ ∧ (z₂ ∨ z₃))` -/

/-- Optimal 8-leaf, depth-4 monotone formula for `maj3OrAndOr`. -/
def maj3OrAndOrFormula : Formula (Fin 6) :=
  .node .or
    (.node .or (.node .and (.lit 0 true) (.lit 1 true))
               (.node .and (.lit 2 true) (.node .or (.lit 0 true) (.lit 1 true))))
    (.node .and (.lit 3 true) (.node .or (.lit 4 true) (.lit 5 true)))

theorem eval_maj3OrAndOrFormula : maj3OrAndOrFormula.eval = maj3OrAndOr := by
  funext env
  simp [maj3OrAndOrFormula, Formula.eval, GateOp.eval, maj3OrAndOr, maj3Val]

theorem maj3OrAndOr_formula_size : formulaSize maj3OrAndOr = 8 := by
  apply Nat.le_antisymm
  · exact formulaSize_le maj3OrAndOrFormula eval_maj3OrAndOrFormula
  · rcases exists_min_formula (hasFormula_fin (by omega) maj3OrAndOr) with ⟨T, hT, hsz⟩
    rw [← hsz]
    -- Project Z := 000 to get MAJ_3(Y) -> varCountSum [0, 1, 2] ≥ 5.
    have hY : 5 ≤ T.varCountSum [(0 : Fin 6), 1, 2] := by
      have hproj : formulaSize maj3 ≤ T.varCountSum [(0 : Fin 6), 1, 2] := by
        refine varCountSum_ge_of_projection T hT [(0 : Fin 6), 1, 2] (by decide)
          (fun p => if p.val < 3 then none else some false) ?_
          (fun p => if h : p.val < 3 then ⟨p.val, h⟩ else 0) maj3_not_const ?_
        · intro x hx; fin_cases x <;> simp at hx ⊢
        · intro env; simp [maj3OrAndOr, maj3, applyAssign]
      rw [maj3_formula_size] at hproj; exact hproj
    -- Essential dependence on z1, z2, z3 -> varCount 3, 4, 5 ≥ 1.
    have h3 : 1 ≤ T.varCount 3 :=
      varCount_pos_of_dependsOn ⟨fin6Env false false false false true false, by decide⟩ T hT
    have h4 : 1 ≤ T.varCount 4 :=
      varCount_pos_of_dependsOn ⟨fin6Env false false false true false false, by decide⟩ T hT
    have h5 : 1 ≤ T.varCount 5 :=
      varCount_pos_of_dependsOn ⟨fin6Env false false false true false false, by decide⟩ T hT
    have htot := Formula.varCountSum_finRange T
    simp [Formula.varCountSum, List.finRange] at htot hY
    omega

/-- **Proposition C.6**: `d(MAJ_3(y₁,y₂,y₃) ∨ (z₁ ∧ (z₂ ∨ z₃))) = 4` despite `L = 8 = 2^3`. -/
theorem maj3OrAndOr_formula_depth : formulaDepth maj3OrAndOr = 4 := by
  apply Nat.le_antisymm
  · exact formulaDepth_le maj3OrAndOrFormula eval_maj3OrAndOrFormula
  · exact Classical.byContradiction fun hlt => by
      have hd : formulaDepth maj3OrAndOr ≤ 3 := by omega
      rcases exists_min_depth_formula (hasFormula_fin (by omega) maj3OrAndOr) with ⟨T, hT, hTd⟩
      have hTd3 : T.depth ≤ 3 := by omega
      have hsz_le : T.size ≤ 8 := by
        have h1 := T.size_le_two_pow_depth
        have h2 : 2 ^ T.depth ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) hTd3
        omega
      have hsz_ge : 8 ≤ T.size := by
        have := formulaSize_le T hT; rw [maj3OrAndOr_formula_size] at this; exact this
      have hsz8 : T.size = 8 := by omega
      have hY_ge : 5 ≤ T.varCountSum [(0 : Fin 6), 1, 2] := by
        have hproj : formulaSize maj3 ≤ T.varCountSum [(0 : Fin 6), 1, 2] := by
          refine varCountSum_ge_of_projection T hT [(0 : Fin 6), 1, 2] (by decide)
            (fun p => if p.val < 3 then none else some false) ?_
            (fun p => if h : p.val < 3 then ⟨p.val, h⟩ else 0) maj3_not_const ?_
          · intro x hx; fin_cases x <;> simp at hx ⊢
          · intro env; simp [maj3OrAndOr, maj3, applyAssign]
        rw [maj3_formula_size] at hproj; exact hproj
      have h3 : 1 ≤ T.varCount 3 :=
        varCount_pos_of_dependsOn ⟨fin6Env false false false false true false, by decide⟩ T hT
      have h4 : 1 ≤ T.varCount 4 :=
        varCount_pos_of_dependsOn ⟨fin6Env false false false true false false, by decide⟩ T hT
      have h5 : 1 ≤ T.varCount 5 :=
        varCount_pos_of_dependsOn ⟨fin6Env false false false true false false, by decide⟩ T hT
      have htot := Formula.varCountSum_finRange T
      simp [Formula.varCountSum, List.finRange] at htot hY_ge
      have hY5 : T.varCountSum [(0 : Fin 6), 1, 2] = 5 := by
        simp [Formula.varCountSum]; omega
      obtain ⟨cop, u, v, pu, pv, hu, hv, hc⟩ :=
        exists_mixed_cherry_of_depth3_odd [(0 : Fin 6), 1, 2] (by decide) T hTd3 hsz8 (by omega)
      -- Choose z-assignment making `evalLit pv (val v) = cop.absorb` while `z1 ∧ (z2 ∨ z3) = false`.
      let target : Bool := if pv then cop.absorb else !cop.absorb
      have htarget : evalLit pv target = cop.absorb := by
        cases pv <;> cases cop <;> rfl
      -- For `target = false`, set Z = 000; for `target = true`, set only `v` to `true` and others `false`.
      let zVal : Fin 6 → Bool := fun p => if target then (p == v) else false
      let assign : Fin 6 → Option Bool := fun p => if p.val < 3 then none else some (zVal p)
      have hv_ge3 : 3 ≤ v.val := by
        fin_cases v
        · exact absurd (by decide) hv
        · exact absurd (by decide) hv
        · exact absurd (by decide) hv
        · omega
        · omega
        · omega
      have hzv_eq : assign v = some target := by
        have hnot : ¬ (v.val < 3) := by omega
        simp [assign, hnot, zVal]
      have hz_false : (zVal 3 && (zVal 4 || zVal 5)) = false := by
        dsimp only [zVal]
        cases target
        · rfl
        · fin_cases v
          · omega
          · omega
          · omega
          · rfl
          · rfl
          · rfl
      have hkills : KillsPositiveIn [(0 : Fin 6), 1, 2] assign T :=
        containsCherry_implies_kills [(0 : Fin 6), 1, 2] (by decide) assign cop u v pu pv hu
          target hzv_eq htarget T hc
      have hnc : ¬ IsConstant (fnRestrict assign maj3OrAndOr) := by
        rintro ⟨b, hb⟩
        have h0 := hb (fin6Env false false false false false false)
        have h1 := hb (fin6Env true true true false false false)
        simp only [fnRestrict, maj3OrAndOr, applyAssign, assign, fin6Env, maj3Val] at h0 h1
        have h0' : (zVal 3 && (zVal 4 || zVal 5)) = b := by simpa using h0
        have h1' : true = b := by simpa using h1
        rw [hz_false] at h0'; rw [← h0'] at h1'; cases h1'
      obtain ⟨T', hres, hT'⟩ := restrict_eq_inr_of_not_const assign T hT hnc
      have hlt_Y : T'.varCountSum [(0 : Fin 6), 1, 2] < 5 := by
        have := varCountSum_restrict_lt_of_kills [(0 : Fin 6), 1, 2] assign T T' hres hkills
        omega
      -- Yet `T'` projects to `MAJ_3` on `[0, 1, 2]`, requiring `≥ 5` leaves!
      have hT'_ge : 5 ≤ T'.varCountSum [(0 : Fin 6), 1, 2] := by
        have hproj : formulaSize maj3 ≤ T'.varCountSum [(0 : Fin 6), 1, 2] := by
          refine varCountSum_ge_of_projection T' hT' [(0 : Fin 6), 1, 2] (by decide)
            (fun p => if p.val < 3 then none else some false) ?_
            (fun p => if h : p.val < 3 then ⟨p.val, h⟩ else 0) maj3_not_const ?_
          · intro x hx; fin_cases x <;> simp at hx ⊢
          · intro env
            simp only [fnRestrict, maj3OrAndOr, applyAssign, assign, maj3]
            have h345 : (zVal 3 && (zVal 4 || zVal 5)) = false := hz_false
            simp [h345]
        rw [maj3_formula_size] at hproj; exact hproj
      omega

/-! ## Part 2: Exact Formula Sizes `L(J_5) = 9` and `L(J_6) = L_m(J_6) = 11` via `positive_leaf_ancestor_chain` -/

/-- Monotone 9-leaf, depth-5 formula for `J_5`. -/
def j5MonoFormula : Formula (Fin 5) :=
  .node .or
    (.node .and (.lit 0 true) (.lit 1 true))
    (.node .and (.node .or (.lit 0 true) (.lit 1 true))
      (.node .or (.node .and (.lit 2 true) (.lit 3 true))
                 (.node .and (.lit 4 true) (.node .or (.lit 2 true) (.lit 3 true)))))

theorem eval_j5MonoFormula : j5MonoFormula.eval = j5 := by
  funext env
  simp only [j5MonoFormula, Formula.eval, GateOp.eval, Formula.evalLit, j5, maj3Val]
  cases env 0 <;> cases env 1 <;> cases env 2 <;> cases env 3 <;> cases env 4 <;> rfl

/-- Monotone 11-leaf, depth-5 formula for `J_6`. -/
def j6MonoFormula : Formula (Fin 6) :=
  .node .or
    (.node .and (.lit 0 true) (.node .and (.lit 1 true) (.lit 2 true)))
    (.node .and (.node .or (.lit 0 true) (.node .and (.lit 1 true) (.lit 2 true)))
      (.node .or (.node .and (.lit 3 true) (.lit 4 true))
                 (.node .and (.lit 5 true) (.node .or (.lit 3 true) (.lit 4 true)))))

theorem eval_j6MonoFormula : j6MonoFormula.eval = j6 := by
  funext env
  simp only [j6MonoFormula, Formula.eval, GateOp.eval, Formula.evalLit, j6, maj3Val]
  cases env 0 <;> cases env 1 <;> cases env 2 <;> cases env 3 <;> cases env 4 <;> cases env 5 <;> rfl

private theorem L_plus_star_ge_six_j5_slice (F : (Fin 5 → Bool) → Bool) (ba bb : Bool)
    (hrise_b : ∃ env, F (updateEnv env 1 false) = false ∧ F (updateEnv env 1 true) = true)
    (h110 : F (fin5Env ba bb true true false) = true)
    (h101 : F (fin5Env ba bb true false true) = true)
    (h011 : F (fin5Env ba bb false true true) = true)
    (h100 : F (fin5Env ba bb true false false) = false)
    (h010 : F (fin5Env ba bb false true false) = false)
    (h001 : F (fin5Env ba bb false false true) = false) :
    6 ≤ L_plus_star F := by
  let g : (Fin 3 → Bool) → Bool := fun e => F (fin5Env ba bb (e 0) (e 1) (e 2))
  have hg5 : 5 ≤ L_plus g := L_plus_ge_five_of_maj3_core h110 h101 h011 h100 h010 h001
  have hnc_g : ¬ IsConstant g := by
    rintro ⟨b, hb⟩
    have ha := hb (fin3Env true true false); have hc := hb (fin3Env true false false)
    simp only [g, fin3Env, fin_val_0, fin_val_1, fin_val_2] at ha hc
    rw [h110] at ha; rw [h100] at hc; rw [← ha] at hc; cases hc
  have hnc_F : ¬ IsConstant F := by rintro ⟨b, hb⟩; exact hnc_g ⟨b, fun e => hb _⟩
  rw [L_plus_star_eq_of_not_const hnc_F]
  rcases exists_min_posCount_formula (hasFormula_fin (by omega) F) with ⟨TF, hTF, hpF⟩
  rw [← hpF]
  have hb1 : 1 ≤ TF.posCountVar 1 := posCountVar_pos_of_rising hrise_b TF hTF
  have hZ5 : 5 ≤ TF.posCountSum [(2 : Fin 5), 3, 4] := by
    have hproj : L_plus g ≤ TF.posCountSum [(2 : Fin 5), 3, 4] := by
      refine posCountSum_ge_of_projection TF hTF [(2 : Fin 5), 3, 4] (by decide)
        (fun p => if p = 0 then some ba else if p = 1 then some bb else none) ?_
        (fun p => if p = 2 then 0 else if p = 3 then 1 else 2) hnc_g ?_
      · intro x hx; fin_cases x <;> simp at hx ⊢
      · intro env; dsimp only [g]; congr 1; funext i; fin_cases i <;> rfl
    omega
  have hle := Formula.posCountSum_le_posCount_of_nodup (xs := [(1 : Fin 5), 2, 3, 4]) (by decide) TF
  simp [Formula.posCountSum] at hle hZ5
  omega

/-- If `T` computes `J_5` and has at most 1 leaf of variable `0`, then `T.posCount ≥ 13` (hence `T.size ≥ 13`). -/
theorem j5_posCount_ge_13_of_var0_le_one (T : Formula (Fin 5)) (hT : T.eval = j5)
    (h0 : T.varCount 0 ≤ 1) : 13 ≤ T.posCount := by
  have hp0_ge : 1 ≤ T.posCountVar 0 :=
    posCountVar_pos_of_rising ⟨fin5Env false true false false false, by decide, by decide⟩ T hT
  have hadd := Formula.posCountVar_add_negCountVar (0 : Fin 5) T
  have hp0 : T.posCountVar 0 = 1 := by omega
  obtain ⟨αFn, βFn, hD, hZ, hO, hbd⟩ := positive_leaf_ancestor_chain (0 : Fin 5) T hT hp0
  have hα6 : 6 ≤ L_plus_star αFn :=
    L_plus_star_ge_six_j5_slice αFn false false
      ⟨fin5Env false false false false false,
        (congrArg αFn (funext fun i => by fin_cases i <;> rfl)).trans
          (hZ (fin5Env false false false false false) (by decide)),
        (congrArg αFn (funext fun i => by fin_cases i <;> rfl)).trans
          (hD (fin5Env false true false false false) (by decide) (by decide)).1⟩
      (hD (fin5Env false false true true false) (by decide) (by decide)).1
      (hD (fin5Env false false true false true) (by decide) (by decide)).1
      (hD (fin5Env false false false true true) (by decide) (by decide)).1
      (hZ (fin5Env false false true false false) (by decide))
      (hZ (fin5Env false false false true false) (by decide))
      (hZ (fin5Env false false false false true) (by decide))
  have hβ6 : 6 ≤ L_plus_star βFn :=
    L_plus_star_ge_six_j5_slice βFn false true
      ⟨fin5Env false false true true false,
        (congrArg βFn (funext fun i => by fin_cases i <;> rfl)).trans
          (hD (fin5Env false false true true false) (by decide) (by decide)).2,
        (congrArg βFn (funext fun i => by fin_cases i <;> rfl)).trans
          (hO (fin5Env false true true true false) (by decide))⟩
      (hO (fin5Env false true true true false) (by decide))
      (hO (fin5Env false true true false true) (by decide))
      (hO (fin5Env false true false true true) (by decide))
      (hD (fin5Env false true true false false) (by decide) (by decide)).2
      (hD (fin5Env false true false true false) (by decide) (by decide)).2
      (hD (fin5Env false true false false true) (by decide) (by decide)).2
  omega

private def swap01Fin5 (i : Fin 5) : Fin 5 :=
  if i = 0 then 1 else if i = 1 then 0 else i

theorem j5_posCount_ge_13_of_var1_le_one (T : Formula (Fin 5)) (hT : T.eval = j5)
    (h1 : T.varCount 1 ≤ 1) : 13 ≤ T.posCount := by
  let T' := T.mapVars swap01Fin5 (fun _ => false)
  have hT' : T'.eval = j5 := funext fun env => by
    simp [T', Formula.eval_mapVars, hT, j5, maj3Val, swap01Fin5]
    cases env 0 <;> cases env 1 <;> cases env 2 <;> cases env 3 <;> cases env 4 <;> rfl
  have hvc0 : T'.varCount 0 = T.varCount 1 := by
    have aux : ∀ S : Formula (Fin 5), (S.mapVars swap01Fin5 (fun _ => false)).varCount 0 = S.varCount 1 := by
      intro S; induction S with
      | lit v pol => fin_cases v <;> rfl
      | node op l r ihl ihr => simp [Formula.mapVars, Formula.varCount, ihl, ihr]
    exact aux T
  have hp := j5_posCount_ge_13_of_var0_le_one T' hT' (by omega)
  simpa [T', Formula.posCount_mapVars_noFlip] using hp

/-- Exact formula size `L(J_5) = 9`. -/
theorem j5_formula_size : formulaSize j5 = 9 := by
  apply Nat.le_antisymm
  · exact formulaSize_le j5MonoFormula eval_j5MonoFormula
  · rcases exists_min_formula (hasFormula_fin (by omega) j5) with ⟨T, hT, hsz⟩
    rw [← hsz]
    by_cases h0 : T.varCount 0 ≤ 1
    · have := j5_posCount_ge_13_of_var0_le_one T hT h0; have := T.posCount_le_size; omega
    · by_cases h1 : T.varCount 1 ≤ 1
      · have := j5_posCount_ge_13_of_var1_le_one T hT h1; have := T.posCount_le_size; omega
      · have hZ : 5 ≤ T.varCountSum [(2 : Fin 5), 3, 4] := by
          have hproj : formulaSize maj3 ≤ T.varCountSum [(2 : Fin 5), 3, 4] := by
            refine varCountSum_ge_of_projection T hT [(2 : Fin 5), 3, 4] (by decide)
              (fun p => if p = 0 then some true else if p = 1 then some false else none) ?_
              (fun p => if p = 2 then 0 else if p = 3 then 1 else 2) maj3_not_const ?_
            · intro x hx; fin_cases x <;> simp at hx ⊢
            · intro env; simp [j5, maj3, maj3Val, applyAssign]
          rw [maj3_formula_size] at hproj; exact hproj
        have htot := Formula.varCountSum_finRange T
        simp [Formula.varCountSum, List.finRange] at htot hZ
        omega

private theorem L_plus_star_ge_seven_j6_slice (F : (Fin 6 → Bool) → Bool) (ba bp bq : Bool)
    (hrise_p : ∃ env, F (updateEnv env 1 false) = false ∧ F (updateEnv env 1 true) = true)
    (hrise_q : ∃ env, F (updateEnv env 2 false) = false ∧ F (updateEnv env 2 true) = true)
    (h110 : F (fin6Env ba bp bq true true false) = true)
    (h101 : F (fin6Env ba bp bq true false true) = true)
    (h011 : F (fin6Env ba bp bq false true true) = true)
    (h100 : F (fin6Env ba bp bq true false false) = false)
    (h010 : F (fin6Env ba bp bq false true false) = false)
    (h001 : F (fin6Env ba bp bq false false true) = false) :
    7 ≤ L_plus_star F := by
  let g : (Fin 3 → Bool) → Bool := fun e => F (fin6Env ba bp bq (e 0) (e 1) (e 2))
  have hg5 : 5 ≤ L_plus g := L_plus_ge_five_of_maj3_core h110 h101 h011 h100 h010 h001
  have hnc_g : ¬ IsConstant g := by
    rintro ⟨b, hb⟩
    have ha := hb (fin3Env true true false); have hc := hb (fin3Env true false false)
    simp only [g, fin3Env, fin_val_0, fin_val_1, fin_val_2] at ha hc
    rw [h110] at ha; rw [h100] at hc; rw [← ha] at hc; cases hc
  have hnc_F : ¬ IsConstant F := by rintro ⟨b, hb⟩; exact hnc_g ⟨b, fun e => hb _⟩
  rw [L_plus_star_eq_of_not_const hnc_F]
  rcases exists_min_posCount_formula (hasFormula_fin (by omega) F) with ⟨TF, hTF, hpF⟩
  rw [← hpF]
  have hp1 : 1 ≤ TF.posCountVar 1 := posCountVar_pos_of_rising hrise_p TF hTF
  have hq1 : 1 ≤ TF.posCountVar 2 := posCountVar_pos_of_rising hrise_q TF hTF
  have hZ5 : 5 ≤ TF.posCountSum [(3 : Fin 6), 4, 5] := by
    have hproj : L_plus g ≤ TF.posCountSum [(3 : Fin 6), 4, 5] := by
      refine posCountSum_ge_of_projection TF hTF [(3 : Fin 6), 4, 5] (by decide)
        (fun p => if p = 0 then some ba else if p = 1 then some bp else if p = 2 then some bq else none) ?_
        (fun p => if p = 3 then 0 else if p = 4 then 1 else 2) hnc_g ?_
      · intro x hx; fin_cases x <;> simp at hx ⊢
      · intro env; dsimp only [g]; congr 1; funext i; fin_cases i <;> rfl
    omega
  have hle := Formula.posCountSum_le_posCount_of_nodup (xs := [(1 : Fin 6), 2, 3, 4, 5]) (by decide) TF
  simp [Formula.posCountSum] at hle hZ5
  omega

/-- Exact standard De Morgan formula size `L(J_6) = 11`. -/
theorem j6_formula_size : formulaSize j6 = 11 := by
  apply Nat.le_antisymm
  · exact formulaSize_le j6MonoFormula eval_j6MonoFormula
  · rcases exists_min_formula (hasFormula_fin (by omega) j6) with ⟨T, hT, hsz⟩
    rw [← hsz]
    by_cases ha : T.varCount 0 ≤ 1
    · have hp0_ge : 1 ≤ T.posCountVar 0 :=
        posCountVar_pos_of_rising ⟨fin6Env false true true false false false, by decide, by decide⟩ T hT
      have hadd := Formula.posCountVar_add_negCountVar (0 : Fin 6) T
      have hp0 : T.posCountVar 0 = 1 := by omega
      obtain ⟨αFn, βFn, hD, hZ, hO, hbd⟩ := positive_leaf_ancestor_chain (0 : Fin 6) T hT hp0
      have hα7 : 7 ≤ L_plus_star αFn :=
        L_plus_star_ge_seven_j6_slice αFn false false false
          ⟨fin6Env false false true false false false,
            (congrArg αFn (funext fun i => by fin_cases i <;> rfl)).trans
              (hZ (fin6Env false false true false false false) (by decide)),
            (congrArg αFn (funext fun i => by fin_cases i <;> rfl)).trans
              (hD (fin6Env false true true false false false) (by decide) (by decide)).1⟩
          ⟨fin6Env false true false false false false,
            (congrArg αFn (funext fun i => by fin_cases i <;> rfl)).trans
              (hZ (fin6Env false true false false false false) (by decide)),
            (congrArg αFn (funext fun i => by fin_cases i <;> rfl)).trans
              (hD (fin6Env false true true false false false) (by decide) (by decide)).1⟩
          (hD (fin6Env false false false true true false) (by decide) (by decide)).1
          (hD (fin6Env false false false true false true) (by decide) (by decide)).1
          (hD (fin6Env false false false false true true) (by decide) (by decide)).1
          (hZ (fin6Env false false false true false false) (by decide))
          (hZ (fin6Env false false false false true false) (by decide))
          (hZ (fin6Env false false false false false true) (by decide))
      have hβ7 : 7 ≤ L_plus_star βFn :=
        L_plus_star_ge_seven_j6_slice βFn false true true
          ⟨fin6Env false false true true true false,
            (congrArg βFn (funext fun i => by fin_cases i <;> rfl)).trans
              (hD (fin6Env false false true true true false) (by decide) (by decide)).2,
            (congrArg βFn (funext fun i => by fin_cases i <;> rfl)).trans
              (hO (fin6Env false true true true true false) (by decide))⟩
          ⟨fin6Env false true false true true false,
            (congrArg βFn (funext fun i => by fin_cases i <;> rfl)).trans
              (hD (fin6Env false true false true true false) (by decide) (by decide)).2,
            (congrArg βFn (funext fun i => by fin_cases i <;> rfl)).trans
              (hO (fin6Env false true true true true false) (by decide))⟩
          (hO (fin6Env false true true true true false) (by decide))
          (hO (fin6Env false true true true false true) (by decide))
          (hO (fin6Env false true true false true true) (by decide))
          (hD (fin6Env false true true true false false) (by decide) (by decide)).2
          (hD (fin6Env false true true false true false) (by decide) (by decide)).2
          (hD (fin6Env false true true false false true) (by decide) (by decide)).2
      have hple := T.posCount_le_size; omega
    · by_cases hp : T.varCount 1 ≤ 1
      · -- Restrict `q := true` (`2 := true`) -> yields `J_5` with `varCount 1 ≤ 1` -> `size ≥ 13`.
        have hnc : ¬ IsConstant (fnRestrict (singleAssign (2 : Fin 6) true) j6) := by
          rintro ⟨b, hb⟩
          have h0 := hb (fin6Env false false false false false false)
          have h1 := hb (fin6Env true true false false false false)
          simp [fnRestrict, j6, maj3Val, applyAssign, singleAssign, fin6Env] at h0 h1; simp_all
        obtain ⟨T', hres, hT'⟩ := restrict_eq_inr_of_not_const (singleAssign (2 : Fin 6) true) T hT hnc
        let π : Fin 6 → Fin 5 := fun i =>
          if i = 0 then 0 else if i = 1 then 1 else if i = 3 then 2 else if i = 4 then 3 else 4
        let T5 := T'.mapVars π (fun _ => false)
        have hT5 : T5.eval = j5 := funext fun env => by
          have hq0 : T'.varCount 2 = 0 := Formula.varCount_restrict_eq_zero_of_some _ 2 true rfl T T' hres
          have hstep : T5.eval env = T'.eval (fun i => env (π i)) := by simp [T5, Formula.eval_mapVars]
          rw [hstep, hT']
          simp only [fnRestrict, j6, j5, maj3Val, applyAssign, singleAssign, π]
          simp
        have hvc1 : T5.varCount 1 ≤ T'.varCount 1 := by
          have aux : ∀ S : Formula (Fin 6), S.varCount 2 = 0 →
              (S.mapVars π (fun _ => false)).varCount 1 = S.varCount 1 := by
            intro S h2; induction S with
            | lit v pol => fin_cases v <;> simp [Formula.mapVars, Formula.varCount, π] at h2 ⊢
            | node op l r ihl ihr =>
              simp only [Formula.varCount] at h2
              simp [Formula.mapVars, Formula.varCount, ihl (by omega), ihr (by omega)]
          have hq0 : T'.varCount 2 = 0 := Formula.varCount_restrict_eq_zero_of_some _ 2 true rfl T T' hres
          rw [aux T' hq0]; exact Nat.le_refl _
        have hvc1' := Formula.varCount_restrict_le (singleAssign (2 : Fin 6) true) 1 T T' hres
        have h13 := j5_posCount_ge_13_of_var1_le_one T5 hT5 (by omega)
        have hsz1 := T5.posCount_le_size
        have hsz2 : T5.size = T'.size := Formula.size_mapVars _ _ T'
        have hsz3 := Formula.size_restrict_le (singleAssign (2 : Fin 6) true) T T' hres
        omega
      · by_cases hq : T.varCount 2 ≤ 1
        · -- Restrict `p := true` (`1 := true`) -> yields `J_5` with `varCount 1 ≤ 1` -> `size ≥ 13`.
          have hnc : ¬ IsConstant (fnRestrict (singleAssign (1 : Fin 6) true) j6) := by
            rintro ⟨b, hb⟩
            have h0 := hb (fin6Env false false false false false false)
            have h1 := hb (fin6Env true false true false false false)
            simp [fnRestrict, j6, maj3Val, applyAssign, singleAssign, fin6Env] at h0 h1; simp_all
          obtain ⟨T', hres, hT'⟩ := restrict_eq_inr_of_not_const (singleAssign (1 : Fin 6) true) T hT hnc
          let π : Fin 6 → Fin 5 := fun i =>
            if i = 0 then 0 else if i = 2 then 1 else if i = 3 then 2 else if i = 4 then 3 else 4
          let T5 := T'.mapVars π (fun _ => false)
          have hT5 : T5.eval = j5 := funext fun env => by
            have hstep : T5.eval env = T'.eval (fun i => env (π i)) := by simp [T5, Formula.eval_mapVars]
            rw [hstep, hT']
            simp only [fnRestrict, j6, j5, maj3Val, applyAssign, singleAssign, π]
            simp
          have hvc1 : T5.varCount 1 ≤ T'.varCount 2 := by
            have aux : ∀ S : Formula (Fin 6), S.varCount 1 = 0 →
                (S.mapVars π (fun _ => false)).varCount 1 = S.varCount 2 := by
              intro S h1; induction S with
              | lit v pol => fin_cases v <;> simp [Formula.mapVars, Formula.varCount, π] at h1 ⊢
              | node op l r ihl ihr =>
                simp only [Formula.varCount] at h1
                simp [Formula.mapVars, Formula.varCount, ihl (by omega), ihr (by omega)]
            have hp0 : T'.varCount 1 = 0 := Formula.varCount_restrict_eq_zero_of_some _ 1 true rfl T T' hres
            rw [aux T' hp0]; exact Nat.le_refl _
          have hvc2' := Formula.varCount_restrict_le (singleAssign (1 : Fin 6) true) 2 T T' hres
          have h13 := j5_posCount_ge_13_of_var1_le_one T5 hT5 (by omega)
          have hsz1 := T5.posCount_le_size
          have hsz2 : T5.size = T'.size := Formula.size_mapVars _ _ T'
          have hsz3 := Formula.size_restrict_le (singleAssign (1 : Fin 6) true) T T' hres
          omega
        · have hZ : 5 ≤ T.varCountSum [(3 : Fin 6), 4, 5] := by
            have hproj : formulaSize maj3 ≤ T.varCountSum [(3 : Fin 6), 4, 5] := by
              refine varCountSum_ge_of_projection T hT [(3 : Fin 6), 4, 5] (by decide)
                (fun p => if p = 0 then some true else if p.val < 3 then some false else none) ?_
                (fun p => if p = 3 then 0 else if p = 4 then 1 else 2) maj3_not_const ?_
              · intro x hx; fin_cases x <;> simp at hx ⊢
              · intro env; simp [j6, maj3, maj3Val, applyAssign]
            rw [maj3_formula_size] at hproj; exact hproj
          have htot := Formula.varCountSum_finRange T
          simp [Formula.varCountSum, List.finRange] at htot hZ
          omega

/-- Exact monotone formula size `L_m(J_6) = 11` (matches `L(J_6) = 11`). -/
theorem j6_monoFormulaSize : monoFormulaSize j6 = 11 := by
  apply Nat.le_antisymm
  · exact monoFormulaSize_le j6MonoFormula rfl eval_j6MonoFormula
  · have h := formulaSize_le_monoFormulaSize ⟨j6MonoFormula, rfl, eval_j6MonoFormula⟩
    rw [j6_formula_size] at h; exact h

/-! ## Part 3: Exact Non-Monotone Depth `d(J_6) = 4` (16-Leaf, 1-Negation Witness) -/

/-- Explicit 16-leaf, depth-4, 1-negation De Morgan formula for `J_6`:
    `((((a ∧ z₁) ∨ (p ∧ q)) ∧ ((a ∨ z₁) ∧ (z₂ ∨ z₃))) ∨ (((a ∧ z₂) ∨ (p ∧ q)) ∧ ((a ∨ z₂) ∧ (¬z₂ ∨ z₃))))`. -/
def j6Depth4Formula : Formula (Fin 6) :=
  .node .or
    (.node .and
      (.node .or (.node .and (.lit 0 true) (.lit 3 true)) (.node .and (.lit 1 true) (.lit 2 true)))
      (.node .and (.node .or (.lit 0 true) (.lit 3 true)) (.node .or (.lit 4 true) (.lit 5 true))))
    (.node .and
      (.node .or (.node .and (.lit 0 true) (.lit 4 true)) (.node .and (.lit 1 true) (.lit 2 true)))
      (.node .and (.node .or (.lit 0 true) (.lit 4 true)) (.node .or (.lit 4 false) (.lit 5 true))))

theorem j6Depth4Formula_size : j6Depth4Formula.size = 16 := rfl
theorem j6Depth4Formula_depth : j6Depth4Formula.depth = 4 := rfl
theorem j6Depth4Formula_negCount : j6Depth4Formula.negCount = 1 := rfl

theorem eval_j6Depth4Formula : j6Depth4Formula.eval = j6 := by
  funext env
  simp only [j6Depth4Formula, Formula.eval, GateOp.eval, Formula.evalLit, j6, maj3Val]
  cases env 0 <;> cases env 1 <;> cases env 2 <;> cases env 3 <;> cases env 4 <;> cases env 5 <;> rfl

theorem j6_dual_eq_j6d : fnDual j6 = j6d := by
  funext env
  simp only [fnDual, j6, j6d, maj3Val]
  cases env 0 <;> cases env 1 <;> cases env 2 <;> cases env 3 <;> cases env 4 <;> cases env 5 <;> rfl

/-- Exact non-monotone De Morgan formula depth `d(J_6) = 4`. -/
theorem j6_formula_depth : formulaDepth j6 = 4 := by
  apply Nat.le_antisymm
  · exact formulaDepth_le j6Depth4Formula eval_j6Depth4Formula
  · have h := formulaSize_le_two_pow_depth (hasFormula_fin (by omega) j6)
    rw [j6_formula_size] at h
    exact Classical.byContradiction fun hlt => by
      have hd : formulaDepth j6 ≤ 3 := by omega
      have hpow : 2 ^ formulaDepth j6 ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) hd
      omega

/-- Exact non-monotone De Morgan formula depth `d(J_6^d) = 4` (by duality). -/
theorem j6d_formula_depth : formulaDepth j6d = 4 := by
  apply Nat.le_antisymm
  · have hev : j6Depth4Formula.dual.eval = j6d := funext fun env => by
      rw [Formula.eval_dual, eval_j6Depth4Formula]
      exact congrFun j6_dual_eq_j6d env
    have hle := formulaDepth_le j6Depth4Formula.dual hev
    simpa [Formula.depth_dual, j6Depth4Formula_depth] using hle
  · rcases exists_min_depth_formula (hasFormula_fin (by omega) j6d) with ⟨T, hT, hd⟩
    have hev : T.dual.eval = j6 := funext fun env => by
      rw [Formula.eval_dual, hT]
      have := congrFun j6_dual_eq_j6d (fun v => !(env v))
      simp only [fnDual, Bool.not_not] at this
      rw [← this]; simp
    have hle := formulaDepth_le T.dual hev
    rw [Formula.depth_dual, hd, j6_formula_depth] at hle
    exact hle

/-! ## Part 4: Exact Monotone Depth `d_m(J_6) = 5` & Minimal-Arity Negation–Depth Separation -/

/-! ### 4A. Pure Cherry-Parity Exclusion Lemmas for Monotone Depth-3 Subformulas -/

private theorem mono_d3_extract_mixed_cherry (S : Formula (Fin 6))
    (hm : S.isMonotone = true) (hd : S.depth ≤ 3)
    (h0 : 1 ≤ S.varCount 0) (h1 : 1 ≤ S.varCount 1) (h2 : 1 ≤ S.varCount 2)
    (hZ : 5 ≤ S.varCountSum [(3 : Fin 6), 4, 5]) :
    S.varCount 0 = 1 ∧ S.varCount 1 = 1 ∧ S.varCount 2 = 1 ∧
    S.varCountSum [(3 : Fin 6), 4, 5] = 5 ∧
    ∃ cop u z, u ∈ [(0 : Fin 6), 1, 2] ∧ z ∈ [(3 : Fin 6), 4, 5] ∧
      ContainsCherry cop u z true true S := by
  have htot := Formula.varCountSum_finRange S
  have hsz_le : S.size ≤ 8 := by
    have h1' := S.size_le_two_pow_depth
    have h2' : 2 ^ S.depth ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) hd
    omega
  simp [Formula.varCountSum, List.finRange] at htot hZ
  have hsz8 : S.size = 8 := by omega
  have hZ5 : S.varCountSum [(3 : Fin 6), 4, 5] = 5 := by simp [Formula.varCountSum]; omega
  obtain ⟨cop, z, u, pz, pu, hz, hu_not, hc⟩ :=
    exists_mixed_cherry_of_depth3_odd [(3 : Fin 6), 4, 5] (by decide) S hd hsz8 (by omega)
  have ⟨hpz, hpu⟩ := containsCherry_pol_true_of_isMonotone cop z u pz pu S hm hc
  subst hpz; subst hpu
  have hu_mem : u ∈ [(0 : Fin 6), 1, 2] := by
    fin_cases u <;> simp at hu_not ⊢
  have hc_swap : ContainsCherry cop u z true true S := by
    have aux : ∀ T : Formula (Fin 6), ContainsCherry cop z u true true T →
        ContainsCherry cop u z true true T := by
      intro T; induction T with
      | lit _ _ => intro h; exact False.elim h
      | node op l r ihl ihr =>
        intro h; rcases h with ⟨rfl, h1 | h2⟩ | hl | hr
        · exact Or.inl ⟨rfl, Or.inr h1⟩
        · exact Or.inl ⟨rfl, Or.inl h2⟩
        · exact Or.inr (Or.inl (ihl hl))
        · exact Or.inr (Or.inr (ihr hr))
    exact aux S hc
  exact ⟨by omega, by omega, by omega, hZ5, cop, u, z, hu_mem, hz, hc_swap⟩

/-- Helper: if `S` restricts under fixed `(a, p, q)` to `MAJ_3(Z)`, then `S.varCountSum [3,4,5] ≥ 5`,
    and furthermore no cherry killing a `Z`-leaf under that assignment can exist in `S`. -/
private theorem mono_d3_maj3_slice_contradiction (S : Formula (Fin 6))
    (ba bp bq : Bool)
    (hZ5 : S.varCountSum [(3 : Fin 6), 4, 5] = 5)
    (hslice : ∀ z1 z2 z3 : Bool, S.eval (fin6Env ba bp bq z1 z2 z3) = maj3Val z1 z2 z3)
    (cop : GateOp) (u z : Fin 6) (hz : z ∈ [(3 : Fin 6), 4, 5])
    (hu_val : (if u = 0 then ba else if u = 1 then bp else bq) = cop.absorb)
    (hu_mem : u ∈ [(0 : Fin 6), 1, 2])
    (hc : ContainsCherry cop u z true true S) : False := by
  let assign : Fin 6 → Option Bool :=
    fun i => if i = 0 then some ba else if i = 1 then some bp else if i = 2 then some bq else none
  have hc_rev : ContainsCherry cop z u true true S := by
    have aux : ∀ T : Formula (Fin 6), ContainsCherry cop u z true true T →
        ContainsCherry cop z u true true T := by
      intro T; induction T with
      | lit _ _ => intro h; exact False.elim h
      | node op l r ihl ihr =>
        intro h; rcases h with ⟨rfl, h1 | h2⟩ | hl | hr
        · exact Or.inl ⟨rfl, Or.inr h1⟩
        · exact Or.inl ⟨rfl, Or.inl h2⟩
        · exact Or.inr (Or.inl (ihl hl))
        · exact Or.inr (Or.inr (ihr hr))
    exact aux S hc
  have hu_assign : assign u = some cop.absorb := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_mem
    rcases hu_mem with rfl | rfl | rfl <;> simp [assign] at hu_val ⊢ <;> exact hu_val
  have hkills : KillsPositiveIn [(3 : Fin 6), 4, 5] assign S :=
    containsCherry_implies_kills [(3 : Fin 6), 4, 5] (by decide) assign cop z u true true hz
      cop.absorb hu_assign rfl S hc_rev
  have hnc : ¬ IsConstant (fnRestrict assign S.eval) := by
    rintro ⟨b, hb⟩
    have h0 := hb (fin6Env false false false false false false)
    have h1 := hb (fin6Env false false false true true true)
    have heq0 : applyAssign assign (fin6Env false false false false false false) =
        fin6Env ba bp bq false false false := funext fun i => by fin_cases i <;> rfl
    have heq1 : applyAssign assign (fin6Env false false false true true true) =
        fin6Env ba bp bq true true true := funext fun i => by fin_cases i <;> rfl
    simp only [fnRestrict, heq0, heq1, hslice, maj3Val] at h0 h1; simp_all
  obtain ⟨S', hres, hS'⟩ := restrict_eq_inr_of_not_const assign S rfl hnc
  have hlt := varCountSum_restrict_lt_of_kills [(3 : Fin 6), 4, 5] assign S S' hres hkills
  have hge : 5 ≤ S'.varCountSum [(3 : Fin 6), 4, 5] := by
    have hproj : formulaSize maj3 ≤ S'.varCountSum [(3 : Fin 6), 4, 5] := by
      refine varCountSum_ge_of_projection S' hS' [(3 : Fin 6), 4, 5] (by decide)
        (fun i => if i.val < 3 then some false else none) ?_
        (fun i => if i = 3 then 0 else if i = 4 then 1 else 2) maj3_not_const ?_
      · intro x hx; fin_cases x <;> simp at hx ⊢
      · intro env
        simp only [fnRestrict]
        have heq : applyAssign assign (applyAssign (fun i => if i.val < 3 then some false else none)
            (fun x => env (if x = 3 then 0 else if x = 4 then 1 else 2))) =
            fin6Env ba bp bq (env 0) (env 1) (env 2) := funext fun i => by fin_cases i <;> rfl
        rw [heq, hslice]; rfl
    rw [maj3_formula_size] at hproj; exact hproj
  omega

/-- Helper: if monotone `S ≤ F` covers all 3 weight-2 `Z`-minterms at fixed `(ba, bp, bq)` while
    `F(ba, bp, bq, Z) = MAJ_3(Z)`, then `S(ba, bp, bq, Z) = MAJ_3(Z)` on all 8 `Z`-inputs. -/
private theorem mono_slice_eq_maj3 (S : Formula (Fin 6)) (hm : S.isMonotone = true)
    (ba bp bq : Bool)
    (h110 : S.eval (fin6Env ba bp bq true true false) = true)
    (h101 : S.eval (fin6Env ba bp bq true false true) = true)
    (h011 : S.eval (fin6Env ba bp bq false true true) = true)
    (h100 : S.eval (fin6Env ba bp bq true false false) = false)
    (h010 : S.eval (fin6Env ba bp bq false true false) = false)
    (h001 : S.eval (fin6Env ba bp bq false false true) = false) :
    ∀ z1 z2 z3 : Bool, S.eval (fin6Env ba bp bq z1 z2 z3) = maj3Val z1 z2 z3 := by
  intro z1 z2 z3
  cases z1 <;> cases z2 <;> cases z3
  · cases h : S.eval (fin6Env ba bp bq false false false)
    · rfl
    · have := Formula.eval_mono_of_isMonotone S hm (env₂ := fin6Env ba bp bq true false false)
        (fun v hv => by fin_cases v <;> simp [fin6Env] at hv ⊢ <;> exact hv) h
      rw [h100] at this; cases this
  · exact h001
  · exact h010
  · exact h011
  · exact h100
  · exact h101
  · exact h110
  · exact Formula.eval_mono_of_isMonotone S hm (env₂ := fin6Env ba bp bq true true true)
      (fun v hv => by fin_cases v <;> simp [fin6Env] at hv ⊢ <;> exact hv) h110

/-- **Pure Cherry-Parity Lemma (`j6_mono_d3_rowA_exclusive`)**:
    No monotone depth-3 `S ≤ J_6` can cover all 3 of `R_a = {az₁z₂, az₁z₃, az₂z₃}`
    AND cover `apq` or any minterm of `R_pq`. -/
theorem j6_mono_d3_rowA_exclusive (S : Formula (Fin 6))
    (hm : S.isMonotone = true) (hd : S.depth ≤ 3)
    (hle : ∀ env, S.eval env = true → j6 env = true)
    (ha12 : S.eval (fin6Env true false false true true false) = true)
    (ha13 : S.eval (fin6Env true false false true false true) = true)
    (ha23 : S.eval (fin6Env true false false false true true) = true)
    (hextra : S.eval (fin6Env true true true false false false) = true ∨
              S.eval (fin6Env false true true true true true) = true) : False := by
  have hzero : ∀ env, j6 env = false → S.eval env = false := by
    intro env hj; cases hs : S.eval env
    · rfl
    · have := hle env hs; rw [hj] at this; cases this
  have hslice : ∀ z1 z2 z3, S.eval (fin6Env true false false z1 z2 z3) = maj3Val z1 z2 z3 :=
    mono_slice_eq_maj3 S hm true false false ha12 ha13 ha23
      (hzero _ (by decide)) (hzero _ (by decide)) (hzero _ (by decide))
  have hZ : 5 ≤ S.varCountSum [(3 : Fin 6), 4, 5] := by
    have hproj : formulaSize maj3 ≤ S.varCountSum [(3 : Fin 6), 4, 5] := by
      refine varCountSum_ge_of_projection S rfl [(3 : Fin 6), 4, 5] (by decide)
        (fun i => if i = 0 then some true else if i.val < 3 then some false else none) ?_
        (fun i => if i = 3 then 0 else if i = 4 then 1 else 2) maj3_not_const ?_
      · intro x hx; fin_cases x <;> simp at hx ⊢
      · intro env
        have heq : applyAssign (fun i => if i = 0 then some true else if i.val < 3 then some false else none)
            (fun x => env (if x = 3 then 0 else if x = 4 then 1 else 2)) =
            fin6Env true false false (env 0) (env 1) (env 2) := funext fun i => by fin_cases i <;> rfl
        rw [heq, hslice]; rfl
    rw [maj3_formula_size] at hproj; exact hproj
  have h0 : 1 ≤ S.varCount 0 :=
    varCount_pos_of_dependsOn ⟨fin6Env false false false true true false, by
      have hz := hzero (fin6Env false false false true true false) (by decide)
      have hne : S.eval (updateEnv (fin6Env false false false true true false) 0 false) = false := by
        have heq : updateEnv (fin6Env false false false true true false) 0 false =
            fin6Env false false false true true false := funext fun i => by fin_cases i <;> rfl
        rw [heq]; exact hz
      have h1 : S.eval (updateEnv (fin6Env false false false true true false) 0 true) = true := by
        have heq : updateEnv (fin6Env false false false true true false) 0 true =
            fin6Env true false false true true false := funext fun i => by fin_cases i <;> rfl
        rw [heq]; exact ha12
      rw [hne, h1]; decide⟩ S rfl
  have h1 : 1 ≤ S.varCount 1 := by
    rcases hextra with hapq | hpq
    · refine varCount_pos_of_dependsOn ⟨fin6Env true false true false false false, ?_⟩ S rfl
      have h0' : S.eval (updateEnv (fin6Env true false true false false false) 1 false) = false := by
        have heq : updateEnv (fin6Env true false true false false false) 1 false =
            fin6Env true false true false false false := funext fun i => by fin_cases i <;> rfl
        rw [heq]; exact hzero _ (by decide)
      have h1' : S.eval (updateEnv (fin6Env true false true false false false) 1 true) = true := by
        have heq : updateEnv (fin6Env true false true false false false) 1 true =
            fin6Env true true true false false false := funext fun i => by fin_cases i <;> rfl
        rw [heq]; exact hapq
      rw [h0', h1']; decide
    · refine varCount_pos_of_dependsOn ⟨fin6Env false false true true true true, ?_⟩ S rfl
      have h0' : S.eval (updateEnv (fin6Env false false true true true true) 1 false) = false := by
        have heq : updateEnv (fin6Env false false true true true true) 1 false =
            fin6Env false false true true true true := funext fun i => by fin_cases i <;> rfl
        rw [heq]; exact hzero _ (by decide)
      have h1' : S.eval (updateEnv (fin6Env false false true true true true) 1 true) = true := by
        have heq : updateEnv (fin6Env false false true true true true) 1 true =
            fin6Env false true true true true true := funext fun i => by fin_cases i <;> rfl
        rw [heq]; exact hpq
      rw [h0', h1']; decide
  have h2 : 1 ≤ S.varCount 2 := by
    rcases hextra with hapq | hpq
    · refine varCount_pos_of_dependsOn ⟨fin6Env true true false false false false, ?_⟩ S rfl
      have h0' : S.eval (updateEnv (fin6Env true true false false false false) 2 false) = false := by
        have heq : updateEnv (fin6Env true true false false false false) 2 false =
            fin6Env true true false false false false := funext fun i => by fin_cases i <;> rfl
        rw [heq]; exact hzero _ (by decide)
      have h1' : S.eval (updateEnv (fin6Env true true false false false false) 2 true) = true := by
        have heq : updateEnv (fin6Env true true false false false false) 2 true =
            fin6Env true true true false false false := funext fun i => by fin_cases i <;> rfl
        rw [heq]; exact hapq
      rw [h0', h1']; decide
    · refine varCount_pos_of_dependsOn ⟨fin6Env false true false true true true, ?_⟩ S rfl
      have h0' : S.eval (updateEnv (fin6Env false true false true true true) 2 false) = false := by
        have heq : updateEnv (fin6Env false true false true true true) 2 false =
            fin6Env false true false true true true := funext fun i => by fin_cases i <;> rfl
        rw [heq]; exact hzero _ (by decide)
      have h1' : S.eval (updateEnv (fin6Env false true false true true true) 2 true) = true := by
        have heq : updateEnv (fin6Env false true false true true true) 2 true =
            fin6Env false true true true true true := funext fun i => by fin_cases i <;> rfl
        rw [heq]; exact hpq
      rw [h0', h1']; decide
  obtain ⟨hc0, _, _, hZ5, cop, u, z, hu_mem, hz_mem, hc⟩ :=
    mono_d3_extract_mixed_cherry S hm hd h0 h1 h2 hZ
  have hslice_p1 : ∀ z1 z2 z3, S.eval (fin6Env true true false z1 z2 z3) = maj3Val z1 z2 z3 :=
    mono_slice_eq_maj3 S hm true true false
      (Formula.eval_mono_of_isMonotone S hm (fun v hv => by fin_cases v <;> simp [fin6Env] at hv ⊢ <;> exact hv) ha12)
      (Formula.eval_mono_of_isMonotone S hm (fun v hv => by fin_cases v <;> simp [fin6Env] at hv ⊢ <;> exact hv) ha13)
      (Formula.eval_mono_of_isMonotone S hm (fun v hv => by fin_cases v <;> simp [fin6Env] at hv ⊢ <;> exact hv) ha23)
      (hzero _ (by decide)) (hzero _ (by decide)) (hzero _ (by decide))
  have hslice_q1 : ∀ z1 z2 z3, S.eval (fin6Env true false true z1 z2 z3) = maj3Val z1 z2 z3 :=
    mono_slice_eq_maj3 S hm true false true
      (Formula.eval_mono_of_isMonotone S hm (fun v hv => by fin_cases v <;> simp [fin6Env] at hv ⊢ <;> exact hv) ha12)
      (Formula.eval_mono_of_isMonotone S hm (fun v hv => by fin_cases v <;> simp [fin6Env] at hv ⊢ <;> exact hv) ha13)
      (Formula.eval_mono_of_isMonotone S hm (fun v hv => by fin_cases v <;> simp [fin6Env] at hv ⊢ <;> exact hv) ha23)
      (hzero _ (by decide)) (hzero _ (by decide)) (hzero _ (by decide))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_mem hz_mem
  cases cop
  · -- `cop = .and` (`absorb = false`):
    rcases hu_mem with rfl | rfl | rfl
    · -- Cherry `a ∧ z`: since `c(a) = 1`, at the `R_a`-minterm with `z = false`, `S` is indep of `a`!
      rcases hz_mem with rfl | rfl | rfl
      · have hind := eval_indep_of_unique_in_cherry .and 0 3 true true (by decide) S hc0 hc
          (fin6Env false false false false true true) rfl
        have h0' : S.eval (fin6Env false false false false true true) = false := hzero _ (by decide)
        have heq0 : updateEnv (fin6Env false false false false true true) 0 false =
            fin6Env false false false false true true := funext fun i => by fin_cases i <;> rfl
        have heq1 : updateEnv (fin6Env false false false false true true) 0 true =
            fin6Env true false false false true true := funext fun i => by fin_cases i <;> rfl
        rw [heq0, heq1, h0', ha23] at hind; cases hind
      · have hind := eval_indep_of_unique_in_cherry .and 0 4 true true (by decide) S hc0 hc
          (fin6Env false false false true false true) rfl
        have h0' : S.eval (fin6Env false false false true false true) = false := hzero _ (by decide)
        have heq0 : updateEnv (fin6Env false false false true false true) 0 false =
            fin6Env false false false true false true := funext fun i => by fin_cases i <;> rfl
        have heq1 : updateEnv (fin6Env false false false true false true) 0 true =
            fin6Env true false false true false true := funext fun i => by fin_cases i <;> rfl
        rw [heq0, heq1, h0', ha13] at hind; cases hind
      · have hind := eval_indep_of_unique_in_cherry .and 0 5 true true (by decide) S hc0 hc
          (fin6Env false false false true true false) rfl
        have h0' : S.eval (fin6Env false false false true true false) = false := hzero _ (by decide)
        have heq0 : updateEnv (fin6Env false false false true true false) 0 false =
            fin6Env false false false true true false := funext fun i => by fin_cases i <;> rfl
        have heq1 : updateEnv (fin6Env false false false true true false) 0 true =
            fin6Env true false false true true false := funext fun i => by fin_cases i <;> rfl
        rw [heq0, heq1, h0', ha12] at hind; cases hind
    · exact mono_d3_maj3_slice_contradiction S true false false hZ5 hslice .and 1 z
        (by rcases hz_mem with rfl | rfl | rfl <;> simp) rfl (by decide) hc
    · exact mono_d3_maj3_slice_contradiction S true false false hZ5 hslice .and 2 z
        (by rcases hz_mem with rfl | rfl | rfl <;> simp) rfl (by decide) hc
  · -- `cop = .or` (`absorb = true`):
    rcases hu_mem with rfl | rfl | rfl
    · exact mono_d3_maj3_slice_contradiction S true false false hZ5 hslice .or 0 z
        (by rcases hz_mem with rfl | rfl | rfl <;> simp) rfl (by decide) hc
    · exact mono_d3_maj3_slice_contradiction S true true false hZ5 hslice_p1 .or 1 z
        (by rcases hz_mem with rfl | rfl | rfl <;> simp) rfl (by decide) hc
    · exact mono_d3_maj3_slice_contradiction S true false true hZ5 hslice_q1 .or 2 z
        (by rcases hz_mem with rfl | rfl | rfl <;> simp) rfl (by decide) hc

/-- **Pure Cherry-Parity Lemma (`j6_mono_d3_rowPQ_exclusive`)**:
    No monotone depth-3 `S ≤ J_6` can cover all 3 of `R_pq = {pqz₁z₂, pqz₁z₃, pqz₂z₃}`
    AND cover `apq` or any minterm of `R_a`. -/
theorem j6_mono_d3_rowPQ_exclusive (S : Formula (Fin 6))
    (hm : S.isMonotone = true) (hd : S.depth ≤ 3)
    (hle : ∀ env, S.eval env = true → j6 env = true)
    (hp12 : S.eval (fin6Env false true true true true false) = true)
    (hp13 : S.eval (fin6Env false true true true false true) = true)
    (hp23 : S.eval (fin6Env false true true false true true) = true)
    (hextra : S.eval (fin6Env true true true false false false) = true ∨
              S.eval (fin6Env true false false true true true) = true) : False := by
  have hzero : ∀ env, j6 env = false → S.eval env = false := by
    intro env hj; cases hs : S.eval env
    · rfl
    · have := hle env hs; rw [hj] at this; cases this
  have hslice : ∀ z1 z2 z3, S.eval (fin6Env false true true z1 z2 z3) = maj3Val z1 z2 z3 :=
    mono_slice_eq_maj3 S hm false true true hp12 hp13 hp23
      (hzero _ (by decide)) (hzero _ (by decide)) (hzero _ (by decide))
  have hZ : 5 ≤ S.varCountSum [(3 : Fin 6), 4, 5] := by
    have hproj : formulaSize maj3 ≤ S.varCountSum [(3 : Fin 6), 4, 5] := by
      refine varCountSum_ge_of_projection S rfl [(3 : Fin 6), 4, 5] (by decide)
        (fun i => if i = 0 then some false else if i.val < 3 then some true else none) ?_
        (fun i => if i = 3 then 0 else if i = 4 then 1 else 2) maj3_not_const ?_
      · intro x hx; fin_cases x <;> simp at hx ⊢
      · intro env
        have heq : applyAssign (fun i => if i = 0 then some false else if i.val < 3 then some true else none)
            (fun x => env (if x = 3 then 0 else if x = 4 then 1 else 2)) =
            fin6Env false true true (env 0) (env 1) (env 2) := funext fun i => by fin_cases i <;> rfl
        rw [heq, hslice]; rfl
    rw [maj3_formula_size] at hproj; exact hproj
  have h0 : 1 ≤ S.varCount 0 := by
    rcases hextra with hapq | ha
    · refine varCount_pos_of_dependsOn ⟨fin6Env false true true false false false, ?_⟩ S rfl
      have h0' : S.eval (updateEnv (fin6Env false true true false false false) 0 false) = false := by
        have heq : updateEnv (fin6Env false true true false false false) 0 false =
            fin6Env false true true false false false := funext fun i => by fin_cases i <;> rfl
        rw [heq]; exact hzero _ (by decide)
      have h1' : S.eval (updateEnv (fin6Env false true true false false false) 0 true) = true := by
        have heq : updateEnv (fin6Env false true true false false false) 0 true =
            fin6Env true true true false false false := funext fun i => by fin_cases i <;> rfl
        rw [heq]; exact hapq
      rw [h0', h1']; decide
    · refine varCount_pos_of_dependsOn ⟨fin6Env false false false true true true, ?_⟩ S rfl
      have h0' : S.eval (updateEnv (fin6Env false false false true true true) 0 false) = false := by
        have heq : updateEnv (fin6Env false false false true true true) 0 false =
            fin6Env false false false true true true := funext fun i => by fin_cases i <;> rfl
        rw [heq]; exact hzero _ (by decide)
      have h1' : S.eval (updateEnv (fin6Env false false false true true true) 0 true) = true := by
        have heq : updateEnv (fin6Env false false false true true true) 0 true =
            fin6Env true false false true true true := funext fun i => by fin_cases i <;> rfl
        rw [heq]; exact ha
      rw [h0', h1']; decide
  have h1 : 1 ≤ S.varCount 1 :=
    varCount_pos_of_dependsOn ⟨fin6Env false false true true true false, by
      have h0' : S.eval (updateEnv (fin6Env false false true true true false) 1 false) = false := by
        have heq : updateEnv (fin6Env false false true true true false) 1 false =
            fin6Env false false true true true false := funext fun i => by fin_cases i <;> rfl
        rw [heq]; exact hzero _ (by decide)
      have h1' : S.eval (updateEnv (fin6Env false false true true true false) 1 true) = true := by
        have heq : updateEnv (fin6Env false false true true true false) 1 true =
            fin6Env false true true true true false := funext fun i => by fin_cases i <;> rfl
        rw [heq]; exact hp12
      rw [h0', h1']; decide⟩ S rfl
  have h2 : 1 ≤ S.varCount 2 :=
    varCount_pos_of_dependsOn ⟨fin6Env false true false true true false, by
      have h0' : S.eval (updateEnv (fin6Env false true false true true false) 2 false) = false := by
        have heq : updateEnv (fin6Env false true false true true false) 2 false =
            fin6Env false true false true true false := funext fun i => by fin_cases i <;> rfl
        rw [heq]; exact hzero _ (by decide)
      have h1' : S.eval (updateEnv (fin6Env false true false true true false) 2 true) = true := by
        have heq : updateEnv (fin6Env false true false true true false) 2 true =
            fin6Env false true true true true false := funext fun i => by fin_cases i <;> rfl
        rw [heq]; exact hp12
      rw [h0', h1']; decide⟩ S rfl
  obtain ⟨hc0, hc1, hc2, hZ5, cop, u, z, hu_mem, hz_mem, hc⟩ :=
    mono_d3_extract_mixed_cherry S hm hd h0 h1 h2 hZ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_mem hz_mem
  cases cop
  · -- `cop = .and` (`absorb = false`):
    rcases hu_mem with rfl | rfl | rfl
    · exact mono_d3_maj3_slice_contradiction S false true true hZ5 hslice .and 0 z
        (by rcases hz_mem with rfl | rfl | rfl <;> simp) rfl (by decide) hc
    · -- Cherry `p ∧ z` (`c(p) = 1`): at `R_pq` minterm with `z = false`, `S` is indep of `p`!
      rcases hz_mem with rfl | rfl | rfl
      · have hind := eval_indep_of_unique_in_cherry .and 1 3 true true (by decide) S hc1 hc
          (fin6Env false false true false true true) rfl
        have h0' : S.eval (fin6Env false false true false true true) = false := hzero _ (by decide)
        have heq0 : updateEnv (fin6Env false false true false true true) 1 false =
            fin6Env false false true false true true := funext fun i => by fin_cases i <;> rfl
        have heq1 : updateEnv (fin6Env false false true false true true) 1 true =
            fin6Env false true true false true true := funext fun i => by fin_cases i <;> rfl
        rw [heq0, heq1, h0', hp23] at hind; cases hind
      · have hind := eval_indep_of_unique_in_cherry .and 1 4 true true (by decide) S hc1 hc
          (fin6Env false false true true false true) rfl
        have h0' : S.eval (fin6Env false false true true false true) = false := hzero _ (by decide)
        have heq0 : updateEnv (fin6Env false false true true false true) 1 false =
            fin6Env false false true true false true := funext fun i => by fin_cases i <;> rfl
        have heq1 : updateEnv (fin6Env false false true true false true) 1 true =
            fin6Env false true true true false true := funext fun i => by fin_cases i <;> rfl
        rw [heq0, heq1, h0', hp13] at hind; cases hind
      · have hind := eval_indep_of_unique_in_cherry .and 1 5 true true (by decide) S hc1 hc
          (fin6Env false false true true true false) rfl
        have h0' : S.eval (fin6Env false false true true true false) = false := hzero _ (by decide)
        have heq0 : updateEnv (fin6Env false false true true true false) 1 false =
            fin6Env false false true true true false := funext fun i => by fin_cases i <;> rfl
        have heq1 : updateEnv (fin6Env false false true true true false) 1 true =
            fin6Env false true true true true false := funext fun i => by fin_cases i <;> rfl
        rw [heq0, heq1, h0', hp12] at hind; cases hind
    · -- Cherry `q ∧ z` (`c(q) = 1`): symmetric to `p ∧ z`.
      rcases hz_mem with rfl | rfl | rfl
      · have hind := eval_indep_of_unique_in_cherry .and 2 3 true true (by decide) S hc2 hc
          (fin6Env false true false false true true) rfl
        have h0' : S.eval (fin6Env false true false false true true) = false := hzero _ (by decide)
        have heq0 : updateEnv (fin6Env false true false false true true) 2 false =
            fin6Env false true false false true true := funext fun i => by fin_cases i <;> rfl
        have heq1 : updateEnv (fin6Env false true false false true true) 2 true =
            fin6Env false true true false true true := funext fun i => by fin_cases i <;> rfl
        rw [heq0, heq1, h0', hp23] at hind; cases hind
      · have hind := eval_indep_of_unique_in_cherry .and 2 4 true true (by decide) S hc2 hc
          (fin6Env false true false true false true) rfl
        have h0' : S.eval (fin6Env false true false true false true) = false := hzero _ (by decide)
        have heq0 : updateEnv (fin6Env false true false true false true) 2 false =
            fin6Env false true false true false true := funext fun i => by fin_cases i <;> rfl
        have heq1 : updateEnv (fin6Env false true false true false true) 2 true =
            fin6Env false true true true false true := funext fun i => by fin_cases i <;> rfl
        rw [heq0, heq1, h0', hp13] at hind; cases hind
      · have hind := eval_indep_of_unique_in_cherry .and 2 5 true true (by decide) S hc2 hc
          (fin6Env false true false true true false) rfl
        have h0' : S.eval (fin6Env false true false true true false) = false := hzero _ (by decide)
        have heq0 : updateEnv (fin6Env false true false true true false) 2 false =
            fin6Env false true false true true false := funext fun i => by fin_cases i <;> rfl
        have heq1 : updateEnv (fin6Env false true false true true false) 2 true =
            fin6Env false true true true true false := funext fun i => by fin_cases i <;> rfl
        rw [heq0, heq1, h0', hp12] at hind; cases hind
  · -- `cop = .or` (`absorb = true`):
    rcases hu_mem with rfl | rfl | rfl
    · -- Cherry `a ∨ z` (`c(a) = 1`): at `z = true`, `S` is indep of `a`!
      rcases hextra with hapq | ha
      · rcases hz_mem with rfl | rfl | rfl
        · have hind := eval_indep_of_unique_in_cherry .or 0 3 true true (by decide) S hc0 hc
            (fin6Env false true true true false false) rfl
          have h0' : S.eval (fin6Env false true true true false false) = false := hzero _ (by decide)
          have h1' : S.eval (fin6Env true true true true false false) = true :=
            Formula.eval_mono_of_isMonotone S hm (fun v hv => by fin_cases v <;> simp [fin6Env] at hv ⊢ <;> exact hv) hapq
          have heq0 : updateEnv (fin6Env false true true true false false) 0 false =
              fin6Env false true true true false false := funext fun i => by fin_cases i <;> rfl
          have heq1 : updateEnv (fin6Env false true true true false false) 0 true =
              fin6Env true true true true false false := funext fun i => by fin_cases i <;> rfl
          rw [heq0, heq1, h0', h1'] at hind; cases hind
        · have hind := eval_indep_of_unique_in_cherry .or 0 4 true true (by decide) S hc0 hc
            (fin6Env false true true false true false) rfl
          have h0' : S.eval (fin6Env false true true false true false) = false := hzero _ (by decide)
          have h1' : S.eval (fin6Env true true true false true false) = true :=
            Formula.eval_mono_of_isMonotone S hm (fun v hv => by fin_cases v <;> simp [fin6Env] at hv ⊢ <;> exact hv) hapq
          have heq0 : updateEnv (fin6Env false true true false true false) 0 false =
              fin6Env false true true false true false := funext fun i => by fin_cases i <;> rfl
          have heq1 : updateEnv (fin6Env false true true false true false) 0 true =
              fin6Env true true true false true false := funext fun i => by fin_cases i <;> rfl
          rw [heq0, heq1, h0', h1'] at hind; cases hind
        · have hind := eval_indep_of_unique_in_cherry .or 0 5 true true (by decide) S hc0 hc
            (fin6Env false true true false false true) rfl
          have h0' : S.eval (fin6Env false true true false false true) = false := hzero _ (by decide)
          have h1' : S.eval (fin6Env true true true false false true) = true :=
            Formula.eval_mono_of_isMonotone S hm (fun v hv => by fin_cases v <;> simp [fin6Env] at hv ⊢ <;> exact hv) hapq
          have heq0 : updateEnv (fin6Env false true true false false true) 0 false =
              fin6Env false true true false false true := funext fun i => by fin_cases i <;> rfl
          have heq1 : updateEnv (fin6Env false true true false false true) 0 true =
              fin6Env true true true false false true := funext fun i => by fin_cases i <;> rfl
          rw [heq0, heq1, h0', h1'] at hind; cases hind
      · have hz1 : (fin6Env false false false true true true) z = true := by
          rcases hz_mem with rfl | rfl | rfl <;> rfl
        have h0ne : (0 : Fin 6) ≠ z := by rcases hz_mem with rfl | rfl | rfl <;> decide
        have hind := eval_indep_of_unique_in_cherry .or 0 z true true h0ne S hc0 hc
          (fin6Env false false false true true true) hz1
        have h0' : S.eval (fin6Env false false false true true true) = false := hzero _ (by decide)
        have heq0 : updateEnv (fin6Env false false false true true true) 0 false =
            fin6Env false false false true true true := funext fun i => by fin_cases i <;> rfl
        have heq1 : updateEnv (fin6Env false false false true true true) 0 true =
            fin6Env true false false true true true := funext fun i => by fin_cases i <;> rfl
        rw [heq0, heq1, h0', ha] at hind; cases hind
    · exact mono_d3_maj3_slice_contradiction S false true true hZ5 hslice .or 1 z
        (by rcases hz_mem with rfl | rfl | rfl <;> simp) rfl (by decide) hc
    · exact mono_d3_maj3_slice_contradiction S false true true hZ5 hslice .or 2 z
        (by rcases hz_mem with rfl | rfl | rfl <;> simp) rfl (by decide) hc

/-- **Pure Cherry-Parity Lemma (`j6d_mono_d3_no_full_row_all_rows`)**:
    No monotone depth-3 `S ≤ J_6^d` can cover all 3 cells of some row `r ∈ {a, p, q}`
    AND cover at least one cell in each of the other two rows. -/
theorem j6d_mono_d3_no_full_row_all_rows (S : Formula (Fin 6))
    (hm : S.isMonotone = true) (hd : S.depth ≤ 3)
    (hle : ∀ env, S.eval env = true → j6d env = true)
    (r : Fin 3)
    (hfull12 : S.eval (fin6Env (r == 0) (r == 1) (r == 2) true true false) = true)
    (hfull13 : S.eval (fin6Env (r == 0) (r == 1) (r == 2) true false true) = true)
    (hfull23 : S.eval (fin6Env (r == 0) (r == 1) (r == 2) false true true) = true)
    (ha : S.eval (fin6Env true false false true true true) = true)
    (hp : S.eval (fin6Env false true false true true true) = true)
    (hq : S.eval (fin6Env false false true true true true) = true) : False := by
  have hzero : ∀ env, j6d env = false → S.eval env = false := by
    intro env hj; cases hs : S.eval env
    · rfl
    · have := hle env hs; rw [hj] at this; cases this
  have hslice : ∀ z1 z2 z3, S.eval (fin6Env (r == 0) (r == 1) (r == 2) z1 z2 z3) = maj3Val z1 z2 z3 :=
    mono_slice_eq_maj3 S hm (r == 0) (r == 1) (r == 2) hfull12 hfull13 hfull23
      (hzero _ (by fin_cases r <;> decide))
      (hzero _ (by fin_cases r <;> decide))
      (hzero _ (by fin_cases r <;> decide))
  have hZ : 5 ≤ S.varCountSum [(3 : Fin 6), 4, 5] := by
    have hproj : formulaSize maj3 ≤ S.varCountSum [(3 : Fin 6), 4, 5] := by
      refine varCountSum_ge_of_projection S rfl [(3 : Fin 6), 4, 5] (by decide)
        (fun i => if i = 0 then some (r == 0) else if i = 1 then some (r == 1) else if i = 2 then some (r == 2) else none) ?_
        (fun i => if i = 3 then 0 else if i = 4 then 1 else 2) maj3_not_const ?_
      · intro x hx; fin_cases x <;> simp at hx ⊢
      · intro env
        have heq : applyAssign
            (fun i => if i = 0 then some (r == 0) else if i = 1 then some (r == 1) else if i = 2 then some (r == 2) else none)
            (fun x => env (if x = 3 then 0 else if x = 4 then 1 else 2)) =
            fin6Env (r == 0) (r == 1) (r == 2) (env 0) (env 1) (env 2) := funext fun i => by fin_cases i <;> rfl
        rw [heq, hslice]; rfl
    rw [maj3_formula_size] at hproj; exact hproj
  have h0 : 1 ≤ S.varCount 0 :=
    varCount_pos_of_dependsOn ⟨fin6Env false false false true true true, by
      have h0' : S.eval (updateEnv (fin6Env false false false true true true) 0 false) = false := by
        have heq : updateEnv (fin6Env false false false true true true) 0 false =
            fin6Env false false false true true true := funext fun i => by fin_cases i <;> rfl
        rw [heq]; exact hzero _ (by decide)
      have h1' : S.eval (updateEnv (fin6Env false false false true true true) 0 true) = true := by
        have heq : updateEnv (fin6Env false false false true true true) 0 true =
            fin6Env true false false true true true := funext fun i => by fin_cases i <;> rfl
        rw [heq]; exact ha
      rw [h0', h1']; decide⟩ S rfl
  have h1 : 1 ≤ S.varCount 1 :=
    varCount_pos_of_dependsOn ⟨fin6Env false false false true true true, by
      have h0' : S.eval (updateEnv (fin6Env false false false true true true) 1 false) = false := by
        have heq : updateEnv (fin6Env false false false true true true) 1 false =
            fin6Env false false false true true true := funext fun i => by fin_cases i <;> rfl
        rw [heq]; exact hzero _ (by decide)
      have h1' : S.eval (updateEnv (fin6Env false false false true true true) 1 true) = true := by
        have heq : updateEnv (fin6Env false false false true true true) 1 true =
            fin6Env false true false true true true := funext fun i => by fin_cases i <;> rfl
        rw [heq]; exact hp
      rw [h0', h1']; decide⟩ S rfl
  have h2 : 1 ≤ S.varCount 2 :=
    varCount_pos_of_dependsOn ⟨fin6Env false false false true true true, by
      have h0' : S.eval (updateEnv (fin6Env false false false true true true) 2 false) = false := by
        have heq : updateEnv (fin6Env false false false true true true) 2 false =
            fin6Env false false false true true true := funext fun i => by fin_cases i <;> rfl
        rw [heq]; exact hzero _ (by decide)
      have h1' : S.eval (updateEnv (fin6Env false false false true true true) 2 true) = true := by
        have heq : updateEnv (fin6Env false false false true true true) 2 true =
            fin6Env false false true true true true := funext fun i => by fin_cases i <;> rfl
        rw [heq]; exact hq
      rw [h0', h1']; decide⟩ S rfl
  obtain ⟨hc0, hc1, hc2, hZ5, cop, u, z, hu_mem, hz_mem, hc⟩ :=
    mono_d3_extract_mixed_cherry S hm hd h0 h1 h2 hZ
  have hru_val : (if u = 0 then (r == 0) else if u = 1 then (r == 1) else (r == 2)) = (u.val == r.val) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_mem
    rcases hu_mem with rfl | rfl | rfl <;> fin_cases r <;> rfl
  by_cases hmatch : (u.val == r.val) = cop.absorb
  · exact mono_d3_maj3_slice_contradiction S (r == 0) (r == 1) (r == 2) hZ5 hslice cop u z
      hz_mem (by rw [hru_val]; exact hmatch) hu_mem hc
  · -- Remaining two cases: (`u = r` with `cop = .and`) OR (`u ≠ r` with `cop = .or`).
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_mem hz_mem
    have hune : u ≠ z := by
      rcases hu_mem with rfl | rfl | rfl <;> rcases hz_mem with rfl | rfl | rfl <;> decide
    have huc : S.varCount u = 1 := by
      rcases hu_mem with rfl | rfl | rfl <;> assumption
    cases cop
    · -- `cop = .and` (`absorb = false`), so `u.val = r.val`!
      have heq_ur : u.val = r.val := by
        cases h : (u.val == r.val)
        · exact absurd h hmatch
        · exact beq_iff_eq.mp h
      -- At the minterm in row `r` where `z = false`, `u ∧ z = false` is independent of `u`!
      rcases hz_mem with rfl | rfl | rfl
      · have hind := eval_indep_of_unique_in_cherry .and u 3 true true hune S huc hc
          (fin6Env false false false false true true) rfl
        have h0' : S.eval (fin6Env false false false false true true) = false := hzero _ (by decide)
        have heq0 : updateEnv (fin6Env false false false false true true) u false =
            fin6Env false false false false true true := funext fun i => by
          rcases hu_mem with rfl | rfl | rfl <;> fin_cases i <;> rfl
        have heq1 : updateEnv (fin6Env false false false false true true) u true =
            fin6Env (r == 0) (r == 1) (r == 2) false true true := funext fun i => by
          rcases hu_mem with rfl | rfl | rfl <;> fin_cases r <;> simp at heq_ur <;> fin_cases i <;> rfl
        rw [heq0, heq1, h0', hfull23] at hind; cases hind
      · have hind := eval_indep_of_unique_in_cherry .and u 4 true true hune S huc hc
          (fin6Env false false false true false true) rfl
        have h0' : S.eval (fin6Env false false false true false true) = false := hzero _ (by decide)
        have heq0 : updateEnv (fin6Env false false false true false true) u false =
            fin6Env false false false true false true := funext fun i => by
          rcases hu_mem with rfl | rfl | rfl <;> fin_cases i <;> rfl
        have heq1 : updateEnv (fin6Env false false false true false true) u true =
            fin6Env (r == 0) (r == 1) (r == 2) true false true := funext fun i => by
          rcases hu_mem with rfl | rfl | rfl <;> fin_cases r <;> simp at heq_ur <;> fin_cases i <;> rfl
        rw [heq0, heq1, h0', hfull13] at hind; cases hind
      · have hind := eval_indep_of_unique_in_cherry .and u 5 true true hune S huc hc
          (fin6Env false false false true true false) rfl
        have h0' : S.eval (fin6Env false false false true true false) = false := hzero _ (by decide)
        have heq0 : updateEnv (fin6Env false false false true true false) u false =
            fin6Env false false false true true false := funext fun i => by
          rcases hu_mem with rfl | rfl | rfl <;> fin_cases i <;> rfl
        have heq1 : updateEnv (fin6Env false false false true true false) u true =
            fin6Env (r == 0) (r == 1) (r == 2) true true false := funext fun i => by
          rcases hu_mem with rfl | rfl | rfl <;> fin_cases r <;> simp at heq_ur <;> fin_cases i <;> rfl
        rw [heq0, heq1, h0', hfull12] at hind; cases hind
    · -- `cop = .or` (`absorb = true`): at `Z = 111`, `z = true`, so `S` is independent of `u`!
      have hz1 : (fin6Env false false false true true true) z = true := by
        rcases hz_mem with rfl | rfl | rfl <;> rfl
      have hind := eval_indep_of_unique_in_cherry .or u z true true hune S huc hc
        (fin6Env false false false true true true) hz1
      have h0' : S.eval (fin6Env false false false true true true) = false := hzero _ (by decide)
      have heq0 : updateEnv (fin6Env false false false true true true) u false =
          fin6Env false false false true true true := funext fun i => by
        rcases hu_mem with rfl | rfl | rfl <;> fin_cases i <;> rfl
      have h1' : S.eval (updateEnv (fin6Env false false false true true true) u true) = true := by
        rcases hu_mem with rfl | rfl | rfl
        · have heq : updateEnv (fin6Env false false false true true true) 0 true =
              fin6Env true false false true true true := funext fun i => by fin_cases i <;> rfl
          rw [heq]; exact ha
        · have heq : updateEnv (fin6Env false false false true true true) 1 true =
              fin6Env false true false true true true := funext fun i => by fin_cases i <;> rfl
          rw [heq]; exact hp
        · have heq : updateEnv (fin6Env false false false true true true) 2 true =
              fin6Env false false true true true true := funext fun i => by fin_cases i <;> rfl
          rw [heq]; exact hq
      rw [heq0, h0', h1'] at hind; cases hind

/-! ### 4B. Bitmask Evaluation Soundness & Kernel-Checked Pareto Depth-2 Certificates (NO `native_decide`) -/

/-- Evaluate a Boolean function on an ordered list of points as a little-endian bitmask `Nat`. -/
def evalMask (pts : List (Fin 6 → Bool)) (f : (Fin 6 → Bool) → Bool) : Nat :=
  match pts with
  | [] => 0
  | x :: xs => (if f x then 1 else 0) + 2 * evalMask xs f

private theorem testBit_evalMask (pts : List (Fin 6 → Bool)) (f : (Fin 6 → Bool) → Bool) :
    ∀ i, (evalMask pts f).testBit i =
      match pts[i]? with
      | some x => f x
      | none   => false := by
  induction pts with
  | nil => intro i; simp [evalMask]
  | cons x xs ih =>
    intro i
    cases i with
    | zero =>
      simp only [evalMask, List.getElem?_cons_zero]
      cases hfx : f x <;> simp [Nat.testBit_zero]
    | succ k =>
      simp only [evalMask, List.getElem?_cons_succ, ← ih k]
      cases hfx : f x
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.testBit_succ]
        have : 2 * evalMask xs f / 2 = evalMask xs f := by omega
        rw [this]
      · simp only [↓reduceIte, Nat.testBit_succ]
        have : (1 + 2 * evalMask xs f) / 2 = evalMask xs f := by omega
        rw [this]

private theorem evalMask_and (pts : List (Fin 6 → Bool)) (f g : (Fin 6 → Bool) → Bool) :
    evalMask pts (fun x => f x && g x) = evalMask pts f &&& evalMask pts g := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, testBit_evalMask, testBit_evalMask, testBit_evalMask]
  cases pts[i]? <;> rfl

private theorem evalMask_or (pts : List (Fin 6 → Bool)) (f g : (Fin 6 → Bool) → Bool) :
    evalMask pts (fun x => f x || g x) = evalMask pts f ||| evalMask pts g := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, testBit_evalMask, testBit_evalMask, testBit_evalMask]
  cases pts[i]? <;> rfl

private theorem evalMask_zero_of_false (pts : List (Fin 6 → Bool)) (f : (Fin 6 → Bool) → Bool)
    (h : ∀ x ∈ pts, f x = false) : evalMask pts f = 0 := by
  induction pts with
  | nil => rfl
  | cons x xs ih =>
    simp only [evalMask, h x (List.mem_cons_self ..), Bool.false_eq_true, ↓reduceIte,
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem land_eq_left_iff_testBit (a b : Nat) :
    (a &&& b) = a ↔ ∀ i, a.testBit i = true → b.testBit i = true := by
  constructor
  · intro h i ha
    have := congrArg (fun n => n.testBit i) h
    rw [Nat.testBit_and, ha, Bool.true_and] at this
    exact this
  · intro h
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    cases ha : a.testBit i
    · rfl
    · simp [h i ha]

private theorem land_eq_zero_of_sub {a₁ a₂ b₁ b₂ : Nat}
    (h₁ : (a₁ &&& b₁) = a₁) (h₂ : (a₂ &&& b₂) = a₂) (hz : (b₁ &&& b₂) = 0) :
    (a₁ &&& a₂) = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  have h1 := (land_eq_left_iff_testBit a₁ b₁).mp h₁ i
  have h2 := (land_eq_left_iff_testBit a₂ b₂).mp h₂ i
  have h0 := congrArg (fun n => n.testBit i) hz
  rw [Nat.testBit_and, Nat.zero_testBit] at h0
  cases ha1 : a₁.testBit i
  · rfl
  · cases ha2 : a₂.testBit i
    · rfl
    · rw [h1 ha1, h2 ha2] at h0; exact h0

private theorem land_sub_land {a₁ a₂ b₁ b₂ : Nat}
    (h₁ : (a₁ &&& b₁) = a₁) (h₂ : (a₂ &&& b₂) = a₂) :
    ((a₁ &&& a₂) &&& (b₁ &&& b₂)) = (a₁ &&& a₂) := by
  rw [land_eq_left_iff_testBit]; intro i h
  rw [Nat.testBit_and, Bool.and_eq_true] at h ⊢
  exact ⟨(land_eq_left_iff_testBit a₁ b₁).mp h₁ i h.1,
         (land_eq_left_iff_testBit a₂ b₂).mp h₂ i h.2⟩

private theorem lor_sub_lor {a₁ a₂ b₁ b₂ : Nat}
    (h₁ : (a₁ &&& b₁) = a₁) (h₂ : (a₂ &&& b₂) = a₂) :
    ((a₁ ||| a₂) &&& (b₁ ||| b₂)) = (a₁ ||| a₂) := by
  rw [land_eq_left_iff_testBit]; intro i h
  rw [Nat.testBit_or, Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · exact Or.inl ((land_eq_left_iff_testBit a₁ b₁).mp h₁ i h)
  · exact Or.inr ((land_eq_left_iff_testBit a₂ b₂).mp h₂ i h)

private theorem testBit_zero_of_sub {a b : Nat} (h : (a &&& b) = a) (i : Nat)
    (hb : b.testBit i = false) : a.testBit i = false := by
  cases ha : a.testBit i
  · rfl
  · have := (land_eq_left_iff_testBit a b).mp h i ha; rw [hb] at this; cases this

/-- Ordered minterms (7) and maxterms (11) of `J_6`, and dual lists for `J_6^d`. -/
private def j6Mts : List (Fin 6 → Bool) := [
  fin6Env true true true false false false,  -- 0: apq
  fin6Env true false false true true false,  -- 1: az1z2
  fin6Env true false false true false true,  -- 2: az1z3
  fin6Env true false false false true true,  -- 3: az2z3
  fin6Env false true true true true false,   -- 4: pqz1z2
  fin6Env false true true true false true,   -- 5: pqz1z3
  fin6Env false true true false true true    -- 6: pqz2z3
]

private def j6dMts : List (Fin 6 → Bool) := [
  fin6Env true true false false false false, -- 0: ap
  fin6Env true false true false false false, -- 1: aq
  fin6Env true false false true true false,  -- 2: az1z2
  fin6Env true false false true false true,  -- 3: az1z3
  fin6Env true false false false true true,  -- 4: az2z3
  fin6Env false true false true true false,  -- 5: pz1z2
  fin6Env false true false true false true,  -- 6: pz1z3
  fin6Env false true false false true true,  -- 7: pz2z3
  fin6Env false false true true true false,  -- 8: qz1z2
  fin6Env false false true true false true,  -- 9: qz1z3
  fin6Env false false true false true true   -- 10: qz2z3
]

private def flipEnv (e : Fin 6 → Bool) : Fin 6 → Bool := fun i => !(e i)
private def j6Mxts : List (Fin 6 → Bool) := j6dMts.map flipEnv
private def j6dMxts : List (Fin 6 → Bool) := j6Mts.map flipEnv

private theorem j6_false_on_j6Mxts : ∀ x ∈ j6Mxts, j6 x = false := by
  intro x hx
  simp only [j6Mxts, j6dMts, List.map, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem j6d_false_on_j6dMxts : ∀ x ∈ j6dMxts, j6d x = false := by
  intro x hx
  simp only [j6dMxts, j6Mts, List.map, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Exact 36 monotone depth-1 `(u, v)` bitmask pairs for `J_6` and `J_6^d`. -/
private def d1J6 : List (Nat × Nat) := [
  (15, 2016), (113, 1822), (113, 253), (54, 1171), (90, 587), (108, 295),
  (1, 1792), (1, 224), (6, 1152), (10, 576), (12, 288), (113, 28),
  (48, 1042), (80, 522), (96, 262), (48, 145), (80, 73), (96, 37),
  (18, 3), (36, 3), (72, 3), (127, 2046), (127, 2045), (63, 2035),
  (95, 2027), (111, 2023), (113, 2047), (119, 1951), (123, 1887), (125, 1855),
  (119, 1279), (123, 767), (125, 511), (126, 1755), (126, 1463), (126, 879)
]

private def paretoJ6Pt1 : List (Nat × Nat) := [
  (1, 0), (49, 16), (81, 8), (97, 4), (113, 28), (7, 1248),
  (7, 1920), (11, 736), (11, 1856), (13, 480), (13, 1824), (119, 1180),
  (123, 604), (125, 316), (115, 31), (117, 31), (121, 31), (19, 227),
  (19, 1795), (37, 227), (37, 1795), (73, 227), (73, 1795), (15, 2016),
  (55, 1267), (55, 1939), (59, 755), (59, 1875), (61, 499), (61, 1843),
  (87, 1259), (87, 1931), (91, 747), (91, 1867), (93, 491), (93, 1835),
  (103, 1255), (103, 1927), (107, 743), (107, 1863), (109, 487), (109, 1831),
  (63, 2033), (63, 2034), (95, 2025), (95, 2026), (111, 2021), (111, 2022),
  (31, 2019), (47, 2019), (79, 2019), (127, 511), (127, 767), (127, 895),
  (127, 1007), (127, 1279), (127, 1471), (127, 1527), (127, 1759), (127, 1787),
  (127, 1855), (127, 1887), (127, 1903), (127, 1951), (127, 1975), (127, 2011),
  (127, 2023), (127, 2027), (127, 2035), (127, 2044)
]

private def paretoJ6Le : List Nat := [6, 10, 12, 1, 16, 32, 64]

private def d1J6d : List (Nat × Nat) := [
  (31, 112), (225, 14), (1794, 14), (876, 73), (1460, 37), (1752, 19),
  (1, 0), (2, 0), (12, 64), (20, 32), (24, 16), (0, 14),
  (96, 8), (160, 4), (192, 2), (768, 8), (1280, 4), (1536, 2),
  (292, 1), (584, 1), (1168, 1), (255, 126), (1823, 126), (895, 121),
  (1471, 117), (1759, 115), (2019, 14), (1005, 79), (1525, 47), (1785, 31),
  (1902, 79), (1974, 47), (2010, 31), (2044, 109), (2044, 91), (2044, 55)
]

private def paretoJ6dPt1 : List (Nat × Nat) := [
  (3, 0), (867, 8), (1443, 4), (1731, 2), (293, 1), (585, 1),
  (1169, 1), (13, 64), (21, 32), (25, 16), (2019, 14), (877, 73),
  (1461, 37), (1753, 19), (373, 41), (429, 69), (633, 25), (717, 67),
  (1209, 21), (1237, 35), (31, 112), (2031, 78), (2039, 46), (2043, 30),
  (2023, 15), (2027, 15), (2035, 15), (127, 120), (191, 116), (223, 114),
  (319, 113), (607, 113), (799, 120), (1183, 113), (1311, 116), (1567, 114),
  (2047, 115), (2047, 117), (2047, 121), (2045, 31), (2045, 47), (2045, 55),
  (2045, 79), (2045, 91), (2045, 109), (2047, 63), (2047, 95), (2047, 111),
  (2047, 126)
]

private def paretoJ6dLe : List Nat :=
  [3, 12, 20, 24, 36, 72, 96, 144, 160, 192, 260, 288, 520, 576, 768, 1040, 1152, 1280, 1536]

/-- Soundness of `d1J6`: every monotone depth-1 formula lands in `d1J6`. -/
private theorem mono_d1_mem_d1J6 (D : Formula (Fin 6)) (hm : D.isMonotone = true) (hd : D.depth ≤ 1) :
    (evalMask j6Mts D.eval, evalMask j6Mxts D.eval) ∈ d1J6 := by
  cases D with
  | lit v pol =>
    simp [Formula.isMonotone] at hm; subst hm
    fin_cases v <;> decide
  | node op l r =>
    simp only [Formula.isMonotone, Bool.and_eq_true, Formula.depth] at hm hd
    cases l with
    | node _ _ _ => simp [Formula.depth] at hd; omega
    | lit u pu =>
      cases r with
      | node _ _ _ => simp [Formula.depth] at hd; omega
      | lit v pv =>
        simp [Formula.isMonotone] at hm; rcases hm with ⟨rfl, rfl⟩
        cases op <;> fin_cases u <;> fin_cases v <;> decide

/-- Soundness of `d1J6d`: every monotone depth-1 formula lands in `d1J6d`. -/
private theorem mono_d1_mem_d1J6d (D : Formula (Fin 6)) (hm : D.isMonotone = true) (hd : D.depth ≤ 1) :
    (evalMask j6dMts D.eval, evalMask j6dMxts D.eval) ∈ d1J6d := by
  cases D with
  | lit v pol =>
    simp [Formula.isMonotone] at hm; subst hm
    fin_cases v <;> decide
  | node op l r =>
    simp only [Formula.isMonotone, Bool.and_eq_true, Formula.depth] at hm hd
    cases l with
    | node _ _ _ => simp [Formula.depth] at hd; omega
    | lit u pu =>
      cases r with
      | node _ _ _ => simp [Formula.depth] at hd; omega
      | lit v pv =>
        simp [Formula.isMonotone] at hm; rcases hm with ⟨rfl, rfl⟩
        cases op <;> fin_cases u <;> fin_cases v <;> decide

/-- Downward-closed target properties on minterm bitmasks `u`. -/
private def j6Good (u : Nat) : Bool :=
  ((u &&& 14) == 0) || ((u &&& 112) == 0)

private def j6dGood (u : Nat) : Bool :=
  let ra := u &&& 28
  let rp := u &&& 224
  let rq := u &&& 1792
  let condI :=
    ((ra == 0) && (rp != 224) && (rq != 1792)) ||
    ((rp == 0) && (ra != 28) && (rq != 1792)) ||
    ((rq == 0) && (ra != 28) && (rp != 224))
  let c12 := (u &&& 292) != 0
  let c13 := (u &&& 584) != 0
  let c23 := (u &&& 1168) != 0
  let condII := ((u &&& 2) == 0) && !((c12 && c13) || (c12 && c23) || (c13 && c23))
  condI || condII

private theorem land_mask_zero_of_sub {u ku m : Nat} (hsub : (u &&& ku) = u) (hz : (ku &&& m) = 0) :
    (u &&& m) = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  have h1 := (land_eq_left_iff_testBit u ku).mp hsub i
  have h0 := congrArg (fun n => n.testBit i) hz
  rw [Nat.testBit_and, Nat.zero_testBit] at h0
  cases hu : u.testBit i
  · rfl
  · rw [h1 hu] at h0; exact h0

private theorem land_mask_ne_of_sub {u ku m : Nat} (hsub : (u &&& ku) = u) (hne : (ku &&& m) ≠ m) :
    (u &&& m) ≠ m := by
  intro heq; apply hne
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and]
  cases hm : m.testBit i
  · simp
  · have hu : u.testBit i = true := by
      have := congrArg (fun n => n.testBit i) heq
      rw [Nat.testBit_and, hm, Bool.and_true] at this; exact this
    simp [(land_eq_left_iff_testBit u ku).mp hsub i hu]

private theorem j6Good_downward {u ku : Nat} (hsub : (u &&& ku) = u) (hg : j6Good ku = true) :
    j6Good u = true := by
  simp only [j6Good, Bool.or_eq_true, beq_iff_eq] at hg ⊢
  rcases hg with h | h
  · exact Or.inl (land_mask_zero_of_sub hsub h)
  · exact Or.inr (land_mask_zero_of_sub hsub h)

private theorem j6dGood_downward {u ku : Nat} (hsub : (u &&& ku) = u) (hg : j6dGood ku = true) :
    j6dGood u = true := by
  simp only [j6dGood, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_iff_ne, beq_iff_eq,
    bne_eq_false_iff_eq] at hg ⊢
  rcases hg with ((⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨h2, ⟨h12, h13⟩, h23⟩
  · exact Or.inl (Or.inl (Or.inl ⟨⟨land_mask_zero_of_sub hsub h1,
      land_mask_ne_of_sub hsub h2⟩, land_mask_ne_of_sub hsub h3⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨⟨land_mask_zero_of_sub hsub h1,
      land_mask_ne_of_sub hsub h2⟩, land_mask_ne_of_sub hsub h3⟩))
  · exact Or.inl (Or.inr ⟨⟨land_mask_zero_of_sub hsub h1,
      land_mask_ne_of_sub hsub h2⟩, land_mask_ne_of_sub hsub h3⟩)
  · refine Or.inr ⟨land_mask_zero_of_sub hsub h2, ⟨?_, ?_⟩, ?_⟩
    · rcases h12 with h | h
      · exact Or.inl (land_mask_zero_of_sub hsub h)
      · exact Or.inr (land_mask_zero_of_sub hsub h)
    · rcases h13 with h | h
      · exact Or.inl (land_mask_zero_of_sub hsub h)
      · exact Or.inr (land_mask_zero_of_sub hsub h)
    · rcases h23 with h | h
      · exact Or.inl (land_mask_zero_of_sub hsub h)
      · exact Or.inr (land_mask_zero_of_sub hsub h)

/-- Kernel-verified dominance and pairing checks (pure `decide`, NO `native_decide`). -/
private def checkDomPt1 (d1 pareto : List (Nat × Nat)) : Bool :=
  d1.all fun (u1, v1) =>
    ((u1 &&& 1 == 0) || pareto.any fun (ku, kv) => (u1 &&& ku == u1) && (kv &&& v1 == kv)) &&
    d1.all fun (u2, v2) =>
      let ua := u1 &&& u2; let va := v1 &&& v2
      let uo := u1 ||| u2; let vo := v1 ||| v2
      ((ua &&& 1 == 0) || pareto.any fun (ku, kv) => (ua &&& ku == ua) && (kv &&& va == kv)) &&
      ((uo &&& 1 == 0) || pareto.any fun (ku, kv) => (uo &&& ku == uo) && (kv &&& vo == kv))

private def checkDomLe (d1 : List (Nat × Nat)) (paretoLe : List Nat) : Bool :=
  d1.all fun (u1, v1) =>
    ((v1 != 0) || paretoLe.any fun ku => u1 &&& ku == u1) &&
    d1.all fun (u2, v2) =>
      (((v1 &&& v2) != 0) || paretoLe.any fun ku => (u1 &&& u2) &&& ku == (u1 &&& u2)) &&
      (((v1 ||| v2) != 0) || paretoLe.any fun ku => (u1 ||| u2) &&& ku == (u1 ||| u2))

private def checkPairsAnd (pareto : List (Nat × Nat)) (good : Nat → Bool) : Bool :=
  pareto.all fun (u1, v1) =>
    pareto.all fun (u2, v2) =>
      ((v1 &&& v2) != 0) || good (u1 &&& u2)

private def checkPairsOr (paretoLe : List Nat) (good : Nat → Bool) : Bool :=
  paretoLe.all fun u1 =>
    paretoLe.all fun u2 =>
      (((u1 ||| u2) &&& 1) == 0) || good (u1 ||| u2)

private theorem cert_j6_dom_pt1 : checkDomPt1 d1J6 paretoJ6Pt1 = true := by decide
private theorem cert_j6_dom_le : checkDomLe d1J6 paretoJ6Le = true := by decide
private theorem cert_j6_pairs_and : checkPairsAnd paretoJ6Pt1 j6Good = true := by decide
private theorem cert_j6_pairs_or : checkPairsOr paretoJ6Le j6Good = true := by decide

private theorem cert_j6d_dom_pt1 : checkDomPt1 d1J6d paretoJ6dPt1 = true := by decide
private theorem cert_j6d_dom_le : checkDomLe d1J6d paretoJ6dLe = true := by decide
private theorem cert_j6d_pairs_and : checkPairsAnd paretoJ6dPt1 j6dGood = true := by decide
private theorem cert_j6d_pairs_or : checkPairsOr paretoJ6dLe j6dGood = true := by decide

private theorem mono_d2_dom_pt1 (mts mxts : List (Fin 6 → Bool))
    (d1 pareto : List (Nat × Nat))
    (hd1 : ∀ D : Formula (Fin 6), D.isMonotone = true → D.depth ≤ 1 →
      (evalMask mts D.eval, evalMask mxts D.eval) ∈ d1)
    (hcert : checkDomPt1 d1 pareto = true)
    (L : Formula (Fin 6)) (hm : L.isMonotone = true) (hd : L.depth ≤ 2)
    (hpt : (evalMask mts L.eval &&& 1) ≠ 0) :
    ∃ ku kv, (ku, kv) ∈ pareto ∧
      (evalMask mts L.eval &&& ku) = evalMask mts L.eval ∧
      (kv &&& evalMask mxts L.eval) = kv := by
  by_cases hd1L : L.depth ≤ 1
  · have hmem := hd1 L hm hd1L
    have hall := (List.all_eq_true.mp hcert) _ hmem
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hall
    rcases hall.1 with h0 | hany
    · exact absurd h0 hpt
    · rcases List.any_eq_true.mp hany with ⟨⟨ku, kv⟩, hkmem, hdom⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hdom
      exact ⟨ku, kv, hkmem, hdom.1, hdom.2⟩
  · cases L with
    | lit _ _ => simp [Formula.depth] at hd1L
    | node op l r =>
      simp only [Formula.isMonotone, Bool.and_eq_true, Formula.depth] at hm hd
      have hml := hd1 l hm.1 (by omega)
      have hmr := hd1 r hm.2 (by omega)
      have hall1 := (List.all_eq_true.mp hcert) _ hml
      simp only [Bool.and_eq_true] at hall1
      have hall2 := (List.all_eq_true.mp hall1.2) _ hmr
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hall2
      cases op
      · have hevU : evalMask mts (Formula.node .and l r).eval =
            evalMask mts l.eval &&& evalMask mts r.eval := evalMask_and mts l.eval r.eval
        have hevV : evalMask mxts (Formula.node .and l r).eval =
            evalMask mxts l.eval &&& evalMask mxts r.eval := evalMask_and mxts l.eval r.eval
        rw [hevU] at hpt ⊢; rw [hevV]
        rcases hall2.1 with h0 | hany
        · exact absurd h0 hpt
        · rcases List.any_eq_true.mp hany with ⟨⟨ku, kv⟩, hkmem, hdom⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at hdom
          exact ⟨ku, kv, hkmem, hdom.1, hdom.2⟩
      · have hevU : evalMask mts (Formula.node .or l r).eval =
            evalMask mts l.eval ||| evalMask mts r.eval := evalMask_or mts l.eval r.eval
        have hevV : evalMask mxts (Formula.node .or l r).eval =
            evalMask mxts l.eval ||| evalMask mxts r.eval := evalMask_or mxts l.eval r.eval
        rw [hevU] at hpt ⊢; rw [hevV]
        rcases hall2.2 with h0 | hany
        · exact absurd h0 hpt
        · rcases List.any_eq_true.mp hany with ⟨⟨ku, kv⟩, hkmem, hdom⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at hdom
          exact ⟨ku, kv, hkmem, hdom.1, hdom.2⟩

private theorem mono_d2_dom_le (mts mxts : List (Fin 6 → Bool))
    (d1 : List (Nat × Nat)) (paretoLe : List Nat)
    (hd1 : ∀ D : Formula (Fin 6), D.isMonotone = true → D.depth ≤ 1 →
      (evalMask mts D.eval, evalMask mxts D.eval) ∈ d1)
    (hcert : checkDomLe d1 paretoLe = true)
    (L : Formula (Fin 6)) (hm : L.isMonotone = true) (hd : L.depth ≤ 2)
    (hv0 : evalMask mxts L.eval = 0) :
    ∃ ku, ku ∈ paretoLe ∧ (evalMask mts L.eval &&& ku) = evalMask mts L.eval := by
  by_cases hd1L : L.depth ≤ 1
  · have hmem := hd1 L hm hd1L
    have hall := (List.all_eq_true.mp hcert) _ hmem
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at hall
    rcases hall.1 with hne | hany
    · exact absurd hv0 hne
    · rcases List.any_eq_true.mp hany with ⟨ku, hkmem, hdom⟩
      simp only [beq_iff_eq] at hdom
      exact ⟨ku, hkmem, hdom⟩
  · cases L with
    | lit _ _ => simp [Formula.depth] at hd1L
    | node op l r =>
      simp only [Formula.isMonotone, Bool.and_eq_true, Formula.depth] at hm hd
      have hml := hd1 l hm.1 (by omega)
      have hmr := hd1 r hm.2 (by omega)
      have hall1 := (List.all_eq_true.mp hcert) _ hml
      simp only [Bool.and_eq_true] at hall1
      have hall2 := (List.all_eq_true.mp hall1.2) _ hmr
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at hall2
      cases op
      · have hevU : evalMask mts (Formula.node .and l r).eval =
            evalMask mts l.eval &&& evalMask mts r.eval := evalMask_and mts l.eval r.eval
        have hevV : evalMask mxts (Formula.node .and l r).eval =
            evalMask mxts l.eval &&& evalMask mxts r.eval := evalMask_and mxts l.eval r.eval
        rw [hevU]
        rw [hevV] at hv0
        rcases hall2.1 with hne | hany
        · exact absurd hv0 hne
        · rcases List.any_eq_true.mp hany with ⟨ku, hkmem, hdom⟩
          simp only [beq_iff_eq] at hdom
          exact ⟨ku, hkmem, hdom⟩
      · have hevU : evalMask mts (Formula.node .or l r).eval =
            evalMask mts l.eval ||| evalMask mts r.eval := evalMask_or mts l.eval r.eval
        have hevV : evalMask mxts (Formula.node .or l r).eval =
            evalMask mxts l.eval ||| evalMask mxts r.eval := evalMask_or mxts l.eval r.eval
        rw [hevU]
        rw [hevV] at hv0
        rcases hall2.2 with hne | hany
        · exact absurd hv0 hne
        · rcases List.any_eq_true.mp hany with ⟨ku, hkmem, hdom⟩
          simp only [beq_iff_eq] at hdom
          exact ⟨ku, hkmem, hdom⟩

private theorem mono_d3_good_of_certs (mts mxts : List (Fin 6 → Bool))
    (d1 paretoPt1 : List (Nat × Nat)) (paretoLe : List Nat) (good : Nat → Bool)
    (hd1 : ∀ D : Formula (Fin 6), D.isMonotone = true → D.depth ≤ 1 →
      (evalMask mts D.eval, evalMask mxts D.eval) ∈ d1)
    (hdown : ∀ {u ku}, (u &&& ku) = u → good ku = true → good u = true)
    (hdomPt1 : checkDomPt1 d1 paretoPt1 = true)
    (hdomLe : checkDomLe d1 paretoLe = true)
    (hpairsAnd : checkPairsAnd paretoPt1 good = true)
    (hpairsOr : checkPairsOr paretoLe good = true)
    (S : Formula (Fin 6)) (hm : S.isMonotone = true) (hd : S.depth ≤ 3)
    (hv0 : evalMask mxts S.eval = 0) (hpt : (evalMask mts S.eval &&& 1) ≠ 0) :
    good (evalMask mts S.eval) = true := by
  by_cases hd2S : S.depth ≤ 2
  · obtain ⟨ku, hkmem, hsub⟩ := mono_d2_dom_le mts mxts d1 paretoLe hd1 hdomLe S hm hd2S hv0
    have hpair := (List.all_eq_true.mp ((List.all_eq_true.mp hpairsOr) ku hkmem)) ku hkmem
    simp only [Bool.or_eq_true, beq_iff_eq] at hpair
    have hku_or : (ku ||| ku) = ku := Nat.or_self ku
    rw [hku_or] at hpair
    rcases hpair with h0 | hg
    · exfalso; apply hpt; exact land_mask_zero_of_sub hsub h0
    · exact hdown hsub hg
  · cases S with
    | lit _ _ => simp [Formula.depth] at hd2S
    | node op L R =>
      simp only [Formula.isMonotone, Bool.and_eq_true, Formula.depth] at hm hd
      cases op
      · have hevU : evalMask mts (Formula.node .and L R).eval =
            evalMask mts L.eval &&& evalMask mts R.eval := evalMask_and mts L.eval R.eval
        have hevV : evalMask mxts (Formula.node .and L R).eval =
            evalMask mxts L.eval &&& evalMask mxts R.eval := evalMask_and mxts L.eval R.eval
        rw [hevU] at hpt ⊢; rw [hevV] at hv0
        have hptL : (evalMask mts L.eval &&& 1) ≠ 0 := by
          intro h0; apply hpt
          apply Nat.eq_of_testBit_eq; intro i
          have hi := congrArg (fun n => n.testBit i) h0
          rw [Nat.testBit_and, Nat.zero_testBit] at hi ⊢
          rw [Nat.testBit_and]
          cases h1 : (1 : Nat).testBit i
          · simp
          · rw [h1, Bool.and_true] at hi; simp [hi]
        have hptR : (evalMask mts R.eval &&& 1) ≠ 0 := by
          intro h0; apply hpt
          apply Nat.eq_of_testBit_eq; intro i
          have hi := congrArg (fun n => n.testBit i) h0
          rw [Nat.testBit_and, Nat.zero_testBit] at hi ⊢
          rw [Nat.testBit_and]
          cases h1 : (1 : Nat).testBit i
          · simp
          · rw [h1, Bool.and_true] at hi; simp [hi]
        obtain ⟨ku1, kv1, hm1, hu1, hv1⟩ :=
          mono_d2_dom_pt1 mts mxts d1 paretoPt1 hd1 hdomPt1 L hm.1 (by omega) hptL
        obtain ⟨ku2, kv2, hm2, hu2, hv2⟩ :=
          mono_d2_dom_pt1 mts mxts d1 paretoPt1 hd1 hdomPt1 R hm.2 (by omega) hptR
        have hkv0 : (kv1 &&& kv2) = 0 := land_eq_zero_of_sub hv1 hv2 hv0
        have hpair := (List.all_eq_true.mp ((List.all_eq_true.mp hpairsAnd) _ hm1)) _ hm2
        simp only [Bool.or_eq_true, bne_iff_ne] at hpair
        rcases hpair with hne | hg
        · exact absurd hkv0 hne
        · exact hdown (land_sub_land hu1 hu2) hg
      · have hevU : evalMask mts (Formula.node .or L R).eval =
            evalMask mts L.eval ||| evalMask mts R.eval := evalMask_or mts L.eval R.eval
        have hevV : evalMask mxts (Formula.node .or L R).eval =
            evalMask mxts L.eval ||| evalMask mxts R.eval := evalMask_or mxts L.eval R.eval
        rw [hevU] at hpt ⊢; rw [hevV] at hv0
        have hvL : evalMask mxts L.eval = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          have := congrArg (fun n => n.testBit i) hv0
          rw [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at this
          rw [Nat.zero_testBit]; exact this.1
        have hvR : evalMask mxts R.eval = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          have := congrArg (fun n => n.testBit i) hv0
          rw [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at this
          rw [Nat.zero_testBit]; exact this.2
        obtain ⟨ku1, hm1, hu1⟩ :=
          mono_d2_dom_le mts mxts d1 paretoLe hd1 hdomLe L hm.1 (by omega) hvL
        obtain ⟨ku2, hm2, hu2⟩ :=
          mono_d2_dom_le mts mxts d1 paretoLe hd1 hdomLe R hm.2 (by omega) hvR
        have hsub := lor_sub_lor hu1 hu2
        have hpair := (List.all_eq_true.mp ((List.all_eq_true.mp hpairsOr) ku1 hm1)) ku2 hm2
        simp only [Bool.or_eq_true, beq_iff_eq] at hpair
        rcases hpair with h0 | hg
        · exfalso; apply hpt; exact land_mask_zero_of_sub hsub h0
        · exact hdown hsub hg

/-! ### 4C. Final Assembly: `J_6 ≠ A ∨ B`, `J_6^d ≠ A ∨ B`, and `d_m(J_6) = 5` -/

private theorem j6_mono_d3_cover_apq (S : Formula (Fin 6))
    (hm : S.isMonotone = true) (hd : S.depth ≤ 3)
    (hle : ∀ env, S.eval env = true → j6 env = true)
    (hapq : S.eval (fin6Env true true true false false false) = true) :
    j6Good (evalMask j6Mts S.eval) = true := by
  have hv0 : evalMask j6Mxts S.eval = 0 :=
    evalMask_zero_of_false j6Mxts S.eval (fun x hx => by
      cases hs : S.eval x
      · rfl
      · have h1 := hle x hs; have h0 := j6_false_on_j6Mxts x hx; rw [h0] at h1; cases h1)
  have hpt : (evalMask j6Mts S.eval &&& 1) ≠ 0 := by
    intro h0
    have := congrArg (fun n => n.testBit 0) h0
    rw [Nat.testBit_and, testBit_evalMask, Nat.zero_testBit] at this
    simp [j6Mts, hapq] at this
  exact mono_d3_good_of_certs j6Mts j6Mxts d1J6 paretoJ6Pt1 paretoJ6Le j6Good
    mono_d1_mem_d1J6 j6Good_downward cert_j6_dom_pt1 cert_j6_dom_le
    cert_j6_pairs_and cert_j6_pairs_or S hm hd hv0 hpt

private theorem j6d_mono_d3_cover_ap (S : Formula (Fin 6))
    (hm : S.isMonotone = true) (hd : S.depth ≤ 3)
    (hle : ∀ env, S.eval env = true → j6d env = true)
    (hap : S.eval (fin6Env true true false false false false) = true) :
    j6dGood (evalMask j6dMts S.eval) = true := by
  have hv0 : evalMask j6dMxts S.eval = 0 :=
    evalMask_zero_of_false j6dMxts S.eval (fun x hx => by
      cases hs : S.eval x
      · rfl
      · have h1 := hle x hs; have h0 := j6d_false_on_j6dMxts x hx; rw [h0] at h1; cases h1)
  have hpt : (evalMask j6dMts S.eval &&& 1) ≠ 0 := by
    intro h0
    have := congrArg (fun n => n.testBit 0) h0
    rw [Nat.testBit_and, testBit_evalMask, Nat.zero_testBit] at this
    simp [j6dMts, hap] at this
  exact mono_d3_good_of_certs j6dMts j6dMxts d1J6d paretoJ6dPt1 paretoJ6dLe j6dGood
    mono_d1_mem_d1J6d j6dGood_downward cert_j6d_dom_pt1 cert_j6d_dom_le
    cert_j6d_pairs_and cert_j6d_pairs_or S hm hd hv0 hpt

private theorem j6_not_or_two_mono_d3 (A B : Formula (Fin 6))
    (hmA : A.isMonotone = true) (hdA : A.depth ≤ 3)
    (hmB : B.isMonotone = true) (hdB : B.depth ≤ 3)
    (hev : (Formula.node .or A B).eval = j6) : False := by
  have hleA : ∀ env, A.eval env = true → j6 env = true := fun env h => by
    have := congrFun hev env; simp [Formula.eval, GateOp.eval, h] at this; exact this
  have hleB : ∀ env, B.eval env = true → j6 env = true := fun env h => by
    have := congrFun hev env; simp [Formula.eval, GateOp.eval, h] at this; exact this
  have hcov : ∀ env, j6 env = true → A.eval env = true ∨ B.eval env = true := fun env h => by
    have := congrFun hev env; simp [Formula.eval, GateOp.eval, h] at this; exact this
  -- WLOG `A` covers `apq` (otherwise swap `A` and `B`).
  have aux : ∀ (P Q : Formula (Fin 6)),
      P.isMonotone = true → P.depth ≤ 3 → (∀ env, P.eval env = true → j6 env = true) →
      Q.isMonotone = true → Q.depth ≤ 3 → (∀ env, Q.eval env = true → j6 env = true) →
      (∀ env, j6 env = true → P.eval env = true ∨ Q.eval env = true) →
      P.eval (fin6Env true true true false false false) = true → False := by
    intro P Q hmP hdP hleP hmQ hdQ hleQ hcovPQ hapq
    have hg := j6_mono_d3_cover_apq P hmP hdP hleP hapq
    have bit_of_land0 : ∀ (u m k : Nat), (u &&& m) = 0 → m.testBit k = true → u.testBit k = false := by
      intro u m k hz hm
      have := congrArg (fun n => n.testBit k) hz
      rw [Nat.testBit_and, hm, Bool.and_true, Nat.zero_testBit] at this; exact this
    -- `P` misses at least one of `R_a` and at least one of `R_pq` by `j6_mono_d3_rowA/PQ_exclusive`.
    have hQ_hits_Ra : Q.eval (fin6Env true false false true true true) = true := by
      by_cases h12 : P.eval (fin6Env true false false true true false) = true
      · by_cases h13 : P.eval (fin6Env true false false true false true) = true
        · by_cases h23 : P.eval (fin6Env true false false false true true) = true
          · exact False.elim (j6_mono_d3_rowA_exclusive P hmP hdP hleP h12 h13 h23 (Or.inl hapq))
          · rcases hcovPQ (fin6Env true false false false true true) (by decide) with hp | hq
            · exact absurd hp h23
            · exact Formula.eval_mono_of_isMonotone Q hmQ (fun v hv => by fin_cases v <;> simp [fin6Env] at hv ⊢ <;> exact hv) hq
        · rcases hcovPQ (fin6Env true false false true false true) (by decide) with hp | hq
          · exact absurd hp h13
          · exact Formula.eval_mono_of_isMonotone Q hmQ (fun v hv => by fin_cases v <;> simp [fin6Env] at hv ⊢ <;> exact hv) hq
      · rcases hcovPQ (fin6Env true false false true true false) (by decide) with hp | hq
        · exact absurd hp h12
        · exact Formula.eval_mono_of_isMonotone Q hmQ (fun v hv => by fin_cases v <;> simp [fin6Env] at hv ⊢ <;> exact hv) hq
    have hQ_hits_Rpq : Q.eval (fin6Env false true true true true true) = true := by
      by_cases h12 : P.eval (fin6Env false true true true true false) = true
      · by_cases h13 : P.eval (fin6Env false true true true false true) = true
        · by_cases h23 : P.eval (fin6Env false true true false true true) = true
          · exact False.elim (j6_mono_d3_rowPQ_exclusive P hmP hdP hleP h12 h13 h23 (Or.inl hapq))
          · rcases hcovPQ (fin6Env false true true false true true) (by decide) with hp | hq
            · exact absurd hp h23
            · exact Formula.eval_mono_of_isMonotone Q hmQ (fun v hv => by fin_cases v <;> simp [fin6Env] at hv ⊢ <;> exact hv) hq
        · rcases hcovPQ (fin6Env false true true true false true) (by decide) with hp | hq
          · exact absurd hp h13
          · exact Formula.eval_mono_of_isMonotone Q hmQ (fun v hv => by fin_cases v <;> simp [fin6Env] at hv ⊢ <;> exact hv) hq
      · rcases hcovPQ (fin6Env false true true true true false) (by decide) with hp | hq
        · exact absurd hp h12
        · exact Formula.eval_mono_of_isMonotone Q hmQ (fun v hv => by fin_cases v <;> simp [fin6Env] at hv ⊢ <;> exact hv) hq
    simp only [j6Good, Bool.or_eq_true, beq_iff_eq] at hg
    rcases hg with hRa0 | hRpq0
    · -- `P` misses ALL of `R_a`, so `Q` covers all 3 of `R_a` + hits `R_pq`!
      have hQ12 : Q.eval (fin6Env true false false true true false) = true := by
        have hp0 := bit_of_land0 _ 14 1 hRa0 (by decide)
        rw [testBit_evalMask] at hp0; simp [j6Mts] at hp0
        rcases hcovPQ (fin6Env true false false true true false) (by decide) with hp | hq
        · rw [hp0] at hp; cases hp
        · exact hq
      have hQ13 : Q.eval (fin6Env true false false true false true) = true := by
        have hp0 := bit_of_land0 _ 14 2 hRa0 (by decide)
        rw [testBit_evalMask] at hp0; simp [j6Mts] at hp0
        rcases hcovPQ (fin6Env true false false true false true) (by decide) with hp | hq
        · rw [hp0] at hp; cases hp
        · exact hq
      have hQ23 : Q.eval (fin6Env true false false false true true) = true := by
        have hp0 := bit_of_land0 _ 14 3 hRa0 (by decide)
        rw [testBit_evalMask] at hp0; simp [j6Mts] at hp0
        rcases hcovPQ (fin6Env true false false false true true) (by decide) with hp | hq
        · rw [hp0] at hp; cases hp
        · exact hq
      exact j6_mono_d3_rowA_exclusive Q hmQ hdQ hleQ hQ12 hQ13 hQ23 (Or.inr hQ_hits_Rpq)
    · -- `P` misses ALL of `R_pq`, so `Q` covers all 3 of `R_pq` + hits `R_a`!
      have hQ12 : Q.eval (fin6Env false true true true true false) = true := by
        have hp0 := bit_of_land0 _ 112 4 hRpq0 (by decide)
        rw [testBit_evalMask] at hp0; simp [j6Mts] at hp0
        rcases hcovPQ (fin6Env false true true true true false) (by decide) with hp | hq
        · rw [hp0] at hp; cases hp
        · exact hq
      have hQ13 : Q.eval (fin6Env false true true true false true) = true := by
        have hp0 := bit_of_land0 _ 112 5 hRpq0 (by decide)
        rw [testBit_evalMask] at hp0; simp [j6Mts] at hp0
        rcases hcovPQ (fin6Env false true true true false true) (by decide) with hp | hq
        · rw [hp0] at hp; cases hp
        · exact hq
      have hQ23 : Q.eval (fin6Env false true true false true true) = true := by
        have hp0 := bit_of_land0 _ 112 6 hRpq0 (by decide)
        rw [testBit_evalMask] at hp0; simp [j6Mts] at hp0
        rcases hcovPQ (fin6Env false true true false true true) (by decide) with hp | hq
        · rw [hp0] at hp; cases hp
        · exact hq
      exact j6_mono_d3_rowPQ_exclusive Q hmQ hdQ hleQ hQ12 hQ13 hQ23 (Or.inr hQ_hits_Ra)
  rcases hcov (fin6Env true true true false false false) (by decide) with hA | hB
  · exact aux A B hmA hdA hleA hmB hdB hleB hcov hA
  · exact aux B A hmB hdB hleB hmA hdA hleA (fun env h => (hcov env h).symm) hB

private def swapPQFin6 (i : Fin 6) : Fin 6 :=
  if i = 1 then 2 else if i = 2 then 1 else i

private theorem j6d_swapPQ (env : Fin 6 → Bool) :
    j6d (fun i => env (swapPQFin6 i)) = j6d env := by
  simp [j6d, maj3Val, swapPQFin6]
  cases env 0 <;> cases env 1 <;> cases env 2 <;> cases env 3 <;> cases env 4 <;> cases env 5 <;> rfl

private theorem j6d_not_or_two_mono_d3 (A B : Formula (Fin 6))
    (hmA : A.isMonotone = true) (hdA : A.depth ≤ 3)
    (hmB : B.isMonotone = true) (hdB : B.depth ≤ 3)
    (hev : (Formula.node .or A B).eval = j6d) : False := by
  have hleA : ∀ env, A.eval env = true → j6d env = true := fun env h => by
    have := congrFun hev env; simp [Formula.eval, GateOp.eval, h] at this; exact this
  have hleB : ∀ env, B.eval env = true → j6d env = true := fun env h => by
    have := congrFun hev env; simp [Formula.eval, GateOp.eval, h] at this; exact this
  have hcov : ∀ env, j6d env = true → A.eval env = true ∨ B.eval env = true := fun env h => by
    have := congrFun hev env; simp [Formula.eval, GateOp.eval, h] at this; exact this
  -- Helper: from `j6dGood (evalMask j6dMts P.eval) = true` for `P` covering `ap`, derive contradiction with `Q`.
  have bit0_of_land0 : ∀ (u m k : Nat), (u &&& m) = 0 → m.testBit k = true → u.testBit k = false := by
    intro u m k hz hm
    have := congrArg (fun n => n.testBit k) hz
    rw [Nat.testBit_and, hm, Bool.and_true, Nat.zero_testBit] at this; exact this
  have exists_bit0_of_ne : ∀ (u m : Nat), (u &&& m) ≠ m → ∃ k, m.testBit k = true ∧ u.testBit k = false := by
    intro u m hne
    exact Classical.byContradiction fun hno => hne (by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and]
      cases hm : m.testBit k
      · simp
      · cases hu : u.testBit k
        · exact absurd ⟨k, hm, hu⟩ hno
        · simp)
  have aux : ∀ (P Q : Formula (Fin 6)),
      P.isMonotone = true → P.depth ≤ 3 → (∀ env, P.eval env = true → j6d env = true) →
      Q.isMonotone = true → Q.depth ≤ 3 → (∀ env, Q.eval env = true → j6d env = true) →
      (∀ env, j6d env = true → P.eval env = true ∨ Q.eval env = true) →
      P.eval (fin6Env true true false false false false) = true → False := by
    intro P Q hmP hdP hleP hmQ hdQ hleQ hcovPQ hap
    have hg := j6d_mono_d3_cover_ap P hmP hdP hleP hap
    have q_of_bit0 : ∀ (k : Nat) (x : Fin 6 → Bool), j6dMts[k]? = some x → j6d x = true →
        (evalMask j6dMts P.eval).testBit k = false → Q.eval x = true := by
      intro k x hget hj h0
      rw [testBit_evalMask] at h0; rw [hget] at h0; dsimp only at h0
      rcases hcovPQ x hj with hp | hq
      · rw [h0] at hp; cases hp
      · exact hq
    have q_hit_row_of_ne : ∀ (r : Fin 3) (m : Nat),
        (∀ k, m.testBit k = true → ∃ z1 z2 z3,
          j6dMts[k]? = some (fin6Env (r == 0) (r == 1) (r == 2) z1 z2 z3) ∧
          j6d (fin6Env (r == 0) (r == 1) (r == 2) z1 z2 z3) = true) →
        (evalMask j6dMts P.eval &&& m) ≠ m →
        Q.eval (fin6Env (r == 0) (r == 1) (r == 2) true true true) = true := by
      intro r m hm hne
      obtain ⟨k, hmk, huk⟩ := exists_bit0_of_ne _ m hne
      obtain ⟨z1, z2, z3, hget, hj⟩ := hm k hmk
      have hq := q_of_bit0 k _ hget hj huk
      exact Formula.eval_mono_of_isMonotone Q hmQ
        (fun v hv => by fin_cases v <;> simp [fin6Env] at hv ⊢ <;> exact hv) hq
    have hm_ra : ∀ k, (28 : Nat).testBit k = true → ∃ z1 z2 z3,
        j6dMts[k]? = some (fin6Env ((0 : Fin 3) == 0) ((0 : Fin 3) == 1) ((0 : Fin 3) == 2) z1 z2 z3) ∧
        j6d (fin6Env ((0 : Fin 3) == 0) ((0 : Fin 3) == 1) ((0 : Fin 3) == 2) z1 z2 z3) = true := by
      intro k hk
      have hlt : k < 5 := by
        cases Nat.lt_or_ge k 5 with
        | inl h => exact h
        | inr h =>
          have : (28 : Nat) < 2 ^ k := Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) h)
          rw [Nat.testBit_lt_two_pow this] at hk; cases hk
      match k with
      | 0 | 1 => exact absurd hk (by decide)
      | 2 => exact ⟨true, true, false, rfl, by decide⟩
      | 3 => exact ⟨true, false, true, rfl, by decide⟩
      | 4 => exact ⟨false, true, true, rfl, by decide⟩
      | _ + 5 => omega
    have hm_rp : ∀ k, (224 : Nat).testBit k = true → ∃ z1 z2 z3,
        j6dMts[k]? = some (fin6Env ((1 : Fin 3) == 0) ((1 : Fin 3) == 1) ((1 : Fin 3) == 2) z1 z2 z3) ∧
        j6d (fin6Env ((1 : Fin 3) == 0) ((1 : Fin 3) == 1) ((1 : Fin 3) == 2) z1 z2 z3) = true := by
      intro k hk
      have hlt : k < 8 := by
        cases Nat.lt_or_ge k 8 with
        | inl h => exact h
        | inr h =>
          have : (224 : Nat) < 2 ^ k := Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) h)
          rw [Nat.testBit_lt_two_pow this] at hk; cases hk
      match k with
      | 0 | 1 | 2 | 3 | 4 => exact absurd hk (by decide)
      | 5 => exact ⟨true, true, false, rfl, by decide⟩
      | 6 => exact ⟨true, false, true, rfl, by decide⟩
      | 7 => exact ⟨false, true, true, rfl, by decide⟩
      | _ + 8 => omega
    have hm_rq : ∀ k, (1792 : Nat).testBit k = true → ∃ z1 z2 z3,
        j6dMts[k]? = some (fin6Env ((2 : Fin 3) == 0) ((2 : Fin 3) == 1) ((2 : Fin 3) == 2) z1 z2 z3) ∧
        j6d (fin6Env ((2 : Fin 3) == 0) ((2 : Fin 3) == 1) ((2 : Fin 3) == 2) z1 z2 z3) = true := by
      intro k hk
      have hlt : k < 11 := by
        cases Nat.lt_or_ge k 11 with
        | inl h => exact h
        | inr h =>
          have : (1792 : Nat) < 2 ^ k := Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) h)
          rw [Nat.testBit_lt_two_pow this] at hk; cases hk
      match k with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => exact absurd hk (by decide)
      | 8 => exact ⟨true, true, false, rfl, by decide⟩
      | 9 => exact ⟨true, false, true, rfl, by decide⟩
      | 10 => exact ⟨false, true, true, rfl, by decide⟩
      | _ + 11 => omega
    simp only [j6dGood, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_iff_ne, beq_iff_eq,
      bne_eq_false_iff_eq] at hg
    rcases hg with ((⟨⟨hra0, hrpne⟩, hrqne⟩ | ⟨⟨hrp0, hrane⟩, hrqne⟩) | ⟨⟨hrq0, hrane⟩, hrpne⟩) | ⟨haq0, ⟨hc1, hc2⟩, hc3⟩
    · -- `P` misses full row `a` and misses ≥ 1 cell in rows `p, q` -> `Q` contradicts `no_full_row_all_rows`!
      have hQ2 := q_of_bit0 2 _ rfl (by decide) (bit0_of_land0 _ 28 2 hra0 (by decide))
      have hQ3 := q_of_bit0 3 _ rfl (by decide) (bit0_of_land0 _ 28 3 hra0 (by decide))
      have hQ4 := q_of_bit0 4 _ rfl (by decide) (bit0_of_land0 _ 28 4 hra0 (by decide))
      have hQa : Q.eval (fin6Env true false false true true true) = true :=
        Formula.eval_mono_of_isMonotone Q hmQ (fun v hv => by fin_cases v <;> simp [fin6Env] at hv ⊢ <;> exact hv) hQ2
      have hQp := q_hit_row_of_ne 1 224 hm_rp hrpne
      have hQq := q_hit_row_of_ne 2 1792 hm_rq hrqne
      exact j6d_mono_d3_no_full_row_all_rows Q hmQ hdQ hleQ 0 hQ2 hQ3 hQ4 hQa hQp hQq
    · -- `P` misses full row `p` and misses ≥ 1 cell in rows `a, q`.
      have hQ5 := q_of_bit0 5 _ rfl (by decide) (bit0_of_land0 _ 224 5 hrp0 (by decide))
      have hQ6 := q_of_bit0 6 _ rfl (by decide) (bit0_of_land0 _ 224 6 hrp0 (by decide))
      have hQ7 := q_of_bit0 7 _ rfl (by decide) (bit0_of_land0 _ 224 7 hrp0 (by decide))
      have hQp : Q.eval (fin6Env false true false true true true) = true :=
        Formula.eval_mono_of_isMonotone Q hmQ (fun v hv => by fin_cases v <;> simp [fin6Env] at hv ⊢ <;> exact hv) hQ5
      have hQa := q_hit_row_of_ne 0 28 hm_ra hrane
      have hQq := q_hit_row_of_ne 2 1792 hm_rq hrqne
      exact j6d_mono_d3_no_full_row_all_rows Q hmQ hdQ hleQ 1 hQ5 hQ6 hQ7 hQa hQp hQq
    · -- `P` misses full row `q` and misses ≥ 1 cell in rows `a, p`.
      have hQ8 := q_of_bit0 8 _ rfl (by decide) (bit0_of_land0 _ 1792 8 hrq0 (by decide))
      have hQ9 := q_of_bit0 9 _ rfl (by decide) (bit0_of_land0 _ 1792 9 hrq0 (by decide))
      have hQ10 := q_of_bit0 10 _ rfl (by decide) (bit0_of_land0 _ 1792 10 hrq0 (by decide))
      have hQq : Q.eval (fin6Env false false true true true true) = true :=
        Formula.eval_mono_of_isMonotone Q hmQ (fun v hv => by fin_cases v <;> simp [fin6Env] at hv ⊢ <;> exact hv) hQ8
      have hQa := q_hit_row_of_ne 0 28 hm_ra hrane
      have hQp := q_hit_row_of_ne 1 224 hm_rp hrpne
      exact j6d_mono_d3_no_full_row_all_rows Q hmQ hdQ hleQ 2 hQ8 hQ9 hQ10 hQa hQp hQq
    · -- `P` misses `aq` AND misses at least 2 full columns -> `Q` covers `aq` AND covers 2 full columns!
      -- Swap `p ↔ q` in `Q` to obtain `Q'` covering `ap` AND covering 2 full columns -> violates `j6dGood`!
      have hQaq : Q.eval (fin6Env true false true false false false) = true :=
        q_of_bit0 1 _ rfl (by decide) (bit0_of_land0 _ 2 1 haq0 (by decide))
      let Q' := Q.mapVars swapPQFin6 (fun _ => false)
      have hmQ' : Q'.isMonotone = true := by simpa [Q', Formula.isMonotone_mapVars_noFlip] using hmQ
      have hdQ' : Q'.depth ≤ 3 := by simpa [Q', Formula.depth_mapVars] using hdQ
      have hleQ' : ∀ env, Q'.eval env = true → j6d env = true := fun env h => by
        simp only [Q', Formula.eval_mapVars, Bool.false_eq_true, ↓reduceIte] at h
        have := hleQ _ h; rwa [j6d_swapPQ] at this
      have hQ'ap : Q'.eval (fin6Env true true false false false false) = true := by
        simp only [Q', Formula.eval_mapVars, Bool.false_eq_true, ↓reduceIte]
        have heq : (fun i => fin6Env true true false false false false (swapPQFin6 i)) =
            fin6Env true false true false false false := funext fun i => by fin_cases i <;> rfl
        rw [heq]; exact hQaq
      have hgQ' := j6d_mono_d3_cover_ap Q' hmQ' hdQ' hleQ' hQ'ap
      -- Two columns are completely zero in `P`, hence completely covered in `Q` and ALSO in `Q'`!
      have col_transfer : ∀ (z1 z2 z3 : Bool) (ka kp kq : Nat) (cm : Nat),
          j6dMts[ka]? = some (fin6Env true false false z1 z2 z3) →
          j6dMts[kp]? = some (fin6Env false true false z1 z2 z3) →
          j6dMts[kq]? = some (fin6Env false false true z1 z2 z3) →
          j6d (fin6Env true false false z1 z2 z3) = true →
          j6d (fin6Env false true false z1 z2 z3) = true →
          j6d (fin6Env false false true z1 z2 z3) = true →
          cm.testBit ka = true → cm.testBit kp = true → cm.testBit kq = true →
          (evalMask j6dMts P.eval &&& cm) = 0 →
          (evalMask j6dMts Q'.eval).testBit ka = true ∧
          (evalMask j6dMts Q'.eval).testBit kp = true ∧
          (evalMask j6dMts Q'.eval).testBit kq = true := by
        intro z1 z2 z3 ka kp kq cm hga hgp hgq hja hjp hjq hba hbp hbq hcm0
        have hQa := q_of_bit0 ka _ hga hja (bit0_of_land0 _ cm ka hcm0 hba)
        have hQp := q_of_bit0 kp _ hgp hjp (bit0_of_land0 _ cm kp hcm0 hbp)
        have hQq := q_of_bit0 kq _ hgq hjq (bit0_of_land0 _ cm kq hcm0 hbq)
        refine ⟨?_, ?_, ?_⟩
        · rw [testBit_evalMask, hga]; simp only [Q', Formula.eval_mapVars, Bool.false_eq_true, ↓reduceIte]
          have heq : (fun i => fin6Env true false false z1 z2 z3 (swapPQFin6 i)) =
              fin6Env true false false z1 z2 z3 := funext fun i => by fin_cases i <;> rfl
          rw [heq]; exact hQa
        · rw [testBit_evalMask, hgp]; simp only [Q', Formula.eval_mapVars, Bool.false_eq_true, ↓reduceIte]
          have heq : (fun i => fin6Env false true false z1 z2 z3 (swapPQFin6 i)) =
              fin6Env false false true z1 z2 z3 := funext fun i => by fin_cases i <;> rfl
          rw [heq]; exact hQq
        · rw [testBit_evalMask, hgq]; simp only [Q', Formula.eval_mapVars, Bool.false_eq_true, ↓reduceIte]
          have heq : (fun i => fin6Env false false true z1 z2 z3 (swapPQFin6 i)) =
              fin6Env false true false z1 z2 z3 := funext fun i => by fin_cases i <;> rfl
          rw [heq]; exact hQp
      have land_ne_zero_of_bit : ∀ (u m k : Nat), u.testBit k = true → m.testBit k = true → (u &&& m) ≠ 0 := by
        intro u m k hu hm h0
        have := congrArg (fun n => n.testBit k) h0
        rw [Nat.testBit_and, hu, hm, Nat.zero_testBit] at this; cases this
      -- From `hc1, hc2, hc3`, at least two of `(u &&& 292) = 0`, `(u &&& 584) = 0`, `(u &&& 1168) = 0` hold.
      have htwo : ((evalMask j6dMts P.eval &&& 292) = 0 ∧ (evalMask j6dMts P.eval &&& 584) = 0) ∨
                  ((evalMask j6dMts P.eval &&& 292) = 0 ∧ (evalMask j6dMts P.eval &&& 1168) = 0) ∨
                  ((evalMask j6dMts P.eval &&& 584) = 0 ∧ (evalMask j6dMts P.eval &&& 1168) = 0) := by
        rcases hc1 with h1 | h2 <;> rcases hc2 with h3 | h4 <;> rcases hc3 with h5 | h6
        · exact Or.inl ⟨h1, h5⟩
        · exact Or.inr (Or.inl ⟨h1, h6⟩)
        · exact Or.inr (Or.inl ⟨h1, h4⟩)
        · exact Or.inr (Or.inl ⟨h1, h4⟩)
        · exact Or.inl ⟨h3, h2⟩
        · exact Or.inr (Or.inr ⟨h2, h6⟩)
        · exact Or.inr (Or.inr ⟨h2, h4⟩)
        · exact Or.inr (Or.inr ⟨h2, h4⟩)
      -- In each of the 3 cases, `Q'` hits ALL 3 rows (so `ra, rp, rq ≠ 0`) AND hits 2 columns -> violates `j6dGood`!
      simp only [j6dGood, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_iff_ne, beq_iff_eq,
        bne_eq_false_iff_eq] at hgQ'
      rcases htwo with ⟨h12, h13⟩ | ⟨h12, h23⟩ | ⟨h13, h23⟩
      · have ⟨ha2, hp5, hq8⟩ := col_transfer true true false 2 5 8 292 rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h12
        have ⟨ha3, _, _⟩ := col_transfer true false true 3 6 9 584 rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h13
        rcases hgQ' with ((⟨⟨h, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨_, ⟨hpair, _⟩, _⟩
        · exact land_ne_zero_of_bit _ 28 2 ha2 (by decide) h
        · exact land_ne_zero_of_bit _ 224 5 hp5 (by decide) h
        · exact land_ne_zero_of_bit _ 1792 8 hq8 (by decide) h
        · rcases hpair with h | h
          · exact land_ne_zero_of_bit _ 292 2 ha2 (by decide) h
          · exact land_ne_zero_of_bit _ 584 3 ha3 (by decide) h
      · have ⟨ha2, hp5, hq8⟩ := col_transfer true true false 2 5 8 292 rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h12
        have ⟨ha4, _, _⟩ := col_transfer false true true 4 7 10 1168 rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h23
        rcases hgQ' with ((⟨⟨h, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨_, ⟨_, hpair⟩, _⟩
        · exact land_ne_zero_of_bit _ 28 2 ha2 (by decide) h
        · exact land_ne_zero_of_bit _ 224 5 hp5 (by decide) h
        · exact land_ne_zero_of_bit _ 1792 8 hq8 (by decide) h
        · rcases hpair with h | h
          · exact land_ne_zero_of_bit _ 292 2 ha2 (by decide) h
          · exact land_ne_zero_of_bit _ 1168 4 ha4 (by decide) h
      · have ⟨ha3, hp6, hq9⟩ := col_transfer true false true 3 6 9 584 rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h13
        have ⟨ha4, _, _⟩ := col_transfer false true true 4 7 10 1168 rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h23
        rcases hgQ' with ((⟨⟨h, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨_, _, hpair⟩
        · exact land_ne_zero_of_bit _ 28 3 ha3 (by decide) h
        · exact land_ne_zero_of_bit _ 224 6 hp6 (by decide) h
        · exact land_ne_zero_of_bit _ 1792 9 hq9 (by decide) h
        · rcases hpair with h | h
          · exact land_ne_zero_of_bit _ 584 3 ha3 (by decide) h
          · exact land_ne_zero_of_bit _ 1168 4 ha4 (by decide) h
  rcases hcov (fin6Env true true false false false false) (by decide) with hA | hB
  · exact aux A B hmA hdA hleA hmB hdB hleB hcov hA
  · exact aux B A hmB hdB hleB hmA hdA hleA (fun env h => (hcov env h).symm) hB

/-- **Theorem C.7 (Monotone Depth of `J_6`)**: `d_m(J_6) = 5`. -/
theorem j6_monoFormulaDepth : monoFormulaDepth j6 = 5 := by
  apply Nat.le_antisymm
  · exact monoFormulaDepth_le j6MonoFormula rfl eval_j6MonoFormula
  · exact Classical.byContradiction fun hlt => by
      have hd : monoFormulaDepth j6 ≤ 4 := by omega
      rcases exists_min_mono_depth_formula ⟨j6MonoFormula, rfl, eval_j6MonoFormula⟩ with
        ⟨T, hm, hT, hTd⟩
      have hTd4 : T.depth ≤ 4 := by omega
      cases T with
      | lit v pol =>
        have hsz : formulaSize j6 ≤ 1 := formulaSize_le (.lit v pol) hT
        rw [j6_formula_size] at hsz; omega
      | node op A B =>
        simp only [Formula.isMonotone, Bool.and_eq_true, Formula.depth] at hm hTd4
        cases op
        · -- `T = A ∧ B` -> dual `T.dual = A.dual ∨ B.dual` computes `J_6^d`!
          have hev_dual : (Formula.node .or A.dual B.dual).eval = j6d := funext fun env => by
            change (Formula.node .and A B).dual.eval env = j6d env
            rw [Formula.eval_dual, hT]
            exact congrFun j6_dual_eq_j6d env
          exact j6d_not_or_two_mono_d3 A.dual B.dual
            (by simpa [Formula.isMonotone_dual] using hm.1) (by simpa [Formula.depth_dual] using (show A.depth ≤ 3 by omega))
            (by simpa [Formula.isMonotone_dual] using hm.2) (by simpa [Formula.depth_dual] using (show B.depth ≤ 3 by omega))
            hev_dual
        · -- `T = A ∨ B` computes `J_6`!
          exact j6_not_or_two_mono_d3 A B hm.1 (by omega) hm.2 (by omega) hT

/-- **Minimal-Arity (`n = 6`) Strict Negation–Depth Separation**: `d(J_6) = 4 < 5 = d_m(J_6)`. -/
theorem j6_depth_lt_monoDepth : formulaDepth j6 < monoFormulaDepth j6 := by
  rw [j6_formula_depth, j6_monoFormulaDepth]; decide

end KrwPolarityDepth
