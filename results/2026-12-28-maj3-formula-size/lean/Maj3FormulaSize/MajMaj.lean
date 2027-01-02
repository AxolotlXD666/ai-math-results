module

public import Maj3FormulaSize.PropAB

@[expose] public section

namespace Maj3FormulaSize

open Formula



theorem subAt_mapVars_noflip {α β : Type} (f : α → β) (T : Formula α) (p : Pos) :
    (T.mapVars f (fun _ => false)).subAt p = (T.subAt p).map (Formula.mapVars f (fun _ => false)) := by
  induction T generalizing p with
  | lit v pol =>
    cases p with
    | nil => simp [mapVars, subAt]
    | cons b bs => simp [mapVars, subAt]
  | node op l r ihl ihr =>
    cases p with
    | nil => simp [mapVars, subAt]
    | cons b bs => cases b <;> simp [mapVars, subAt, ihl, ihr]

theorem leafPos_mapVars_noflip {α β : Type} (f : α → β) (T : Formula α) :
    (T.mapVars f (fun _ => false)).leafPos = T.leafPos := by
  induction T with
  | lit v pol => simp [mapVars, leafPos]
  | node op l r ihl ihr => simp [mapVars, leafPos, ihl, ihr]

theorem parentOp_mapVars_noflip {α β : Type} (f : α → β) (T : Formula α) (p : Pos) :
    (T.mapVars f (fun _ => false)).parentOp p = T.parentOp p := by
  unfold parentOp
  cases splitLast p with
  | none => rfl
  | some qd =>
    simp only [subAt_mapVars_noflip]
    cases T.subAt qd.1 with
    | none => rfl
    | some S => cases S <;> rfl

theorem polAt_mapVars_noflip {α β : Type} (f : α → β) (T : Formula α) (p : Pos) :
    (T.mapVars f (fun _ => false)).polAt p = T.polAt p := by
  unfold polAt
  simp only [subAt_mapVars_noflip]
  cases T.subAt p with
  | none => rfl
  | some S => cases S <;> rfl

theorem absorbVal_mapVars_noflip {α β : Type} (f : α → β) (T : Formula α) (p : Pos) :
    (T.mapVars f (fun _ => false)).absorbVal p = T.absorbVal p := by
  simp [absorbVal, parentOp_mapVars_noflip, polAt_mapVars_noflip]

theorem absorbVal_partition_length {α : Type} [DecidableEq α] {T : Formula α}
    (hge2 : 2 ≤ T.size) (v : α) :
    ((T.leavesOf v).filter (fun p => T.absorbVal p == some false)).length +
    ((T.leavesOf v).filter (fun p => T.absorbVal p == some true)).length = T.varCount v := by
  have hsome : ∀ p ∈ T.leavesOf v, (T.absorbVal p).isSome := by
    intro p hp
    obtain ⟨_, _, _, _, ε, _, _, _, habs⟩ := absorbVal_isSome_of_size_ge_two hge2 (List.mem_filter.mp hp).1
    rw [habs]; rfl
  have aux : ∀ ls : List Pos, (∀ p ∈ ls, (T.absorbVal p).isSome) →
      (ls.filter (fun p => T.absorbVal p == some false)).length +
      (ls.filter (fun p => T.absorbVal p == some true)).length = ls.length := by
    intro ls hs; induction ls with
    | nil => simp
    | cons a as ih =>
      have ha := hs a (List.mem_cons_self ..)
      have hih := ih (fun b hb => hs b (List.mem_cons_of_mem a hb))
      cases hv : T.absorbVal a with
      | none => simp [hv] at ha
      | some b => cases b <;> simp [hv] <;> omega
  rw [← leavesOf_length]; exact aux (T.leavesOf v) hsome

theorem varCount_mapVars_invol {α : Type} [DecidableEq α] (σ : α → α) (hinv : ∀ x, σ (σ x) = x)
    (T : Formula α) (v : α) :
    (T.mapVars σ (fun _ => false)).varCount v = T.varCount (σ v) := by
  induction T with
  | lit u pol =>
    simp only [mapVars, varCount]
    by_cases h : σ u = v
    · have hu : u = σ v := by rw [← h, hinv]
      simp [hu, hinv]
    · have hu : u ≠ σ v := by intro heq; apply h; rw [heq, hinv]
      simp [h, hu]
  | node _ l r ihl ihr => simp [mapVars, varCount, ihl, ihr]



theorem r9_eval_eq (env : Fin 9 → Bool) :
    r9 env = maj3Val (maj3Val (env 0) (env 1) (env 2))
                     (maj3Val (env 3) (env 4) (env 5))
                     (maj3Val (env 6) (env 7) (env 8)) := by
  rfl

theorem r9_not_const : ¬ IsConstant r9 := by
  rintro ⟨b, hb⟩
  have h0 := hb (fun _ => false)
  have h1 := hb (fun _ => true)
  simp [r9_eval_eq, maj3Val] at h0 h1
  simp_all

theorem r9_dependsOn (v : Fin 9) : DependsOn r9 v := by
  fin_cases v
  · exact ⟨fun i => decide (i = 1 ∨ i = 3 ∨ i = 4), by decide⟩
  · exact ⟨fun i => decide (i = 0 ∨ i = 3 ∨ i = 4), by decide⟩
  · exact ⟨fun i => decide (i = 0 ∨ i = 3 ∨ i = 4), by decide⟩
  · exact ⟨fun i => decide (i = 0 ∨ i = 1 ∨ i = 4), by decide⟩
  · exact ⟨fun i => decide (i = 0 ∨ i = 1 ∨ i = 3), by decide⟩
  · exact ⟨fun i => decide (i = 0 ∨ i = 1 ∨ i = 3), by decide⟩
  · exact ⟨fun i => decide (i = 0 ∨ i = 1 ∨ i = 7), by decide⟩
  · exact ⟨fun i => decide (i = 0 ∨ i = 1 ∨ i = 6), by decide⟩
  · exact ⟨fun i => decide (i = 0 ∨ i = 1 ∨ i = 6), by decide⟩

def swapFin9 (a b : Fin 9) (x : Fin 9) : Fin 9 :=
  if x = a then b else if x = b then a else x

theorem swapFin9_invol (a b x : Fin 9) : swapFin9 a b (swapFin9 a b x) = x := by
  simp only [swapFin9]
  by_cases h1 : x = a <;> by_cases h2 : x = b <;> simp_all

def swapBlk01 (x : Fin 9) : Fin 9 :=
  match x.val with
  | 0 => 3 | 1 => 4 | 2 => 5
  | 3 => 0 | 4 => 1 | 5 => 2
  | 6 => 6 | 7 => 7 | _ => 8

def swapBlk02 (x : Fin 9) : Fin 9 :=
  match x.val with
  | 0 => 6 | 1 => 7 | 2 => 8
  | 3 => 3 | 4 => 4 | 5 => 5
  | 6 => 0 | 7 => 1 | _ => 2

def swapBlk12 (x : Fin 9) : Fin 9 :=
  match x.val with
  | 0 => 0 | 1 => 1 | 2 => 2
  | 3 => 6 | 4 => 7 | 5 => 8
  | 6 => 3 | 7 => 4 | _ => 5

theorem swapBlk01_invol (x : Fin 9) : swapBlk01 (swapBlk01 x) = x := by fin_cases x <;> rfl
theorem swapBlk02_invol (x : Fin 9) : swapBlk02 (swapBlk02 x) = x := by fin_cases x <;> rfl
theorem swapBlk12_invol (x : Fin 9) : swapBlk12 (swapBlk12 x) = x := by fin_cases x <;> rfl

theorem maj3Val_swap01 (a b c : Bool) : maj3Val b a c = maj3Val a b c := by
  cases a <;> cases b <;> cases c <;> rfl
theorem maj3Val_swap02 (a b c : Bool) : maj3Val c b a = maj3Val a b c := by
  cases a <;> cases b <;> cases c <;> rfl
theorem maj3Val_swap12 (a b c : Bool) : maj3Val a c b = maj3Val a b c := by
  cases a <;> cases b <;> cases c <;> rfl
theorem maj3Val_neg_args (a b c : Bool) : maj3Val (!a) (!b) (!c) = !maj3Val a b c := by
  cases a <;> cases b <;> cases c <;> rfl

theorem r9_mapVars_swapBlk01 {T : Formula (Fin 9)} (hT : T.eval = r9) :
    (T.mapVars swapBlk01 (fun _ => false)).eval = r9 := by
  funext env
  simp only [eval_mapVars, hT, Bool.false_eq_true, ↓reduceIte, r9_eval_eq, swapBlk01,
    fin_val_0, fin_val_1, fin_val_2, fin_val_3, fin_val_4, fin_val_5, fin_val_6, fin_val_7, fin_val_8]
  exact maj3Val_swap01 _ _ _

theorem r9_mapVars_swapBlk02 {T : Formula (Fin 9)} (hT : T.eval = r9) :
    (T.mapVars swapBlk02 (fun _ => false)).eval = r9 := by
  funext env
  simp only [eval_mapVars, hT, Bool.false_eq_true, ↓reduceIte, r9_eval_eq, swapBlk02,
    fin_val_0, fin_val_1, fin_val_2, fin_val_3, fin_val_4, fin_val_5, fin_val_6, fin_val_7, fin_val_8]
  exact maj3Val_swap02 _ _ _

theorem r9_mapVars_swapBlk12 {T : Formula (Fin 9)} (hT : T.eval = r9) :
    (T.mapVars swapBlk12 (fun _ => false)).eval = r9 := by
  funext env
  simp only [eval_mapVars, hT, Bool.false_eq_true, ↓reduceIte, r9_eval_eq, swapBlk12,
    fin_val_0, fin_val_1, fin_val_2, fin_val_3, fin_val_4, fin_val_5, fin_val_6, fin_val_7, fin_val_8]
  exact maj3Val_swap12 _ _ _

theorem r9_mapVars_swap_in_blk0 {a b : Fin 9}
    (ha : a = 0 ∨ a = 1 ∨ a = 2) (hb : b = 0 ∨ b = 1 ∨ b = 2)
    {T : Formula (Fin 9)} (hT : T.eval = r9) :
    (T.mapVars (swapFin9 a b) (fun _ => false)).eval = r9 := by
  funext env
  simp only [eval_mapVars, hT, Bool.false_eq_true, ↓reduceIte, r9_eval_eq]
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    simp only [swapFin9, ↓reduceIte,
      show (0 : Fin 9) ≠ 1 by decide, show (0 : Fin 9) ≠ 2 by decide,
      show (1 : Fin 9) ≠ 0 by decide, show (1 : Fin 9) ≠ 2 by decide,
      show (2 : Fin 9) ≠ 0 by decide, show (2 : Fin 9) ≠ 1 by decide,
      show (3 : Fin 9) ≠ 0 by decide, show (3 : Fin 9) ≠ 1 by decide, show (3 : Fin 9) ≠ 2 by decide,
      show (4 : Fin 9) ≠ 0 by decide, show (4 : Fin 9) ≠ 1 by decide, show (4 : Fin 9) ≠ 2 by decide,
      show (5 : Fin 9) ≠ 0 by decide, show (5 : Fin 9) ≠ 1 by decide, show (5 : Fin 9) ≠ 2 by decide,
      show (6 : Fin 9) ≠ 0 by decide, show (6 : Fin 9) ≠ 1 by decide, show (6 : Fin 9) ≠ 2 by decide,
      show (7 : Fin 9) ≠ 0 by decide, show (7 : Fin 9) ≠ 1 by decide, show (7 : Fin 9) ≠ 2 by decide,
      show (8 : Fin 9) ≠ 0 by decide, show (8 : Fin 9) ≠ 1 by decide, show (8 : Fin 9) ≠ 2 by decide]
  all_goals
    congr 1; cases env 0 <;> cases env 1 <;> cases env 2 <;> rfl





def r9RestrictProj (v : Fin 9) : Fin 9 → Fin 8 :=
  match v.val with
  | 0 => fun i => match i.val with | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 5 | 7 => 6 | 8 => 7 | _ => 0
  | 1 => fun i => match i.val with | 0 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 5 | 7 => 6 | 8 => 7 | _ => 0
  | 2 => fun i => match i.val with | 0 => 0 | 1 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 5 | 7 => 6 | 8 => 7 | _ => 0
  | 3 => fun i => match i.val with | 4 => 0 | 5 => 1 | 0 => 2 | 1 => 3 | 2 => 4 | 6 => 5 | 7 => 6 | 8 => 7 | _ => 0
  | 4 => fun i => match i.val with | 3 => 0 | 5 => 1 | 0 => 2 | 1 => 3 | 2 => 4 | 6 => 5 | 7 => 6 | 8 => 7 | _ => 0
  | 5 => fun i => match i.val with | 3 => 0 | 4 => 1 | 0 => 2 | 1 => 3 | 2 => 4 | 6 => 5 | 7 => 6 | 8 => 7 | _ => 0
  | 6 => fun i => match i.val with | 7 => 0 | 8 => 1 | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 6 | 5 => 7 | _ => 0
  | 7 => fun i => match i.val with | 6 => 0 | 8 => 1 | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 6 | 5 => 7 | _ => 0
  | _ => fun i => match i.val with | 6 => 0 | 7 => 1 | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 6 | 5 => 7 | _ => 0

theorem r9RestrictProj_inj (v w₁ w₂ : Fin 9) (h₁ : w₁ ≠ v) (h₂ : w₂ ≠ v)
    (heq : r9RestrictProj v w₁ = r9RestrictProj v w₂) : w₁ = w₂ := by
  fin_cases v <;> fin_cases w₁ <;> fin_cases w₂ <;> simp_all [r9RestrictProj]

theorem r9_restrict_var_to_f8 (T : Formula (Fin 9)) (hT : T.eval = r9) (v : Fin 9) (ε : Bool) :
    ∃ (T' : Formula (Fin 9)) (T8 : Formula (Fin 8)),
      T.restrict (singleAssign v ε) = .inr T' ∧
      T8 = T'.mapVars (r9RestrictProj v) (fun _ => false) ∧
      T8.eval = (if ε then fnDual f8 else f8) ∧
      T8.size = T'.size ∧
      (∀ w, w ≠ v → T8.varCount (r9RestrictProj v w) = T'.varCount w) ∧
      (∀ w p, w ≠ v → (p ∈ T8.leavesOf (r9RestrictProj v w) ↔ p ∈ T'.leavesOf w)) ∧
      (∀ p, T8.absorbVal p = T'.absorbVal p) := by
  have hnc : ¬ IsConstant (fnRestrict (singleAssign v ε) r9) := by
    rintro ⟨b, hb⟩
    have h0 := hb (fun _ => false)
    have h1 := hb (fun _ => true)
    fin_cases v <;> cases ε <;>
      simp only [fnRestrict, applyAssign, singleAssign, r9_eval_eq, maj3Val, Fin.reduceEq, ↓reduceIte,
        Option.getD_some, Option.getD_none, Bool.and_false, Bool.and_true, Bool.or_false, Bool.or_true] at h0 h1 <;>
      simp_all
  obtain ⟨T', hres, hT'⟩ := restrict_eq_inr_of_not_const (singleAssign v ε) T hT hnc
  have hv0 : T'.varCount v = 0 :=
    varCount_restrict_eq_zero_of_some (singleAssign v ε) v ε (by simp [singleAssign]) T T' hres
  refine ⟨T', T'.mapVars (r9RestrictProj v) (fun _ => false), hres, rfl, ?_, size_mapVars _ _ _, ?_, ?_, ?_⟩
  · funext env
    simp only [eval_mapVars, hT', fnRestrict, Bool.false_eq_true, ↓reduceIte, r9_eval_eq]
    fin_cases v <;> cases ε <;>
      simp only [applyAssign, singleAssign, r9RestrictProj, fnDual, f8, Bool.false_eq_true,
        Fin.reduceEq, ↓reduceIte, Option.getD_some, Option.getD_none,
        fin_val_0, fin_val_1, fin_val_2, fin_val_3, fin_val_4, fin_val_5, fin_val_6, fin_val_7, fin_val_8,
        maj3Val_neg_args]
    all_goals
      generalize maj3Val (env 2) (env 3) (env 4) = my
      generalize maj3Val (env 5) (env 6) (env 7) = mz
      cases env 0 <;> cases env 1 <;> cases my <;> cases mz <;> rfl
  · intro w hw
    have aux : ∀ S : Formula (Fin 9), S.varCount v = 0 →
        (S.mapVars (r9RestrictProj v) (fun _ => false)).varCount (r9RestrictProj v w) = S.varCount w := by
      intro S; induction S with
      | lit u pol =>
        intro h0; simp only [mapVars, varCount] at h0 ⊢
        have huv : u ≠ v := by intro heq; subst heq; simp at h0
        by_cases huw : u = w
        · subst huw; simp
        · have hne : r9RestrictProj v u ≠ r9RestrictProj v w := fun h => huw (r9RestrictProj_inj v u w huv hw h)
          simp [huw, hne]
      | node _ l r ihl ihr => intro h0; simp only [varCount] at h0; simp [mapVars, varCount, ihl (by omega), ihr (by omega)]
    exact aux T' hv0
  · intro w p hw
    rw [mem_leavesOf_iff, mem_leavesOf_iff]
    constructor
    · rintro ⟨pol, hsub⟩
      rw [subAt_mapVars_noflip] at hsub
      cases hst : T'.subAt p with
      | none => simp [hst] at hsub
      | some S =>
        rw [hst] at hsub; simp only [Option.map_some, Option.some.injEq] at hsub
        cases S with
        | node _ _ _ => simp [mapVars] at hsub
        | lit u polu =>
          simp only [mapVars, Formula.lit.injEq] at hsub
          have huv : u ≠ v := by
            intro heq; rw [heq] at hst
            have := List.length_pos_of_mem ((mem_leavesOf_iff v T' p).mpr ⟨polu, hst⟩)
            rw [leavesOf_length, hv0] at this; omega
          have huw : u = w := r9RestrictProj_inj v u w huv hw hsub.1
          rw [← huw]; exact ⟨polu, rfl⟩
    · rintro ⟨pol, hsub⟩
      exact ⟨pol, by rw [subAt_mapVars_noflip, hsub]; rfl⟩
  · intro p; exact absorbVal_mapVars_noflip _ _ _

theorem r9_size_ge_19 (T : Formula (Fin 9)) (hT : T.eval = r9) : 19 ≤ T.size := by
  obtain ⟨T', T8, hres, _, hT8eval, hT8sz, _, _, _⟩ := r9_restrict_var_to_f8 T hT 0 false
  simp only [Bool.false_eq_true, ↓reduceIte] at hT8eval
  have h19 := formulaSize_le T8 hT8eval
  rw [f8_formula_size, hT8sz] at h19
  have hle := size_restrict_le (singleAssign 0 false) T T' hres
  omega


theorem r9_restrict_12_to_k7 (T : Formula (Fin 9)) (hT : T.eval = r9) :
    ∃ (T' : Formula (Fin 9)) (T7 : Formula (Fin 7)),
      T.restrict (fun i => if i = 1 then some false else if i = 2 then some true else none) = .inr T' ∧
      T7.eval = k7 ∧ T7.size = T'.size ∧ T7.varCount 0 = T'.varCount 0 := by
  let assign : Fin 9 → Option Bool := fun i => if i = 1 then some false else if i = 2 then some true else none
  have hnc : ¬ IsConstant (fnRestrict assign r9) := by
    rintro ⟨b, hb⟩
    have h0 := hb (fun _ => false); have h1 := hb (fun _ => true)
    simp [fnRestrict, applyAssign, assign, r9_eval_eq, maj3Val] at h0 h1; simp_all
  obtain ⟨T', hres, hT'⟩ := restrict_eq_inr_of_not_const assign T hT hnc
  let proj : Fin 9 → Fin 7 := fun i =>
    match i.val with | 0 => 0 | 3 => 1 | 4 => 2 | 5 => 3 | 6 => 4 | 7 => 5 | 8 => 6 | _ => 0
  have hv1 : T'.varCount 1 = 0 := varCount_restrict_eq_zero_of_some assign 1 false (by simp [assign]) T T' hres
  have hv2 : T'.varCount 2 = 0 := varCount_restrict_eq_zero_of_some assign 2 true (by simp [assign]) T T' hres
  refine ⟨T', T'.mapVars proj (fun _ => false), hres, ?_, size_mapVars _ _ _, ?_⟩
  · funext env
    simp only [eval_mapVars, hT', fnRestrict, applyAssign, assign, r9_eval_eq, k7, proj,
      Bool.false_eq_true, ↓reduceIte,
      fin_val_0, fin_val_1, fin_val_2, fin_val_3, fin_val_4, fin_val_5, fin_val_6, fin_val_7, fin_val_8]
    cases env 0 <;> simp [maj3Val]
  · have aux : ∀ S : Formula (Fin 9), S.varCount 1 = 0 → S.varCount 2 = 0 →
        (S.mapVars proj (fun _ => false)).varCount 0 = S.varCount 0 := by
      intro S; induction S with
      | lit u pol => intro h1 h2; fin_cases u <;> simp [mapVars, varCount, proj] at h1 h2 ⊢
      | node _ l r ihl ihr => intro h1 h2; simp only [varCount] at h1 h2; simp [mapVars, varCount, ihl (by omega) (by omega), ihr (by omega) (by omega)]
    exact aux T' hv1 hv2








theorem r9_tight_var3_spec {T : Formula (Fin 9)} (hT : T.eval = r9)
    (hmin : T.size = formulaSize r9) (hsz : T.size = 24)
    {v m₁ m₂ : Fin 9} (hcv : T.varCount v = 3)
    (hm₁ : r9RestrictProj v m₁ = 0) (hm₂ : r9RestrictProj v m₂ = 1)
    (hm₁v : m₁ ≠ v) (hm₂v : m₂ ≠ v) :
    ∃ (ε : Bool) (T' : Formula (Fin 9)) (p₁ p₂ pmin s₁ s₂ : Pos),
      T.restrict (singleAssign v ε) = .inr T' ∧
      T'.size = 19 ∧
      p₁ ∈ T.leavesOf v ∧ p₂ ∈ T.leavesOf v ∧ pmin ∈ T.leavesOf v ∧
      p₁ ≠ p₂ ∧ p₁ ≠ pmin ∧ p₂ ≠ pmin ∧
      T.absorbVal p₁ = some ε ∧ T.absorbVal p₂ = some ε ∧ T.absorbVal pmin = some (!ε) ∧
      sibPos p₁ = some s₁ ∧ sibPos p₂ = some s₂ ∧
      s₁ ∈ T.leafPos ∧ s₂ ∈ T.leafPos ∧ s₁ ≠ s₂ ∧
      s₁ ∉ T.leavesOf v ∧ s₂ ∉ T.leavesOf v ∧
      (∀ r ∈ T.leavesOf v, r = p₁ ∨ r = p₂ ∨ r = pmin) ∧
      (∀ r ∈ T.leafPos, r ∉ T.leavesOf v → r ≠ s₁ → r ≠ s₂ → r ∈ survivingLeaves (singleAssign v ε) T T') ∧
      (s₁ ∉ survivingLeaves (singleAssign v ε) T T') ∧
      (s₂ ∉ survivingLeaves (singleAssign v ε) T T') ∧
      T'.varCount m₁ = 2 ∧ T'.varCount m₂ = 2 ∧
      (∀ q ∈ T'.leavesOf m₁, T'.absorbVal q = some ε) ∧
      (∀ q ∈ T'.leavesOf m₂, T'.absorbVal q = some ε) := by
  have hge2 : 2 ≤ T.size := by omega
  obtain ⟨ε, hge2_maj⟩ := exists_maj_absorb_of_count3 hge2 v hcv
  obtain ⟨T', T8, hres, _, hT8eval, hT8sz, hT8vc, hT8lv, hT8abs⟩ := r9_restrict_var_to_f8 T hT v ε
  have hT'ge19 : 19 ≤ T'.size := by
    have h19 := formulaSize_le T8 hT8eval
    cases ε
    · simp only [Bool.false_eq_true, ↓reduceIte, f8_formula_size] at h19; omega
    · simp only [↓reduceIte, f8d_formula_size] at h19; omega
  have hbound := lemma1_restrict_size_le_of_val r9_not_const hT hmin hge2 v ε hres
  have hle_sum := sibSum_ge_len hge2 ((T.leavesOf v).filter (fun p => T.absorbVal p == some ε))
    (fun p hp => (List.mem_filter.mp (List.mem_filter.mp hp).1).1)
  have hle_tot := Nat.le_trans (Nat.add_le_add_left hle_sum (T'.size + T.varCount v)) hbound
  have hT'19 : T'.size = 19 := by omega
  have hmaj2 : ((T.leavesOf v).filter (fun p => T.absorbVal p == some ε)).length = 2 := by omega
  have htight_sp := tight_single_restrict_spec r9_not_const hT hmin hge2 v ε hres (by omega)
  have hpart := absorbVal_partition_length hge2 v
  have hmin1 : ((T.leavesOf v).filter (fun p => T.absorbVal p == some (!ε))).length = 1 := by
    cases ε <;> simp at hpart hmaj2 ⊢ <;> omega

  have hnd_maj : ((T.leavesOf v).filter (fun p => T.absorbVal p == some ε)).Nodup :=
    list_nodup_filter (T.leavesOf_nodup v) _
  cases hml : (T.leavesOf v).filter (fun p => T.absorbVal p == some ε) with
  | nil => simp [hml] at hmaj2
  | cons p₁ rest =>
    cases rest with
    | nil => simp [hml] at hmaj2
    | cons p₂ rest2 =>
      cases rest2 with
      | cons _ _ => simp [hml] at hmaj2
      | nil =>
        rw [hml] at hnd_maj
        have hp₁_ne_p₂ : p₁ ≠ p₂ := by
          rcases List.nodup_cons.mp hnd_maj with ⟨hnot, _⟩
          intro heq; subst heq; exact hnot (by simp)
        have hp₁_f : p₁ ∈ (T.leavesOf v).filter (fun p => T.absorbVal p == some ε) := by simp [hml]
        have hp₂_f : p₂ ∈ (T.leavesOf v).filter (fun p => T.absorbVal p == some ε) := by simp [hml]
        have hp₁ : p₁ ∈ T.leavesOf v := (List.mem_filter.mp hp₁_f).1
        have hp₂ : p₂ ∈ T.leavesOf v := (List.mem_filter.mp hp₂_f).1
        have habs₁ : T.absorbVal p₁ = some ε := by simpa using (List.mem_filter.mp hp₁_f).2
        have habs₂ : T.absorbVal p₂ = some ε := by simpa using (List.mem_filter.mp hp₂_f).2
        cases hmn : (T.leavesOf v).filter (fun p => T.absorbVal p == some (!ε)) with
        | nil => simp [hmn] at hmin1
        | cons pmin restm =>
          cases restm with
          | cons _ _ => simp [hmn] at hmin1
          | nil =>
            have hpmin_f : pmin ∈ (T.leavesOf v).filter (fun p => T.absorbVal p == some (!ε)) := by simp [hmn]
            have hpmin : pmin ∈ T.leavesOf v := (List.mem_filter.mp hpmin_f).1
            have habsmin : T.absorbVal pmin = some (!ε) := by simpa using (List.mem_filter.mp hpmin_f).2
            have hp₁_ne_min : p₁ ≠ pmin := by intro heq; subst heq; rw [habs₁] at habsmin; cases ε <;> cases habsmin
            have hp₂_ne_min : p₂ ≠ pmin := by intro heq; subst heq; rw [habs₂] at habsmin; cases ε <;> cases habsmin
            obtain ⟨pa₁, d₁, w₁, pol₁, hpd₁, hsib₁, _⟩ := htight_sp.1 p₁ hp₁_f
            obtain ⟨pa₂, d₂, w₂, pol₂, hpd₂, hsib₂, _⟩ := htight_sp.1 p₂ hp₂_f
            let s₁ := pa₁ ++ [!d₁]
            let s₂ := pa₂ ++ [!d₂]
            have hs₁_eq : sibPos p₁ = some s₁ := by rw [hpd₁, sibPos_append]
            have hs₂_eq : sibPos p₂ = some s₂ := by rw [hpd₂, sibPos_append]
            have hs₁_leaf : s₁ ∈ T.leafPos := (mem_leafPos_iff T s₁).mpr ⟨w₁, pol₁, hsib₁⟩
            have hs₂_leaf : s₂ ∈ T.leafPos := (mem_leafPos_iff T s₂).mpr ⟨w₂, pol₂, hsib₂⟩
            have hs₁_ne_s₂ : s₁ ≠ s₂ := by
              intro heq
              have hin := (lemma1_sibs_incomp r9_not_const hT hmin hp₁ hp₂ hp₁_ne_p₂ hpd₁ hpd₂).2
              exact hin.1 (by dsimp only [s₁, s₂] at heq; rw [heq]; exact List.prefix_refl _)
            have hs₁_notv : s₁ ∉ T.leavesOf v := by
              intro hm; rcases (mem_leavesOf_iff v T s₁).mp hm with ⟨_, hs⟩
              have hv0 := lemma1_sib_varCount_zero r9_not_const hT hmin hp₁ hpd₁ hsib₁
              rw [hsib₁] at hs; cases hs; simp [varCount] at hv0
            have hs₂_notv : s₂ ∉ T.leavesOf v := by
              intro hm; rcases (mem_leavesOf_iff v T s₂).mp hm with ⟨_, hs⟩
              have hv0 := lemma1_sib_varCount_zero r9_not_const hT hmin hp₂ hpd₂ hsib₂
              rw [hsib₂] at hs; cases hs; simp [varCount] at hv0
            have hall_v : ∀ r ∈ T.leavesOf v, r = p₁ ∨ r = p₂ ∨ r = pmin := by
              intro r hr
              rcases (mem_leavesOf_iff v T r).mp hr with ⟨polr, hsubr⟩
              obtain ⟨_, _, _, _, εr, _, _, _, habsr⟩ :=
                absorbVal_isSome_of_size_ge_two hge2 ((mem_leafPos_iff T r).mpr ⟨v, polr, hsubr⟩)
              by_cases hεr : εr = ε
              · subst hεr
                have hrm : r ∈ (T.leavesOf v).filter (fun p => T.absorbVal p == some εr) :=
                  List.mem_filter.mpr ⟨hr, by simp [habsr]⟩
                rw [hml] at hrm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm
                rcases hrm with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
              · have hεr' : εr = !ε := by cases ε <;> cases εr <;> simp_all
                subst hεr'
                have hrm : r ∈ (T.leavesOf v).filter (fun p => T.absorbVal p == some (!ε)) :=
                  List.mem_filter.mpr ⟨hr, by simp [habsr]⟩
                rw [hmn] at hrm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm
                exact Or.inr (Or.inr hrm)
            have hsurv : ∀ r ∈ T.leafPos, r ∉ T.leavesOf v → r ≠ s₁ → r ≠ s₂ →
                r ∈ survivingLeaves (singleAssign v ε) T T' := by
              intro r hrl hrv hrs1 hrs2
              refine htight_sp.2.2.2.2 r hrl ?_
              intro hm; rcases List.mem_append.mp hm with h1 | h2
              · exact hrv h1
              · rw [hml] at h2
                simp only [List.filterMap_cons, hs₁_eq, hs₂_eq, List.filterMap_nil,
                  List.mem_cons, List.not_mem_nil, or_false] at h2
                rcases h2 with rfl | rfl
                · exact hrs1 rfl
                · exact hrs2 rfl
            have hs₁_del : s₁ ∉ survivingLeaves (singleAssign v ε) T T' := by
              rcases (mem_leavesOf_iff v T p₁).mp hp₁ with ⟨polp₁, hsubp₁⟩
              exact sib_not_surviving_of_assign_absorb hres hsubp₁ hpd₁ habs₁ (by simp [singleAssign])
                s₁ ((mem_subtreeLeaves_iff T s₁ s₁).mpr ⟨hs₁_leaf, List.prefix_refl s₁⟩)
            have hs₂_del : s₂ ∉ survivingLeaves (singleAssign v ε) T T' := by
              rcases (mem_leavesOf_iff v T p₂).mp hp₂ with ⟨polp₂, hsubp₂⟩
              exact sib_not_surviving_of_assign_absorb hres hsubp₂ hpd₂ habs₂ (by simp [singleAssign])
                s₂ ((mem_subtreeLeaves_iff T s₂ s₂).mpr ⟨hs₂_leaf, List.prefix_refl s₂⟩)
            have hrig : T'.varCount m₁ = 2 ∧ T'.varCount m₂ = 2 ∧
                (∀ q ∈ T'.leavesOf m₁, T'.absorbVal q = some ε) ∧
                (∀ q ∈ T'.leavesOf m₂, T'.absorbVal q = some ε) := by
              cases ε
              · simp only [Bool.false_eq_true, ↓reduceIte] at hT8eval
                obtain ⟨h8c0, h8c1, h8a0, h8a1⟩ := f8_min_rigidity T8 hT8eval (by omega)
                refine ⟨by rw [← hT8vc m₁ hm₁v, hm₁]; exact h8c0,
                        by rw [← hT8vc m₂ hm₂v, hm₂]; exact h8c1, ?_, ?_⟩
                · intro q hq
                  rw [← hT8abs q]
                  exact h8a0 q (hm₁ ▸ (hT8lv m₁ q hm₁v).mpr hq)
                · intro q hq
                  rw [← hT8abs q]
                  exact h8a1 q (hm₂ ▸ (hT8lv m₂ q hm₂v).mpr hq)
              · simp only [↓reduceIte] at hT8eval
                obtain ⟨h8c0, h8c1, h8a0, h8a1⟩ := f8d_min_rigidity T8 hT8eval (by omega)
                refine ⟨by rw [← hT8vc m₁ hm₁v, hm₁]; exact h8c0,
                        by rw [← hT8vc m₂ hm₂v, hm₂]; exact h8c1, ?_, ?_⟩
                · intro q hq
                  rw [← hT8abs q]
                  exact h8a0 q (hm₁ ▸ (hT8lv m₁ q hm₁v).mpr hq)
                · intro q hq
                  rw [← hT8abs q]
                  exact h8a1 q (hm₂ ▸ (hT8lv m₂ q hm₂v).mpr hq)
            exact ⟨ε, T', p₁, p₂, pmin, s₁, s₂, hres, hT'19, hp₁, hp₂, hpmin,
              hp₁_ne_p₂, hp₁_ne_min, hp₂_ne_min, habs₁, habs₂, habsmin,
              hs₁_eq, hs₂_eq, hs₁_leaf, hs₂_leaf, hs₁_ne_s₂, hs₁_notv, hs₂_notv,
              hall_v, hsurv, hs₁_del, hs₂_del, hrig.1, hrig.2.1, hrig.2.2.1, hrig.2.2.2⟩




def r9ToK7Proj1 : Fin 9 → Fin 7 := fun i =>
  match i.val with | 1 => 0 | 3 => 1 | 4 => 2 | 5 => 3 | 6 => 4 | 7 => 5 | 8 => 6 | _ => 0

theorem r9ToK7Proj1_inj (w₁ w₂ : Fin 9) (h₁0 : w₁ ≠ 0) (h₁2 : w₁ ≠ 2)
    (h₂0 : w₂ ≠ 0) (h₂2 : w₂ ≠ 2) (heq : r9ToK7Proj1 w₁ = r9ToK7Proj1 w₂) : w₁ = w₂ := by
  fin_cases w₁ <;> fin_cases w₂ <;> simp_all [r9ToK7Proj1]

theorem r9_no_block_233 {T : Formula (Fin 9)} (hT : T.eval = r9)
    (hmin : T.size = formulaSize r9) (hsz : T.size = 24)
    (hle3 : ∀ w : Fin 9, T.varCount w ≤ 3)
    (hc0 : T.varCount 0 = 3) (hc1 : T.varCount 1 = 3) (hc2 : T.varCount 2 = 2) : False := by

  obtain ⟨ε₁, T1', p11, p12, _, s11, s12, hres1, _, hp11, hp12, _, _, _, _, _, _, _,
      hs11, hs12, hs11l, hs12l, hs1ne, hs11_n1, hs12_n1, _, _, hs11_del, hs12_del,
      hT1'c0, hT1'c2, _, _⟩ :=
    r9_tight_var3_spec hT hmin hsz hc1 (m₁ := 0) (m₂ := 2) rfl rfl (by decide) (by decide)
  have hs11_n2 : s11 ∉ T.leavesOf 2 := fun h => by
    have := varCount_drop_one_of_deleted hres1 h hs11_del; omega
  have hs12_n2 : s12 ∉ T.leavesOf 2 := fun h => by
    have := varCount_drop_one_of_deleted hres1 h hs12_del; omega
  have hnot_both_0 : ¬ (s11 ∈ T.leavesOf 0 ∧ s12 ∈ T.leavesOf 0) := by
    rintro ⟨h1, h2⟩
    have hnd : [s11, s12].Nodup := by simp [hs1ne]
    have hsub : ∀ p ∈ [s11, s12], p ∈ T.leavesOf 0 := by intro p hp; simp at hp; rcases hp with rfl | rfl <;> assumption
    have hdel : ∀ p ∈ [s11, s12], p ∉ survivingLeaves (singleAssign 1 ε₁) T T1' := by
      intro p hp; simp at hp; rcases hp with rfl | rfl <;> assumption
    have hle : T1'.varCount 0 + 2 ≤ T.varCount 0 := by
      have hmap_sub : ∀ p ∈ (T1'.leavesOf 0).filterMap (origPos (singleAssign 1 ε₁) T), p ∈ T.leavesOf 0 := by
        intro p hp
        rcases List.mem_filterMap.mp hp with ⟨q, hq, hor⟩
        rcases origPos_leaf (singleAssign 1 ε₁) hres1 (List.mem_filter.mp hq).1 with ⟨p', v, pol, hor', _, hsubq, hsubp, _⟩
        rw [hor] at hor'; cases hor'
        rcases (mem_leavesOf_iff 0 T1' q).mp hq with ⟨_, hsq⟩
        rw [hsq] at hsubq; cases hsubq
        exact (mem_leavesOf_iff 0 T p).mpr ⟨pol, hsubp⟩
      have hmap_len : ((T1'.leavesOf 0).filterMap (origPos (singleAssign 1 ε₁) T)).length = T1'.varCount 0 := by
        rw [← leavesOf_length]
        have aux : ∀ ls : List Pos, (∀ q ∈ ls, (origPos (singleAssign 1 ε₁) T q).isSome = true) →
            (ls.filterMap (origPos (singleAssign 1 ε₁) T)).length = ls.length := by
          intro ls hall; induction ls with
          | nil => rfl
          | cons q qs ih =>
            have hq := hall q (by simp)
            cases ho : origPos (singleAssign 1 ε₁) T q with
            | none => simp [ho] at hq
            | some p => simp [ho, ih (fun q' hq' => hall q' (List.mem_cons_of_mem q hq'))]
        exact aux (T1'.leavesOf 0) (fun q hq => by
          rcases origPos_leaf (singleAssign 1 ε₁) hres1 (List.mem_filter.mp hq).1 with ⟨p, _, _, hor, _, _, _, _⟩
          simp [hor])
      have hmap_nd : ((T1'.leavesOf 0).filterMap (origPos (singleAssign 1 ε₁) T)).Nodup := by
        have aux : ∀ ls : List Pos, ls.Nodup → (ls.filterMap (origPos (singleAssign 1 ε₁) T)).Nodup := by
          intro ls hnd'; induction ls with
          | nil => exact List.nodup_nil
          | cons q qs ih =>
            rcases List.nodup_cons.mp hnd' with ⟨hnot, hndq⟩
            cases ho : origPos (singleAssign 1 ε₁) T q with
            | none => simpa [ho] using ih hndq
            | some p =>
              simp only [List.filterMap_cons, ho]
              refine List.nodup_cons.mpr ⟨?_, ih hndq⟩
              intro hm; rcases List.mem_filterMap.mp hm with ⟨q', hq', ho'⟩
              have := origPos_inj (singleAssign 1 ε₁) T ho ho'; subst this; exact hnot hq'
        exact aux (T1'.leavesOf 0) (T1'.leavesOf_nodup 0)
      have hnd_all := list_nodup_append hmap_nd hnd (fun p hp1 hp2 => by
        rcases List.mem_filterMap.mp hp1 with ⟨q, hq, hor⟩
        exact hdel p hp2 ((survivingLeaves_mem_iff (singleAssign 1 ε₁) hres1 p).mpr ⟨q, (List.mem_filter.mp hq).1, hor⟩))
      have hlen_le := list_length_le_of_subset_nodup hnd_all (fun p hp => by
        rcases List.mem_append.mp hp with ha | hb
        · exact hmap_sub p ha
        · exact hsub p hb)
      rw [List.length_append, hmap_len, leavesOf_length] at hlen_le
      simpa using hlen_le
    omega
  have hex_cherry : ∃ pv pt pav dv t polt,
      pv ∈ T.leavesOf 1 ∧ pt ∈ T.leavesOf t ∧
      t ≠ 0 ∧ t ≠ 1 ∧ t ≠ 2 ∧
      pv = pav ++ [dv] ∧ pt = pav ++ [!dv] ∧
      T.subAt pt = some (.lit t polt) := by
    by_cases h10 : s11 ∈ T.leavesOf 0
    · have h20 : s12 ∉ T.leavesOf 0 := fun h => hnot_both_0 ⟨h10, h⟩
      rcases (mem_leafPos_iff T s12).mp hs12l with ⟨t, polt, hsubt⟩
      have ht0 : t ≠ 0 := fun h => h20 ((mem_leavesOf_iff 0 T s12).mpr ⟨polt, h ▸ hsubt⟩)
      have ht1 : t ≠ 1 := fun h => hs12_n1 ((mem_leavesOf_iff 1 T s12).mpr ⟨polt, h ▸ hsubt⟩)
      have ht2 : t ≠ 2 := fun h => hs12_n2 ((mem_leavesOf_iff 2 T s12).mpr ⟨polt, h ▸ hsubt⟩)
      obtain ⟨pav, dv, _, _, _, hpv, _, _, _⟩ :=
        absorbVal_isSome_of_size_ge_two (by omega : 2 ≤ T.size) (List.mem_filter.mp hp12).1
      rw [hpv, sibPos_append] at hs12; cases hs12
      exact ⟨p12, pav ++ [!dv], pav, dv, t, polt, hp12, (mem_leavesOf_iff t T _).mpr ⟨polt, hsubt⟩,
        ht0, ht1, ht2, hpv, rfl, hsubt⟩
    · rcases (mem_leafPos_iff T s11).mp hs11l with ⟨t, polt, hsubt⟩
      have ht0 : t ≠ 0 := fun h => h10 ((mem_leavesOf_iff 0 T s11).mpr ⟨polt, h ▸ hsubt⟩)
      have ht1 : t ≠ 1 := fun h => hs11_n1 ((mem_leavesOf_iff 1 T s11).mpr ⟨polt, h ▸ hsubt⟩)
      have ht2 : t ≠ 2 := fun h => hs11_n2 ((mem_leavesOf_iff 2 T s11).mpr ⟨polt, h ▸ hsubt⟩)
      obtain ⟨pav, dv, _, _, _, hpv, _, _, _⟩ :=
        absorbVal_isSome_of_size_ge_two (by omega : 2 ≤ T.size) (List.mem_filter.mp hp11).1
      rw [hpv, sibPos_append] at hs11; cases hs11
      exact ⟨p11, pav ++ [!dv], pav, dv, t, polt, hp11, (mem_leavesOf_iff t T _).mpr ⟨polt, hsubt⟩,
        ht0, ht1, ht2, hpv, rfl, hsubt⟩
  rcases hex_cherry with ⟨pv, pt, pav, dv, t, polt, hpv1, hpt, ht0, ht1, ht2, hpv_eq, hpt_eq, hsubt⟩

  obtain ⟨ε₀, T19, p01, p02, _, s01, s02, hres0, hT19sz, hp01, hp02, _, _, _, _, _, _, _,
      hs01, hs02, _, _, _, _, _, _, hsurv0, _, _, hT19c1, hT19c2, _, _⟩ :=
    r9_tight_var3_spec hT hmin hsz hc0 (m₁ := 1) (m₂ := 2) rfl rfl (by decide) (by decide)
  have hnot_s0 : ∀ (p0 s0 : Pos), p0 ∈ T.leavesOf 0 → sibPos p0 = some s0 → pv ≠ s0 ∧ pt ≠ s0 := by
    intro p0 s0 hp0 hs0
    obtain ⟨pa0, d0, _, _, _, hp0eq, _, _, _⟩ :=
      absorbVal_isSome_of_size_ge_two (by omega : 2 ≤ T.size) (List.mem_filter.mp hp0).1
    rw [hp0eq, sibPos_append] at hs0; cases hs0
    constructor <;> intro heq
    · have hsp : sibPos pv = some pt := by rw [hpv_eq, hpt_eq, sibPos_append]
      rw [heq, sibPos_append] at hsp; simp only [Bool.not_not, Option.some.injEq] at hsp
      have : pt = p0 := by rw [← hsp, hp0eq]
      rw [this] at hsubt; rcases (mem_leavesOf_iff 0 T p0).mp hp0 with ⟨_, hs⟩
      rw [hsubt] at hs; cases hs; exact ht0 rfl
    · have hsp : sibPos pt = some pv := by rw [hpt_eq, hpv_eq, sibPos_append]; simp
      rw [heq, sibPos_append] at hsp; simp only [Bool.not_not, Option.some.injEq] at hsp
      have : pv = p0 := by rw [← hsp, hp0eq]
      rcases (mem_leavesOf_iff 1 T pv).mp hpv1 with ⟨_, hs1⟩
      rcases (mem_leavesOf_iff 0 T p0).mp hp0 with ⟨_, hs0'⟩
      rw [this, hs0'] at hs1; cases hs1
  have ⟨hpv_n01, hpt_n01⟩ := hnot_s0 p01 s01 hp01 hs01
  have ⟨hpv_n02, hpt_n02⟩ := hnot_s0 p02 s02 hp02 hs02
  have hpv_n0 : pv ∉ T.leavesOf 0 := fun h => by
    rcases (mem_leavesOf_iff 1 T pv).mp hpv1 with ⟨_, h1⟩
    rcases (mem_leavesOf_iff 0 T pv).mp h with ⟨_, h0⟩; rw [h1] at h0; cases h0
  have hpt_n0 : pt ∉ T.leavesOf 0 := fun h => by
    rcases (mem_leavesOf_iff 0 T pt).mp h with ⟨_, h0⟩; rw [hsubt] at h0; cases h0; exact ht0 rfl
  have hpv_surv0 := hsurv0 pv (List.mem_filter.mp hpv1).1 hpv_n0 hpv_n01 hpv_n02
  have hpt_surv0 := hsurv0 pt (List.mem_filter.mp hpt).1 hpt_n0 hpt_n01 hpt_n02
  rcases (survivingLeaves_mem_iff (singleAssign 0 ε₀) hres0 pv).mp hpv_surv0 with ⟨qv, hqv, horqv⟩
  rcases (survivingLeaves_mem_iff (singleAssign 0 ε₀) hres0 pt).mp hpt_surv0 with ⟨qt, hqt, horqt⟩
  obtain ⟨qav, hqveq, hqteq, _, _, _, _⟩ :=
    cherry_preserved_of_both_survive (singleAssign 0 ε₀) hres0 hqv hqt (hpv_eq ▸ horqv) (hpt_eq ▸ horqt)
  have hqv1 : qv ∈ T19.leavesOf 1 := by
    rcases origPos_leaf (singleAssign 0 ε₀) hres0 hqv with ⟨p', v', pol', hor', _, hsubq', hsubp', _⟩
    rw [horqv] at hor'; cases hor'
    rcases (mem_leavesOf_iff 1 T pv).mp hpv1 with ⟨_, hspv⟩
    rw [hspv] at hsubp'; cases hsubp'
    exact (mem_leavesOf_iff 1 T19 qv).mpr ⟨pol', hsubq'⟩
  have hqtt : qt ∈ T19.leavesOf t := by
    rcases origPos_leaf (singleAssign 0 ε₀) hres0 hqt with ⟨p', v', pol', hor', _, hsubq', hsubp', _⟩
    rw [horqt] at hor'; cases hor'; rw [hsubt] at hsubp'; cases hsubp'
    exact (mem_leavesOf_iff t T19 qt).mpr ⟨polt, hsubq'⟩

  have hT19eval : T19.eval = fnRestrict (singleAssign 0 ε₀) r9 := by
    funext env
    have h := eval_restrict (singleAssign 0 ε₀) T env
    rw [hres0, hT] at h; exact h
  have hnc17 : ¬ IsConstant (fnRestrict (singleAssign 2 (!ε₀)) T19.eval) := by
    rintro ⟨b, hb⟩
    have h0 := hb (fun _ => false); have h1 := hb (fun _ => true)
    cases ε₀ <;>
      simp only [hT19eval, fnRestrict, applyAssign, singleAssign, r9_eval_eq, maj3Val, Fin.reduceEq,
        ↓reduceIte, Option.getD_some, Option.getD_none, Bool.not_false, Bool.not_true,
        Bool.and_false, Bool.and_true, Bool.or_false, Bool.or_true] at h0 h1 <;>
      simp_all
  obtain ⟨T17, hres17, hT17eval⟩ := restrict_eq_inr_of_not_const (singleAssign 2 (!ε₀)) T19 rfl hnc17
  have h17v0 : T17.varCount 0 = 0 := by
    have h19v0 := varCount_restrict_eq_zero_of_some (singleAssign 0 ε₀) 0 ε₀ (by simp [singleAssign]) T T19 hres0
    have := varCount_restrict_le (singleAssign 2 (!ε₀)) 0 T19 T17 hres17; omega
  have h17v2 : T17.varCount 2 = 0 :=
    varCount_restrict_eq_zero_of_some (singleAssign 2 (!ε₀)) 2 (!ε₀) (by simp [singleAssign]) T19 T17 hres17
  let T7 : Formula (Fin 7) := T17.mapVars r9ToK7Proj1 (fun _ => false)
  have hT7eval : T7.eval = k7 := by
    funext env
    simp only [T7, eval_mapVars, hT17eval, hT19eval, fnRestrict, applyAssign, singleAssign, r9_eval_eq, k7, r9ToK7Proj1,
      Bool.false_eq_true, ↓reduceIte,
      fin_val_0, fin_val_1, fin_val_2, fin_val_3, fin_val_4, fin_val_5, fin_val_6, fin_val_7, fin_val_8]
    cases ε₀ <;> cases env 0 <;> simp [maj3Val]
  have hT7sz : T7.size = T17.size := size_mapVars _ _ _
  have hT17ge17 : 17 ≤ T17.size := by
    have := formulaSize_le T7 hT7eval; rw [k7_formula_size, hT7sz] at this; exact this
  have hdel2 := size_add_deleted_le (singleAssign 2 (!ε₀)) hres17 (T19.leavesOf_nodup 2)
    (fun p hp => (List.mem_filter.mp hp).1)
    (fun p hp => by rcases (mem_leavesOf_iff 2 T19 p).mp hp with ⟨pol, hs⟩
                    exact not_mem_surviving_of_assigned (singleAssign 2 (!ε₀)) hres17 hs (b := !ε₀) (by simp [singleAssign]))
  rw [leavesOf_length, hT19c2, hT19sz] at hdel2
  have hT17sz : T17.size = 17 := by omega
  have hsurv17 := mem_surviving_of_tight_deleted (singleAssign 2 (!ε₀)) hres17 (T19.leavesOf_nodup 2)
    (fun p hp => (List.mem_filter.mp hp).1)
    (fun p hp => by rcases (mem_leavesOf_iff 2 T19 p).mp hp with ⟨pol, hs⟩
                    exact not_mem_surviving_of_assigned (singleAssign 2 (!ε₀)) hres17 hs (b := !ε₀) (by simp [singleAssign]))
    (by rw [leavesOf_length, hT19c2, hT19sz, hT17sz])
  have hqv_n2 : qv ∉ T19.leavesOf 2 := fun h => by
    rcases (mem_leavesOf_iff 1 T19 qv).mp hqv1 with ⟨_, h1⟩
    rcases (mem_leavesOf_iff 2 T19 qv).mp h with ⟨_, h2⟩; rw [h1] at h2; cases h2
  have hqt_n2 : qt ∉ T19.leavesOf 2 := fun h => by
    rcases (mem_leavesOf_iff t T19 qt).mp hqtt with ⟨_, h1⟩
    rcases (mem_leavesOf_iff 2 T19 qt).mp h with ⟨_, h2⟩; rw [h1] at h2; cases h2; exact ht2 rfl
  rcases (survivingLeaves_mem_iff (singleAssign 2 (!ε₀)) hres17 qv).mp (hsurv17 qv hqv hqv_n2) with ⟨rv, hrv, horrv⟩
  rcases (survivingLeaves_mem_iff (singleAssign 2 (!ε₀)) hres17 qt).mp (hsurv17 qt hqt hqt_n2) with ⟨rt, hrt, horrt⟩
  obtain ⟨rav, hrveq, hrteq, _, _, _, _⟩ :=
    cherry_preserved_of_both_survive (singleAssign 2 (!ε₀)) hres17 hrv hrt (hqveq ▸ horrv) (hqteq ▸ horrt)
  have hrv1 : rv ∈ T17.leavesOf 1 := by
    rcases origPos_leaf (singleAssign 2 (!ε₀)) hres17 hrv with ⟨p', v', pol', hor', _, hsubq', hsubp', _⟩
    rw [horrv] at hor'; cases hor'
    rcases (mem_leavesOf_iff 1 T19 qv).mp hqv1 with ⟨_, hsqv⟩
    rw [hsqv] at hsubp'; cases hsubp'
    exact (mem_leavesOf_iff 1 T17 rv).mpr ⟨pol', hsubq'⟩
  have hrtt : rt ∈ T17.leavesOf t := by
    rcases origPos_leaf (singleAssign 2 (!ε₀)) hres17 hrt with ⟨p', v', pol', hor', _, hsubq', hsubp', _⟩
    rw [horrt] at hor'; cases hor'
    rcases (mem_leavesOf_iff t T19 qt).mp hqtt with ⟨_, hsqt⟩
    rw [hsqt] at hsubp'; cases hsubp'
    exact (mem_leavesOf_iff t T17 rt).mpr ⟨pol', hsubq'⟩

  have hT7vc : ∀ w : Fin 9, w ≠ 0 → w ≠ 2 → T7.varCount (r9ToK7Proj1 w) = T17.varCount w := by
    intro w hw0 hw2
    have aux : ∀ S : Formula (Fin 9), S.varCount 0 = 0 → S.varCount 2 = 0 →
        (S.mapVars r9ToK7Proj1 (fun _ => false)).varCount (r9ToK7Proj1 w) = S.varCount w := by
      intro S; induction S with
      | lit u pol =>
        intro h0 h2; simp only [mapVars, varCount] at h0 h2 ⊢
        have hu0 : u ≠ 0 := by intro h; subst h; simp at h0
        have hu2 : u ≠ 2 := by intro h; subst h; simp at h2
        by_cases huw : u = w
        · subst huw; simp
        · have hne : r9ToK7Proj1 u ≠ r9ToK7Proj1 w := fun h => huw (r9ToK7Proj1_inj u w hu0 hu2 hw0 hw2 h)
          simp [huw, hne]
      | node _ l r ihl ihr => intro h0 h2; simp only [varCount] at h0 h2; simp [mapVars, varCount, ihl (by omega) (by omega), ihr (by omega) (by omega)]
    exact aux T17 h17v0 h17v2
  have hT7_le_T : ∀ w : Fin 9, w ≠ 0 → w ≠ 2 → T7.varCount (r9ToK7Proj1 w) ≤ T.varCount w := by
    intro w hw0 hw2
    rw [hT7vc w hw0 hw2]
    exact Nat.le_trans (varCount_restrict_le _ w T19 T17 hres17) (varCount_restrict_le _ w T T19 hres0)
  have hT7c0 : T7.varCount 0 ≤ 2 := by
    have := hT7vc 1 (by decide) (by decide)
    have hle := varCount_restrict_le (singleAssign 2 (!ε₀)) 1 T19 T17 hres17
    simp [r9ToK7Proj1] at this; omega
  let t7 : Fin 7 := r9ToK7Proj1 t
  have ht7_ne0 : t7 ≠ 0 := by
    fin_cases t <;> (try exact absurd rfl ht0) <;> (try exact absurd rfl ht1) <;> (try exact absurd rfl ht2) <;> decide
  have hrt_T7 : rt ∈ T7.leavesOf t7 := by
    rcases (mem_leavesOf_iff t T17 rt).mp hrtt with ⟨pol, hs⟩
    exact (mem_leavesOf_iff t7 T7 rt).mpr ⟨pol, by rw [subAt_mapVars_noflip, hs]; rfl⟩
  have hrv_T7 : rv ∈ T7.leavesOf 0 := by
    rcases (mem_leavesOf_iff 1 T17 rv).mp hrv1 with ⟨pol, hs⟩
    exact (mem_leavesOf_iff 0 T7 rv).mpr ⟨pol, by rw [subAt_mapVars_noflip, hs]; rfl⟩
  have ht7_pos : 1 ≤ T7.varCount t7 := by
    have := List.length_pos_of_mem hrt_T7; rw [leavesOf_length] at this; exact this

  by_cases ht7_1 : T7.varCount t7 = 1
  · have ht7_split : (t7 = 1 ∨ t7 = 2 ∨ t7 = 3) ∨ (t7 = 4 ∨ t7 = 5 ∨ t7 = 6) := by
      have aux : ∀ x : Fin 7, x ≠ 0 → (x = 1 ∨ x = 2 ∨ x = 3) ∨ (x = 4 ∨ x = 5 ∨ x = 6) := by
        intro x hx; fin_cases x
        · exact absurd rfl hx
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      exact aux t7 ht7_ne0
    rcases ht7_split with hY | hZ
    · have ⟨_, hZ10⟩ := k7_single_block_lower_Y T7 hT7eval hY ht7_1
      have h6 := hT7_le_T 6 (by decide) (by decide)
      have h7 := hT7_le_T 7 (by decide) (by decide)
      have h8 := hT7_le_T 8 (by decide) (by decide)
      simp [r9ToK7Proj1] at h6 h7 h8
      have := hle3 6; have := hle3 7; have := hle3 8; omega
    · have ⟨_, hY10⟩ := k7_single_block_lower_Z T7 hT7eval hZ ht7_1
      have h3 := hT7_le_T 3 (by decide) (by decide)
      have h4 := hT7_le_T 4 (by decide) (by decide)
      have h5 := hT7_le_T 5 (by decide) (by decide)
      simp [r9ToK7Proj1] at h3 h4 h5
      have := hle3 3; have := hle3 4; have := hle3 5; omega
  ·
    rcases (mem_leavesOf_iff t7 T7 rt).mp hrt_T7 with ⟨polrt, hsubrt⟩
    obtain ⟨pa', d', _, _, εt, hpd', _, _, habst⟩ :=
      absorbVal_isSome_of_size_ge_two (by omega : 2 ≤ T7.size) ((mem_leafPos_iff T7 rt).mpr ⟨t7, polrt, hsubrt⟩)
    rw [hrteq] at hpd'
    have hsp := splitLast_append rav (!dv); rw [hpd', splitLast_append] at hsp; cases hsp
    obtain ⟨T7', T6, hres6, _, hT6eval, hT6sz, hT6c0, _⟩ := k7_restrict_var_to_j6 T7 hT7eval t7 ht7_ne0 εt
    have hrv_del : rv ∉ survivingLeaves (singleAssign t7 εt) T7 T7' := by
      have hrv_in : rv ∈ T7.subtreeLeaves (rav ++ [!!dv]) := by
        simp only [Bool.not_not]
        exact (mem_subtreeLeaves_iff T7 (rav ++ [dv]) rv).mpr ⟨(List.mem_filter.mp hrv_T7).1, hrveq ▸ List.prefix_refl rv⟩
      exact sib_not_surviving_of_assign_absorb hres6 hsubrt hrteq habst (by simp [singleAssign]) rv hrv_in
    have hrv_nt7 : rv ∉ T7.leavesOf t7 := fun h => by
      rcases (mem_leavesOf_iff 0 T7 rv).mp hrv_T7 with ⟨_, h0⟩
      rcases (mem_leavesOf_iff t7 T7 rv).mp h with ⟨_, h1⟩
      rw [h0] at h1; injection h1 with heq; injection heq with h0t _; exact ht7_ne0 h0t.symm
    have hdel6 := size_add_deleted_le (singleAssign t7 εt) hres6
      (List.nodup_cons.mpr ⟨hrv_nt7, T7.leavesOf_nodup t7⟩)
      (fun p hp => by rcases List.mem_cons.mp hp with rfl | h; exact (List.mem_filter.mp hrv_T7).1; exact (List.mem_filter.mp h).1)
      (fun p hp => by
        rcases List.mem_cons.mp hp with rfl | h
        · exact hrv_del
        · rcases (mem_leavesOf_iff t7 T7 p).mp h with ⟨pol, hs⟩
          exact not_mem_surviving_of_assigned (singleAssign t7 εt) hres6 hs (b := εt) (by simp [singleAssign]))
    rw [List.length_cons, leavesOf_length] at hdel6
    have hdrop0 := varCount_drop_one_of_deleted hres6 hrv_T7 hrv_del
    cases εt
    · simp only [Bool.false_eq_true, ↓reduceIte] at hT6eval
      have hc0_pos : 1 ≤ T6.varCount 0 :=
        varCount_pos_of_dependsOn (i := 0) ⟨fin6Env false true true false false false, by decide⟩ T6 hT6eval
      have h15 := j6_single_a_lower T6 hT6eval (by omega)
      omega
    · simp only [↓reduceIte] at hT6eval
      have hc0_pos : 1 ≤ T6.varCount 0 :=
        varCount_pos_of_dependsOn (i := 0) ⟨fin6Env false false false true true false, by decide⟩ T6 hT6eval
      have h15 := j6d_single_a_lower T6 hT6eval (by omega)
      omega



theorem sibPos_sym {a b : Pos} (hab : sibPos a = some b) : sibPos b = some a := by
  cases hsp : splitLast a with
  | none => simp [sibPos, hsp] at hab
  | some pad =>
    simp only [sibPos, hsp] at hab
    cases hab
    rw [sibPos_append]
    simp [(splitLast_eq_some_iff a pad.1 pad.2).mp hsp]

theorem leavesOf_disj {α : Type} [DecidableEq α] {T : Formula α} {a b : α} {p : Pos}
    (hne : a ≠ b) (ha : p ∈ T.leavesOf a) (hb : p ∈ T.leavesOf b) : False := by
  rcases (mem_leavesOf_iff a T p).mp ha with ⟨_, hsa⟩
  rcases (mem_leavesOf_iff b T p).mp hb with ⟨_, hsb⟩
  rw [hsa] at hsb; cases hsb; exact hne rfl

private theorem r9_block0_claim1 {T : Formula (Fin 9)} (hge2 : 2 ≤ T.size)
    {x y w : Fin 9} {εx εw : Bool} {T'w : Formula (Fin 9)}
    {pxy pxw pxm sxy pyx pyw pym syx swx swy : Pos}
    (_hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w)
    (hresw : T.restrict (singleAssign w εw) = .inr T'w)
    (hpxy : pxy ∈ T.leavesOf x) (hpxm : pxm ∈ T.leavesOf x)
    (hpyx : pyx ∈ T.leavesOf y) (hpym : pym ∈ T.leavesOf y)
    (hpy_ne : pyx ≠ pym)
    (haxy : T.absorbVal pxy = some εx) (haxm : T.absorbVal pxm = some (!εx))
    (hsxy : sibPos pxy = some sxy) (hsyx : sibPos pyx = some syx)
    (hsxy_y : sxy ∈ T.leavesOf y) (hsyx_x : syx ∈ T.leavesOf x)
    (hallx : ∀ r ∈ T.leavesOf x, r = pxy ∨ r = pxw ∨ r = pxm)
    (hally : ∀ r ∈ T.leavesOf y, r = pyx ∨ r = pyw ∨ r = pym)
    (hpw1_ex : ∃ pw1 ∈ T.leavesOf w, sibPos pw1 = some swx)
    (hpw2_ex : ∃ pw2 ∈ T.leavesOf w, sibPos pw2 = some swy)
    (hsxw_ex : ∃ s_xw ∈ T.leavesOf w, sibPos pxw = some s_xw)
    (hsyw_ex : ∃ s_yw ∈ T.leavesOf w, sibPos pyw = some s_yw)
    (hsurvw : ∀ r ∈ T.leafPos, r ∉ T.leavesOf w → r ≠ swx → r ≠ swy → r ∈ survivingLeaves (singleAssign w εw) T T'w)
    (hT'wax : ∀ q ∈ T'w.leavesOf x, T'w.absorbVal q = some εw) :
    sxy = pyx := by
  rcases hpw1_ex with ⟨pw1, hpw1, hswx⟩
  rcases hpw2_ex with ⟨pw2, hpw2, hswy⟩
  rcases hsxw_ex with ⟨sxw, hsxw_w, hpxw_s⟩
  rcases hsyw_ex with ⟨syw, hsyw_w, hpyw_s⟩
  rcases hally sxy hsxy_y with heq1 | heq2 | heq3
  · exact heq1
  · exfalso
    rw [heq2] at hsxy
    have h1 := sibPos_sym hsxy; rw [hpyw_s] at h1; cases h1
    exact leavesOf_disj hxw hpxy hsyw_w
  · exfalso
    rw [heq3] at hsxy
    have hsyx_eq : syx = pxm := by
      rcases hallx syx hsyx_x with h1 | h2 | h3
      · rw [h1] at hsyx; have := sibPos_sym hsyx; rw [hsxy] at this; cases this
        exact absurd rfl hpy_ne
      · rw [h2] at hsyx; have := sibPos_sym hsyx; rw [hpxw_s] at this; cases this
        exact absurd hpyx (fun h => leavesOf_disj hyw h hsxw_w)
      · exact h3
    rw [hsyx_eq] at hsyx
    have hnot_sw : ∀ (r sr : Pos) (a b : Fin 9), a ≠ w → b ≠ w →
        r ∈ T.leavesOf a → sr ∈ T.leavesOf b → sibPos r = some sr →
        r ∈ survivingLeaves (singleAssign w εw) T T'w := by
      intro r sr a b haw hbw hra hsrb hrsr
      refine hsurvw r (List.mem_filter.mp hra).1 (fun hw => leavesOf_disj haw hra hw) ?_ ?_
      · intro heq; rw [← heq] at hswx
        have h1 := sibPos_sym hswx; rw [hrsr] at h1; cases h1
        exact leavesOf_disj hbw hsrb hpw1
      · intro heq; rw [← heq] at hswy
        have h1 := sibPos_sym hswy; rw [hrsr] at h1; cases h1
        exact leavesOf_disj hbw hsrb hpw2
    have hpxy_s := hnot_sw pxy pym x y hxw hyw hpxy hpym hsxy
    have hpym_s := hnot_sw pym pxy y x hyw hxw hpym hpxy (sibPos_sym hsxy)
    have hpyx_s := hnot_sw pyx pxm y x hyw hxw hpyx hpxm hsyx
    have hpxm_s := hnot_sw pxm pyx x y hxw hyw hpxm hpyx (sibPos_sym hsyx)
    rcases (survivingLeaves_mem_iff (singleAssign w εw) hresw pxy).mp hpxy_s with ⟨q1, hq1, hor1⟩
    rcases (survivingLeaves_mem_iff (singleAssign w εw) hresw pym).mp hpym_s with ⟨q2, hq2, hor2⟩
    rcases (survivingLeaves_mem_iff (singleAssign w εw) hresw pxm).mp hpxm_s with ⟨q3, hq3, hor3⟩
    rcases (survivingLeaves_mem_iff (singleAssign w εw) hresw pyx).mp hpyx_s with ⟨q4, hq4, hor4⟩
    obtain ⟨pa1, d1, _, _, _, hpd1, _, _, _⟩ := absorbVal_isSome_of_size_ge_two hge2 (List.mem_filter.mp hpxy).1
    rw [hpd1, sibPos_append] at hsxy; cases hsxy
    obtain ⟨_, _, _, _, _, haq1, _⟩ :=
      cherry_preserved_of_both_survive (singleAssign w εw) hresw hq1 hq2 (hpd1 ▸ hor1) hor2
    obtain ⟨pa3, d3, _, _, _, hpd3, _, _, _⟩ := absorbVal_isSome_of_size_ge_two hge2 (List.mem_filter.mp hpxm).1
    have hspxm := sibPos_sym hsyx
    rw [hpd3, sibPos_append] at hspxm; cases hspxm
    obtain ⟨_, _, _, _, _, haq3, _⟩ :=
      cherry_preserved_of_both_survive (singleAssign w εw) hresw hq3 hq4 (hpd3 ▸ hor3) hor4
    have hq1x : q1 ∈ T'w.leavesOf x := by
      rcases origPos_leaf (singleAssign w εw) hresw hq1 with ⟨p', v', pol', hor', _, hsubq', hsubp', _⟩
      rw [hor1] at hor'; cases hor'
      rcases (mem_leavesOf_iff x T pxy).mp hpxy with ⟨_, hsp⟩; rw [hsp] at hsubp'; cases hsubp'
      exact (mem_leavesOf_iff x T'w q1).mpr ⟨pol', hsubq'⟩
    have hq3x : q3 ∈ T'w.leavesOf x := by
      rcases origPos_leaf (singleAssign w εw) hresw hq3 with ⟨p', v', pol', hor', _, hsubq', hsubp', _⟩
      rw [hor3] at hor'; cases hor'
      rcases (mem_leavesOf_iff x T pxm).mp hpxm with ⟨_, hsp⟩; rw [hsp] at hsubp'; cases hsubp'
      exact (mem_leavesOf_iff x T'w q3).mpr ⟨pol', hsubq'⟩
    have h1 := hT'wax q1 hq1x
    have h3 := hT'wax q3 hq3x
    rw [haq1, ← hpd1, haxy] at h1
    rw [haq3, ← hpd3, haxm] at h3
    rw [← h1] at h3; cases εx <;> cases h3

private theorem r9_block0_claim2 {T : Formula (Fin 9)} (hge2 : 2 ≤ T.size)
    {x y z : Fin 9} {εx εy εz : Bool} {T'y T'z : Formula (Fin 9)}
    {pxy pxz pxm pyx pyz pym pzx pzy pzm : Pos}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hresy : T.restrict (singleAssign y εy) = .inr T'y)
    (hresz : T.restrict (singleAssign z εz) = .inr T'z)
    (hpxy : pxy ∈ T.leavesOf x) (hpxz : pxz ∈ T.leavesOf x) (hpxm : pxm ∈ T.leavesOf x)
    (hpyx : pyx ∈ T.leavesOf y) (hpyz : pyz ∈ T.leavesOf y) (_hpym : pym ∈ T.leavesOf y)
    (hpzx : pzx ∈ T.leavesOf z) (hpzy : pzy ∈ T.leavesOf z) (_hpzm : pzm ∈ T.leavesOf z)
    (hpxy_z : pxy ≠ pxz) (hpxy_m : pxy ≠ pxm) (hpxz_m : pxz ≠ pxm)
    (hpyx_z : pyx ≠ pyz) (_hpyx_m : pyx ≠ pym) (_hpyz_m : pyz ≠ pym)
    (hpzx_y : pzx ≠ pzy) (_hpzx_m : pzx ≠ pzm) (_hpzy_m : pzy ≠ pzm)
    (haxy : T.absorbVal pxy = some εx) (haxz : T.absorbVal pxz = some εx) (haxm : T.absorbVal pxm = some (!εx))
    (hs_xy : sibPos pxy = some pyx) (hs_xz : sibPos pxz = some pzx) (hs_yz : sibPos pyz = some pzy)
    (hsurvy : ∀ r ∈ T.leafPos, r ∉ T.leavesOf y → r ≠ pxy → r ≠ pzy → r ∈ survivingLeaves (singleAssign y εy) T T'y)
    (hsurvz : ∀ r ∈ T.leafPos, r ∉ T.leavesOf z → r ≠ pxz → r ≠ pyz → r ∈ survivingLeaves (singleAssign z εz) T T'z)
    (hT'yax : ∀ q ∈ T'y.leavesOf x, T'y.absorbVal q = some εy)
    (hT'zax : ∀ q ∈ T'z.leavesOf x, T'z.absorbVal q = some εz) :
    ∃ u, (T.subtreeLeaves u).length = 3 ∧
      pxm ∈ T.subtreeLeaves u ∧ pyz ∈ T.subtreeLeaves u ∧ pzy ∈ T.subtreeLeaves u ∧
      (∀ r ∈ T.subtreeLeaves u, r = pxm ∨ r = pyz ∨ r = pzy) := by
  obtain ⟨pa, d, _, S, _, hpd, _, hsib, _⟩ := absorbVal_isSome_of_size_ge_two hge2 (List.mem_filter.mp hpxm).1
  have hS_col_y : ∃ b, S.restrict (singleAssign y εy) = .inl b := by
    cases hSr : S.restrict (singleAssign y εy) with
    | inl b => exact ⟨b, rfl⟩
    | inr S' =>
      exfalso
      have hpxz_s : pxz ∈ survivingLeaves (singleAssign y εy) T T'y :=
        hsurvy pxz (List.mem_filter.mp hpxz).1 (fun h => leavesOf_disj hxy hpxz h) hpxy_z.symm (fun h => leavesOf_disj hxz hpxz (h ▸ hpzy))
      have hpzx_s : pzx ∈ survivingLeaves (singleAssign y εy) T T'y :=
        hsurvy pzx (List.mem_filter.mp hpzx).1 (fun h => leavesOf_disj hyz.symm hpzx h)
          (fun h => leavesOf_disj hxz.symm hpzx (h ▸ hpxy)) hpzx_y
      have hpxm_s : pxm ∈ survivingLeaves (singleAssign y εy) T T'y :=
        hsurvy pxm (List.mem_filter.mp hpxm).1 (fun h => leavesOf_disj hxy hpxm h) hpxy_m.symm (fun h => leavesOf_disj hxz hpxm (h ▸ hpzy))
      rcases (survivingLeaves_mem_iff (singleAssign y εy) hresy pxz).mp hpxz_s with ⟨q1, hq1, hor1⟩
      rcases (survivingLeaves_mem_iff (singleAssign y εy) hresy pzx).mp hpzx_s with ⟨q2, hq2, hor2⟩
      rcases (survivingLeaves_mem_iff (singleAssign y εy) hresy pxm).mp hpxm_s with ⟨qm, hqm, horm⟩
      obtain ⟨pa1, d1, _, _, _, hpd1, _, _, _⟩ := absorbVal_isSome_of_size_ge_two hge2 (List.mem_filter.mp hpxz).1
      rw [hpd1, sibPos_append] at hs_xz; injection hs_xz with hpzx_eq
      obtain ⟨_, _, _, _, _, haq1, _⟩ :=
        cherry_preserved_of_both_survive (singleAssign y εy) hresy hq1 hq2 (hpd1 ▸ hor1) (hpzx_eq ▸ hor2)
      obtain ⟨_, _, _, _, _, _, haqm⟩ :=
        unexposed_leaf_spec (singleAssign y εy) hresy hqm horm hpd hsib hSr
      have hq1x : q1 ∈ T'y.leavesOf x := by
        rcases origPos_leaf (singleAssign y εy) hresy hq1 with ⟨p', v', pol', hor', _, hsubq', hsubp', _⟩
        rw [hor1] at hor'; cases hor'
        rcases (mem_leavesOf_iff x T pxz).mp hpxz with ⟨_, hsp⟩; rw [hsp] at hsubp'; cases hsubp'
        exact (mem_leavesOf_iff x T'y q1).mpr ⟨pol', hsubq'⟩
      have hqmx : qm ∈ T'y.leavesOf x := by
        rcases origPos_leaf (singleAssign y εy) hresy hqm with ⟨p', v', pol', hor', _, hsubq', hsubp', _⟩
        rw [horm] at hor'; cases hor'
        rcases (mem_leavesOf_iff x T pxm).mp hpxm with ⟨_, hsp⟩; rw [hsp] at hsubp'; cases hsubp'
        exact (mem_leavesOf_iff x T'y qm).mpr ⟨pol', hsubq'⟩
      have h1 := hT'yax q1 hq1x
      have hm := hT'yax qm hqmx
      rw [haq1, ← hpd1, haxz] at h1
      rw [haqm, haxm] at hm
      rw [← h1] at hm; cases εx <;> cases hm
  have hS_col_z : ∃ b, S.restrict (singleAssign z εz) = .inl b := by
    cases hSr : S.restrict (singleAssign z εz) with
    | inl b => exact ⟨b, rfl⟩
    | inr S' =>
      exfalso
      have hpxy_s : pxy ∈ survivingLeaves (singleAssign z εz) T T'z :=
        hsurvz pxy (List.mem_filter.mp hpxy).1 (fun h => leavesOf_disj hxz hpxy h) hpxy_z (fun h => leavesOf_disj hxy hpxy (h ▸ hpyz))
      have hpyx_s : pyx ∈ survivingLeaves (singleAssign z εz) T T'z :=
        hsurvz pyx (List.mem_filter.mp hpyx).1 (fun h => leavesOf_disj hyz hpyx h)
          (fun h => leavesOf_disj hxy.symm hpyx (h ▸ hpxz)) hpyx_z
      have hpxm_s : pxm ∈ survivingLeaves (singleAssign z εz) T T'z :=
        hsurvz pxm (List.mem_filter.mp hpxm).1 (fun h => leavesOf_disj hxz hpxm h) hpxz_m.symm (fun h => leavesOf_disj hxy hpxm (h ▸ hpyz))
      rcases (survivingLeaves_mem_iff (singleAssign z εz) hresz pxy).mp hpxy_s with ⟨q1, hq1, hor1⟩
      rcases (survivingLeaves_mem_iff (singleAssign z εz) hresz pyx).mp hpyx_s with ⟨q2, hq2, hor2⟩
      rcases (survivingLeaves_mem_iff (singleAssign z εz) hresz pxm).mp hpxm_s with ⟨qm, hqm, horm⟩
      obtain ⟨pa1, d1, _, _, _, hpd1, _, _, _⟩ := absorbVal_isSome_of_size_ge_two hge2 (List.mem_filter.mp hpxy).1
      rw [hpd1, sibPos_append] at hs_xy; injection hs_xy with hpyx_eq
      obtain ⟨_, _, _, _, _, haq1, _⟩ :=
        cherry_preserved_of_both_survive (singleAssign z εz) hresz hq1 hq2 (hpd1 ▸ hor1) (hpyx_eq ▸ hor2)
      obtain ⟨_, _, _, _, _, _, haqm⟩ :=
        unexposed_leaf_spec (singleAssign z εz) hresz hqm horm hpd hsib hSr
      have hq1x : q1 ∈ T'z.leavesOf x := by
        rcases origPos_leaf (singleAssign z εz) hresz hq1 with ⟨p', v', pol', hor', _, hsubq', hsubp', _⟩
        rw [hor1] at hor'; cases hor'
        rcases (mem_leavesOf_iff x T pxy).mp hpxy with ⟨_, hsp⟩; rw [hsp] at hsubp'; cases hsubp'
        exact (mem_leavesOf_iff x T'z q1).mpr ⟨pol', hsubq'⟩
      have hqmx : qm ∈ T'z.leavesOf x := by
        rcases origPos_leaf (singleAssign z εz) hresz hqm with ⟨p', v', pol', hor', _, hsubq', hsubp', _⟩
        rw [horm] at hor'; cases hor'
        rcases (mem_leavesOf_iff x T pxm).mp hpxm with ⟨_, hsp⟩; rw [hsp] at hsubp'; cases hsubp'
        exact (mem_leavesOf_iff x T'z qm).mpr ⟨pol', hsubq'⟩
      have h1 := hT'zax q1 hq1x
      have hm := hT'zax qm hqmx
      rw [haq1, ← hpd1, haxy] at h1
      rw [haqm, haxm] at hm
      rw [← h1] at hm; cases εx <;> cases hm
  rcases hS_col_y with ⟨by', hSy⟩
  rcases hS_col_z with ⟨bz', hSz⟩
  have hS_sub : ∀ r ∈ T.subtreeLeaves (pa ++ [!d]), r = pyz ∨ r = pzy := by
    intro r hr
    rcases (mem_subtreeLeaves_iff T (pa ++ [!d]) r).mp hr with ⟨hrl, hrp⟩
    have hny := not_mem_surviving_of_const_ancestor (singleAssign y εy) hresy hsib hSy hrp
    have hnz := not_mem_surviving_of_const_ancestor (singleAssign z εz) hresz hsib hSz hrp
    have hEy : r ∈ T.leavesOf y ∨ r = pxy ∨ r = pzy :=
      Classical.byContradiction fun hnot => hny (hsurvy r hrl (fun h => hnot (Or.inl h))
        (fun h => hnot (Or.inr (Or.inl h))) (fun h => hnot (Or.inr (Or.inr h))))
    have hEz : r ∈ T.leavesOf z ∨ r = pxz ∨ r = pyz :=
      Classical.byContradiction fun hnot => hnz (hsurvz r hrl (fun h => hnot (Or.inl h))
        (fun h => hnot (Or.inr (Or.inl h))) (fun h => hnot (Or.inr (Or.inr h))))
    rcases hEy with hy | rfl | rfl
    · rcases hEz with hz | rfl | rfl
      · exact absurd hz (fun h => leavesOf_disj hyz hy h)
      · exact absurd hy (fun h => leavesOf_disj hxy hpxz h)
      · exact Or.inl rfl
    · rcases hEz with hz | hEq | rfl
      · exact absurd hz (fun h => leavesOf_disj hxz hpxy h)
      · exact absurd hEq hpxy_z
      · exact absurd hpyz (fun h => leavesOf_disj hxy hpxy h)
    · exact Or.inr rfl
  have hS_pos : 1 ≤ (T.subtreeLeaves (pa ++ [!d])).length := by rw [subtreeLeaves_length hsib]; exact S.size_pos
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, r₀ ∈ T.subtreeLeaves (pa ++ [!d]) := by
    cases hl : T.subtreeLeaves (pa ++ [!d]) with
    | nil => simp [hl] at hS_pos
    | cons a _ => exact ⟨a, by simp⟩
  obtain ⟨payz, dyz, _, _, _, hpyz_eq, _, _, _⟩ := absorbVal_isSome_of_size_ge_two hge2 (List.mem_filter.mp hpyz).1
  rw [hpyz_eq, sibPos_append] at hs_yz; injection hs_yz with hpzy_eq
  have hS_pref_payz : pa ++ [!d] <+: payz := by
    rcases hS_sub r₀ hr₀ with rfl | rfl
    · have hne : pa ++ [!d] ≠ payz ++ [dyz] := by
        intro heq
        have h1 : sibPos (pa ++ [!d]) = some pxm := by rw [hpd, sibPos_append]; simp
        rw [heq, sibPos_append] at h1; injection h1 with hEq
        exact leavesOf_disj hxz hpxm (hEq ▸ hpzy_eq ▸ hpzy)
      exact prefix_parent_of_strict_prefix (hpyz_eq ▸ ((mem_subtreeLeaves_iff T _ _).mp hr₀).2) hne
    · have hne : pa ++ [!d] ≠ payz ++ [!dyz] := by
        intro heq
        have h1 : sibPos (pa ++ [!d]) = some pxm := by rw [hpd, sibPos_append]; simp
        rw [heq, sibPos_append] at h1; simp only [Bool.not_not, Option.some.injEq] at h1
        exact leavesOf_disj hxy hpxm (h1 ▸ hpyz_eq ▸ hpyz)
      exact prefix_parent_of_strict_prefix (hpzy_eq ▸ ((mem_subtreeLeaves_iff T _ _).mp hr₀).2) hne
  have hpyz_in_S : pyz ∈ T.subtreeLeaves (pa ++ [!d]) :=
    (mem_subtreeLeaves_iff T _ _).mpr ⟨(List.mem_filter.mp hpyz).1, hpyz_eq ▸ prefix_trans hS_pref_payz ⟨[dyz], rfl⟩⟩
  have hpzy_in_S : pzy ∈ T.subtreeLeaves (pa ++ [!d]) :=
    (mem_subtreeLeaves_iff T _ _).mpr ⟨(List.mem_filter.mp hpzy).1, hpzy_eq ▸ prefix_trans hS_pref_payz ⟨[!dyz], rfl⟩⟩
  have hpa_sub : ∀ r ∈ T.subtreeLeaves pa, r = pxm ∨ r = pyz ∨ r = pzy := by
    intro r hr
    rcases (mem_subtreeLeaves_iff T pa r).mp hr with ⟨hrl, ⟨t, rfl⟩⟩
    cases t with
    | nil =>
      obtain ⟨op, l, r', hpa, _, _⟩ := subAt_parent_of_leaf (List.mem_filter.mp hpxm).1 hpd
      simp only [List.append_nil] at hrl
      rcases (mem_leafPos_iff T pa).mp hrl with ⟨_, _, hlit⟩
      rw [hpa] at hlit; cases hlit
    | cons b bs =>
      by_cases hbd : b = d
      · subst hbd
        have heq : pa ++ b :: bs = pxm := by
          rcases (mem_leavesOf_iff x T pxm).mp hpxm with ⟨_, hspxm⟩
          rcases (mem_leafPos_iff T (pa ++ b :: bs)).mp hrl with ⟨_, _, hsr⟩
          cases bs with
          | nil => exact hpd.symm
          | cons c cs =>
            have h1 := subAt_append T (pa ++ [b]) (c :: cs)
            rw [← hpd, hspxm] at h1; simp [subAt] at h1
            have h2 : pa ++ b :: c :: cs = pxm ++ (c :: cs) := by rw [hpd]; simp
            rw [h2, h1] at hsr; cases hsr
        exact Or.inl heq
      · have hbnd : b = !d := by cases b <;> cases d <;> (try rfl) <;> exact absurd rfl hbd
        subst hbnd
        have hrS : pa ++ (!d) :: bs ∈ T.subtreeLeaves (pa ++ [!d]) :=
          (mem_subtreeLeaves_iff T (pa ++ [!d]) _).mpr ⟨hrl, ⟨bs, by simp⟩⟩
        exact Or.inr (hS_sub _ hrS)
  have hpxm_in : pxm ∈ T.subtreeLeaves pa := (mem_subtreeLeaves_iff T pa pxm).mpr ⟨(List.mem_filter.mp hpxm).1, ⟨[d], hpd.symm⟩⟩
  have hpyz_in : pyz ∈ T.subtreeLeaves pa :=
    (mem_subtreeLeaves_iff T pa pyz).mpr ⟨(List.mem_filter.mp hpyz).1, prefix_trans ⟨[!d], rfl⟩ ((mem_subtreeLeaves_iff T _ _).mp hpyz_in_S).2⟩
  have hpzy_in : pzy ∈ T.subtreeLeaves pa :=
    (mem_subtreeLeaves_iff T pa pzy).mpr ⟨(List.mem_filter.mp hpzy).1, prefix_trans ⟨[!d], rfl⟩ ((mem_subtreeLeaves_iff T _ _).mp hpzy_in_S).2⟩
  have hnd3 : [pxm, pyz, pzy].Nodup := by
    refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h
      · exact leavesOf_disj hxy hpxm (h.symm ▸ hpyz)
      · exact leavesOf_disj hxz hpxm (h.symm ▸ hpzy)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      exact leavesOf_disj hyz hpyz (hm.symm ▸ hpzy)
  have hle1 := list_length_le_of_subset_nodup (l₂ := [pxm, pyz, pzy]) (T.subtreeLeaves_nodup pa) (fun r hr => by
    rcases hpa_sub r hr with rfl | rfl | rfl <;> simp)
  have hle2 := list_length_le_of_subset_nodup hnd3 (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> assumption)
  simp only [List.length_cons, List.length_nil] at hle1 hle2
  exact ⟨pa, by omega, hpxm_in, hpyz_in, hpzy_in, hpa_sub⟩




theorem r9_block0_triples {T : Formula (Fin 9)} (hT : T.eval = r9)
    (hmin : T.size = formulaSize r9) (hsz : T.size = 24)
    (hc0 : T.varCount 0 = 3) (hc1 : T.varCount 1 = 3) (hc2 : T.varCount 2 = 3) :
    ∃ (u₀ u₁ u₂ : Pos),
      (T.subtreeLeaves u₀).length = 3 ∧
      (T.subtreeLeaves u₁).length = 3 ∧
      (T.subtreeLeaves u₂).length = 3 ∧
      (∀ u ∈ [u₀, u₁, u₂], ∀ r ∈ T.subtreeLeaves u,
        r ∈ T.leavesOf 0 ∨ r ∈ T.leavesOf 1 ∨ r ∈ T.leavesOf 2) ∧
      (∀ r ∈ T.leavesOf 0 ++ T.leavesOf 1 ++ T.leavesOf 2,
        r ∈ T.subtreeLeaves u₀ ∨ r ∈ T.subtreeLeaves u₁ ∨ r ∈ T.subtreeLeaves u₂) := by
  have hge2 : 2 ≤ T.size := by omega

  have hblk_split : ∀ (x y z : Fin 9),
      T.varCount x = 3 → T.varCount y = 3 → T.varCount z = 3 →
      r9RestrictProj x y = 0 → r9RestrictProj x z = 1 →
      y ≠ x → z ≠ x → y ≠ z →
      ∃ (ε : Bool) (T' : Formula (Fin 9)) (py pz xmin sy sz : Pos),
        T.restrict (singleAssign x ε) = .inr T' ∧ T'.size = 19 ∧
        py ∈ T.leavesOf x ∧ pz ∈ T.leavesOf x ∧ xmin ∈ T.leavesOf x ∧
        py ≠ pz ∧ py ≠ xmin ∧ pz ≠ xmin ∧
        T.absorbVal py = some ε ∧ T.absorbVal pz = some ε ∧ T.absorbVal xmin = some (!ε) ∧
        sibPos py = some sy ∧ sibPos pz = some sz ∧
        sy ∈ T.leavesOf y ∧ sz ∈ T.leavesOf z ∧
        (∀ r ∈ T.leavesOf x, r = py ∨ r = pz ∨ r = xmin) ∧
        (∀ r ∈ T.leafPos, r ∉ T.leavesOf x → r ≠ sy → r ≠ sz → r ∈ survivingLeaves (singleAssign x ε) T T') ∧
        (∀ q ∈ T'.leavesOf y, T'.absorbVal q = some ε) ∧
        (∀ q ∈ T'.leavesOf z, T'.absorbVal q = some ε) := by
    intro x y z hcx hcy hcz hpy hpz hyx hzx hyz
    obtain ⟨ε, T', p₁, p₂, pmin, s₁, s₂, hres, hT'19, hp₁, hp₂, hpmin,
        hp₁₂, hp₁m, hp₂m, ha₁, ha₂, hamin, hs₁, hs₂, _, _, _, _, _,
        hallx, hsurv, _, _, hT'cy, hT'cz, hT'ay, hT'az⟩ :=
      r9_tight_var3_spec hT hmin hsz hcx hpy hpz hyx hzx


    have hmem_one : ∀ w : Fin 9, w ≠ x → T.varCount w = 3 → T'.varCount w = 2 →
        s₁ ∈ T.leavesOf w ∨ s₂ ∈ T.leavesOf w := by
      intro w hwx hcw hT'cw
      exact Classical.byContradiction fun hnot => by
        have h1 : s₁ ∉ T.leavesOf w := fun h => hnot (Or.inl h)
        have h2 : s₂ ∉ T.leavesOf w := fun h => hnot (Or.inr h)
        have hall_surv : ∀ r ∈ T.leavesOf w, r ∈ survivingLeaves (singleAssign x ε) T T' := by
          intro r hr
          refine hsurv r (List.mem_filter.mp hr).1 ?_ (fun h => h1 (h ▸ hr)) (fun h => h2 (h ▸ hr))
          intro hrx; rcases (mem_leavesOf_iff w T r).mp hr with ⟨_, hw⟩
          rcases (mem_leavesOf_iff x T r).mp hrx with ⟨_, hx⟩; rw [hw] at hx; cases hx; exact hwx rfl
        have hle := list_length_le_of_subset_nodup (T.leavesOf_nodup w)
          (fun r hr => by
            rcases (survivingLeaves_mem_iff (singleAssign x ε) hres r).mp (hall_surv r hr) with ⟨q, hq, hor⟩

            exact hr)

        have hexq : ∀ r ∈ T.leavesOf w, ∃ q ∈ T'.leavesOf w, origPos (singleAssign x ε) T q = some r := by
          intro r hr
          rcases (survivingLeaves_mem_iff (singleAssign x ε) hres r).mp (hall_surv r hr) with ⟨q, hq, hor⟩
          rcases origPos_leaf (singleAssign x ε) hres hq with ⟨r', v', pol', hor', _, hsubq', hsubp', _⟩
          rw [hor] at hor'; cases hor'
          rcases (mem_leavesOf_iff w T r).mp hr with ⟨_, hsw⟩
          rw [hsw] at hsubp'; cases hsubp'
          exact ⟨q, (mem_leavesOf_iff w T' q).mpr ⟨pol', hsubq'⟩, hor⟩
        open Classical in
        let f : Pos → Pos := fun r => if h : r ∈ T.leavesOf w then Classical.choose (hexq r h) else []
        have hle' := list_length_le_of_inj (T.leavesOf_nodup w) f
          (fun a b ha hb heq => by
            simp only [f, ha, hb, ↓reduceDIte] at heq
            have ha' := (Classical.choose_spec (hexq a ha)).2
            have hb' := (Classical.choose_spec (hexq b hb)).2
            rw [heq] at ha'; rw [ha'] at hb'; cases hb'; rfl)
          (fun a ha => by simp only [f, ha, ↓reduceDIte]; exact (Classical.choose_spec (hexq a ha)).1)
        rw [leavesOf_length, leavesOf_length, hcw, hT'cw] at hle'; omega
    have hy_in := hmem_one y hyx hcy hT'cy
    have hz_in := hmem_one z hzx hcz hT'cz
    have hdisj : ∀ p, p ∈ T.leavesOf y → p ∈ T.leavesOf z → False := by
      intro p h1 h2; rcases (mem_leavesOf_iff y T p).mp h1 with ⟨_, s1⟩
      rcases (mem_leavesOf_iff z T p).mp h2 with ⟨_, s2⟩; rw [s1] at s2; cases s2; exact hyz rfl
    rcases hy_in with hy1 | hy2
    · rcases hz_in with hz1 | hz2
      · exact absurd hz1 (hdisj s₁ hy1)
      · exact ⟨ε, T', p₁, p₂, pmin, s₁, s₂, hres, hT'19, hp₁, hp₂, hpmin, hp₁₂, hp₁m, hp₂m,
          ha₁, ha₂, hamin, hs₁, hs₂, hy1, hz2, hallx, hsurv, hT'ay, hT'az⟩
    · rcases hz_in with hz1 | hz2
      · exact ⟨ε, T', p₂, p₁, pmin, s₂, s₁, hres, hT'19, hp₂, hp₁, hpmin, hp₁₂.symm, hp₂m, hp₁m,
          ha₂, ha₁, hamin, hs₂, hs₁, hy2, hz1,
          fun r hr => by rcases hallx r hr with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl),
          fun r hrl hrx hr2 hr1 => hsurv r hrl hrx hr1 hr2, hT'ay, hT'az⟩
      · exact absurd hz2 (hdisj s₂ hy2)

  obtain ⟨ε₀, T'₀, p01, p02, p0m, s01, s02, hres0, _, hp01, hp02, hp0m, h012, h01m, h02m,
      ha01, ha02, ha0m, hs01, hs02, hs01_1, hs02_2, hall0, hsurv0, hT'0a1, hT'0a2⟩ :=
    hblk_split 0 1 2 hc0 hc1 hc2 rfl rfl (by decide) (by decide) (by decide)
  obtain ⟨ε₁, T'₁, p10, p12, p1m, s10, s12, hres1, _, hp10, hp12, hp1m, h102, h10m, h12m,
      ha10, ha12, ha1m, hs10, hs12, hs10_0, hs12_2, hall1, hsurv1, hT'1a0, hT'1a2⟩ :=
    hblk_split 1 0 2 hc1 hc0 hc2 rfl rfl (by decide) (by decide) (by decide)
  obtain ⟨ε₂, T'₂, p20, p21, p2m, s20, s21, hres2, _, hp20, hp21, hp2m, h201, h20m, h21m,
      ha20, ha21, ha2m, hs20, hs21, hs20_0, hs21_1, hall2, hsurv2, hT'2a0, hT'2a1⟩ :=
    hblk_split 2 0 1 hc2 hc0 hc1 rfl rfl (by decide) (by decide) (by decide)
  have hs01_eq : s01 = p10 :=
    r9_block0_claim1 hge2 (by decide) (by decide) (by decide) hres2 hp01 hp0m hp10 hp1m h10m ha01 ha0m hs01 hs10 hs01_1 hs10_0
      hall0 hall1 ⟨p20, hp20, hs20⟩ ⟨p21, hp21, hs21⟩ ⟨s02, hs02_2, hs02⟩ ⟨s12, hs12_2, hs12⟩ hsurv2 hT'2a0
  have hs02_eq : s02 = p20 :=
    r9_block0_claim1 hge2 (by decide) (by decide) (by decide) hres1 hp02 hp0m hp20 hp2m h20m ha02 ha0m hs02 hs20 hs02_2 hs20_0
      (fun r hr => by rcases hall0 r hr with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl))
      hall2 ⟨p10, hp10, hs10⟩ ⟨p12, hp12, hs12⟩ ⟨s01, hs01_1, hs01⟩ ⟨s21, hs21_1, hs21⟩ hsurv1 hT'1a0
  have hs12_eq : s12 = p21 :=
    r9_block0_claim1 hge2 (by decide) (by decide) (by decide) hres0 hp12 hp1m hp21 hp2m h21m ha12 ha1m hs12 hs21 hs12_2 hs21_1
      (fun r hr => by rcases hall1 r hr with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl))
      (fun r hr => by rcases hall2 r hr with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl))
      ⟨p01, hp01, hs01⟩ ⟨p02, hp02, hs02⟩ ⟨s10, hs10_0, hs10⟩ ⟨s20, hs20_0, hs20⟩ hsurv0 hT'0a1
  have hs10_eq : s10 = p01 := by rw [hs01_eq] at hs01; have := sibPos_sym hs01; rw [hs10] at this; cases this; rfl
  have hs20_eq : s20 = p02 := by rw [hs02_eq] at hs02; have := sibPos_sym hs02; rw [hs20] at this; cases this; rfl
  have hs21_eq : s21 = p12 := by rw [hs12_eq] at hs12; have := sibPos_sym hs12; rw [hs21] at this; cases this; rfl
  obtain ⟨u₀, hu0_len, hp0m_u0, hp12_u0, hp21_u0, hu0_sub⟩ :=
    r9_block0_claim2 hge2 (by decide) (by decide) (by decide) hres1 hres2
      hp01 hp02 hp0m hp10 hp12 hp1m hp20 hp21 hp2m
      h012 h01m h02m h102 h10m h12m h201 h20m h21m
      ha01 ha02 ha0m (hs01_eq ▸ hs01) (hs02_eq ▸ hs02) (hs12_eq ▸ hs12)
      (hs10_eq ▸ hs12_eq ▸ hsurv1) (hs20_eq ▸ hs21_eq ▸ hsurv2) hT'1a0 hT'2a0
  obtain ⟨u₁, hu1_len, hp1m_u1, hp02_u1, hp20_u1, hu1_sub⟩ :=
    r9_block0_claim2 hge2 (by decide) (by decide) (by decide) hres0 hres2
      hp10 hp12 hp1m hp01 hp02 hp0m hp21 hp20 hp2m
      h102 h10m h12m h012 h01m h02m h201.symm h21m h20m
      ha10 ha12 ha1m (hs10_eq ▸ hs10) (hs12_eq ▸ hs12) (hs02_eq ▸ hs02)
      (hs01_eq ▸ hs02_eq ▸ hsurv0)
      (fun r hrl hr2 hr12 hr02 => hsurv2 r hrl hr2 (hs20_eq ▸ hr02) (hs21_eq ▸ hr12)) hT'0a1 hT'2a1
  obtain ⟨u₂, hu2_len, hp2m_u2, hp01_u2, hp10_u2, hu2_sub⟩ :=
    r9_block0_claim2 hge2 (by decide) (by decide) (by decide) hres0 hres1
      hp20 hp21 hp2m hp02 hp01 hp0m hp12 hp10 hp1m
      h201 h20m h21m h012.symm h02m h01m h102.symm h12m h10m
      ha20 ha21 ha2m (hs20_eq ▸ hs20) (hs21_eq ▸ hs21) (hs01_eq ▸ hs01)
      (fun r hrl hr0 hr20 hr10 => hsurv0 r hrl hr0 (hs01_eq ▸ hr10) (hs02_eq ▸ hr20))
      (fun r hrl hr1 hr21 hr01 => hsurv1 r hrl hr1 (hs10_eq ▸ hr01) (hs12_eq ▸ hr21)) hT'0a2 hT'1a2
  refine ⟨u₀, u₁, u₂, hu0_len, hu1_len, hu2_len, ?_, ?_⟩
  · intro u hu r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · rcases hu0_sub r hr with rfl | rfl | rfl
      · exact Or.inl hp0m
      · exact Or.inr (Or.inl hp12)
      · exact Or.inr (Or.inr hp21)
    · rcases hu1_sub r hr with rfl | rfl | rfl
      · exact Or.inr (Or.inl hp1m)
      · exact Or.inl hp02
      · exact Or.inr (Or.inr hp20)
    · rcases hu2_sub r hr with rfl | rfl | rfl
      · exact Or.inr (Or.inr hp2m)
      · exact Or.inl hp01
      · exact Or.inr (Or.inl hp10)
  · intro r hr
    rcases List.mem_append.mp hr with h01 | h2m
    · rcases List.mem_append.mp h01 with h0m | h1m
      · rcases hall0 r h0m with rfl | rfl | rfl
        · exact Or.inr (Or.inr hp01_u2)
        · exact Or.inr (Or.inl hp02_u1)
        · exact Or.inl hp0m_u0
      · rcases hall1 r h1m with rfl | rfl | rfl
        · exact Or.inr (Or.inr hp10_u2)
        · exact Or.inl hp12_u0
        · exact Or.inr (Or.inl hp1m_u1)
    · rcases hall2 r h2m with rfl | rfl | rfl
      · exact Or.inr (Or.inl hp20_u1)
      · exact Or.inl hp21_u0
      · exact Or.inr (Or.inr hp2m_u2)


theorem r9_no_dist1 {T : Formula (Fin 9)} (hT : T.eval = r9)
    (hmin : T.size = formulaSize r9) (hsz : T.size = 24)
    (hc0 : T.varCount 0 = 3) (hc1 : T.varCount 1 = 3) (hc2 : T.varCount 2 = 3)
    (hc3 : T.varCount 3 = 3) (hc4 : T.varCount 4 = 3) (hc5 : T.varCount 5 = 3)
    (hc6 : T.varCount 6 = 2) (hc7 : T.varCount 7 = 2) (hc8 : T.varCount 8 = 2) : False := by
  have hge2 : 2 ≤ T.size := by omega

  obtain ⟨u₀, u₁, u₂, hu0, hu1, hu2, hu_only, hu_cov⟩ :=
    r9_block0_triples hT hmin hsz hc0 hc1 hc2
  let T1 := T.mapVars swapBlk01 (fun _ => false)
  have hT1 : T1.eval = r9 := r9_mapVars_swapBlk01 hT
  have hT1_sz : T1.size = 24 := by simpa [T1] using hsz
  have hT1_min : T1.size = formulaSize r9 := by simpa [T1] using hmin
  have hT1_c0 : T1.varCount 0 = 3 := by rw [varCount_mapVars_invol swapBlk01 swapBlk01_invol]; exact hc3
  have hT1_c1 : T1.varCount 1 = 3 := by rw [varCount_mapVars_invol swapBlk01 swapBlk01_invol]; exact hc4
  have hT1_c2 : T1.varCount 2 = 3 := by rw [varCount_mapVars_invol swapBlk01 swapBlk01_invol]; exact hc5
  obtain ⟨v₀, v₁, v₂, hv0, hv1, hv2, hv_only, hv_cov⟩ :=
    r9_block0_triples hT1 hT1_min hT1_sz hT1_c0 hT1_c1 hT1_c2
  have hsubT1 : ∀ u, T1.subtreeLeaves u = T.subtreeLeaves u := by
    intro u; simp only [T1, subtreeLeaves, leafPos_mapVars_noflip]
  have hlvT1 : ∀ (w : Fin 9) (p : Pos), p ∈ T1.leavesOf w ↔ p ∈ T.leavesOf (swapBlk01 w) := by
    intro w p; rw [mem_leavesOf_iff, mem_leavesOf_iff]
    constructor
    · rintro ⟨pol, hs⟩; rw [subAt_mapVars_noflip] at hs
      cases hst : T.subAt p with
      | none => simp [hst] at hs
      | some S =>
        rw [hst] at hs; simp only [Option.map_some, Option.some.injEq] at hs
        cases S with
        | node _ _ _ => simp [mapVars] at hs
        | lit a pa =>
          simp only [mapVars, Formula.lit.injEq] at hs
          have ha : a = swapBlk01 w := by rw [← hs.1, swapBlk01_invol]
          rw [← ha]; exact ⟨pa, rfl⟩
    · rintro ⟨pol, hs⟩
      exact ⟨pol, by rw [subAt_mapVars_noflip, hs]; simp [mapVars, swapBlk01_invol]⟩
  rw [hsubT1] at hv0 hv1 hv2

  let taus : List Pos := [u₀, u₁, u₂, v₀, v₁, v₂]
  have htaus_len3 : ∀ u ∈ taus, (T.subtreeLeaves u).length = 3 := by
    intro u hu; simp only [taus, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have htaus_noZ : ∀ u ∈ taus, ∀ r ∈ T.subtreeLeaves u,
      r ∉ T.leavesOf 6 ∧ r ∉ T.leavesOf 7 ∧ r ∉ T.leavesOf 8 := by
    have hdisj : ∀ {a b : Fin 9} {r : Pos}, a ≠ b → r ∈ T.leavesOf a → r ∈ T.leavesOf b → False := by
      intro a b r hne ha hb
      rcases (mem_leavesOf_iff a T r).mp ha with ⟨_, sa⟩
      rcases (mem_leavesOf_iff b T r).mp hb with ⟨_, sb⟩; rw [sa] at sb; cases sb; exact hne rfl
    intro u hu r hr
    simp only [taus, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hu_only u (by simp) r hr with h | h | h
      · exact ⟨hdisj (by decide) h, hdisj (by decide) h, hdisj (by decide) h⟩
      · exact ⟨hdisj (by decide) h, hdisj (by decide) h, hdisj (by decide) h⟩
      · exact ⟨hdisj (by decide) h, hdisj (by decide) h, hdisj (by decide) h⟩
    · rcases hu_only u (by simp) r hr with h | h | h
      · exact ⟨hdisj (by decide) h, hdisj (by decide) h, hdisj (by decide) h⟩
      · exact ⟨hdisj (by decide) h, hdisj (by decide) h, hdisj (by decide) h⟩
      · exact ⟨hdisj (by decide) h, hdisj (by decide) h, hdisj (by decide) h⟩
    · rcases hu_only u (by simp) r hr with h | h | h
      · exact ⟨hdisj (by decide) h, hdisj (by decide) h, hdisj (by decide) h⟩
      · exact ⟨hdisj (by decide) h, hdisj (by decide) h, hdisj (by decide) h⟩
      · exact ⟨hdisj (by decide) h, hdisj (by decide) h, hdisj (by decide) h⟩
    · rcases hv_only u (by simp) r (by rw [hsubT1]; exact hr) with h | h | h
      · have h' := (hlvT1 0 r).mp h; exact ⟨hdisj (by decide) h', hdisj (by decide) h', hdisj (by decide) h'⟩
      · have h' := (hlvT1 1 r).mp h; exact ⟨hdisj (by decide) h', hdisj (by decide) h', hdisj (by decide) h'⟩
      · have h' := (hlvT1 2 r).mp h; exact ⟨hdisj (by decide) h', hdisj (by decide) h', hdisj (by decide) h'⟩
    · rcases hv_only u (by simp) r (by rw [hsubT1]; exact hr) with h | h | h
      · have h' := (hlvT1 0 r).mp h; exact ⟨hdisj (by decide) h', hdisj (by decide) h', hdisj (by decide) h'⟩
      · have h' := (hlvT1 1 r).mp h; exact ⟨hdisj (by decide) h', hdisj (by decide) h', hdisj (by decide) h'⟩
      · have h' := (hlvT1 2 r).mp h; exact ⟨hdisj (by decide) h', hdisj (by decide) h', hdisj (by decide) h'⟩
    · rcases hv_only u (by simp) r (by rw [hsubT1]; exact hr) with h | h | h
      · have h' := (hlvT1 0 r).mp h; exact ⟨hdisj (by decide) h', hdisj (by decide) h', hdisj (by decide) h'⟩
      · have h' := (hlvT1 1 r).mp h; exact ⟨hdisj (by decide) h', hdisj (by decide) h', hdisj (by decide) h'⟩
      · have h' := (hlvT1 2 r).mp h; exact ⟨hdisj (by decide) h', hdisj (by decide) h', hdisj (by decide) h'⟩
  have htaus_cov : ∀ r ∈ T.leafPos, r ∉ T.leavesOf 6 → r ∉ T.leavesOf 7 → r ∉ T.leavesOf 8 →
      ∃ u ∈ taus, r ∈ T.subtreeLeaves u := by
    intro r hrl hr6 hr7 hr8
    rcases (mem_leafPos_iff T r).mp hrl with ⟨w, pol, hsw⟩
    have hrw : r ∈ T.leavesOf w := (mem_leavesOf_iff w T r).mpr ⟨pol, hsw⟩
    fin_cases w
    · rcases hu_cov r (List.mem_append_left _ (List.mem_append_left _ hrw)) with h | h | h
      · exact ⟨u₀, by simp [taus], h⟩
      · exact ⟨u₁, by simp [taus], h⟩
      · exact ⟨u₂, by simp [taus], h⟩
    · rcases hu_cov r (List.mem_append_left _ (List.mem_append_right _ hrw)) with h | h | h
      · exact ⟨u₀, by simp [taus], h⟩
      · exact ⟨u₁, by simp [taus], h⟩
      · exact ⟨u₂, by simp [taus], h⟩
    · rcases hu_cov r (List.mem_append_right _ hrw) with h | h | h
      · exact ⟨u₀, by simp [taus], h⟩
      · exact ⟨u₁, by simp [taus], h⟩
      · exact ⟨u₂, by simp [taus], h⟩
    · have hr0 : r ∈ T1.leavesOf 0 := (hlvT1 0 r).mpr hrw
      rcases hv_cov r (List.mem_append_left _ (List.mem_append_left _ hr0)) with h | h | h
      · exact ⟨v₀, by simp [taus], hsubT1 v₀ ▸ h⟩
      · exact ⟨v₁, by simp [taus], hsubT1 v₁ ▸ h⟩
      · exact ⟨v₂, by simp [taus], hsubT1 v₂ ▸ h⟩
    · have hr1 : r ∈ T1.leavesOf 1 := (hlvT1 1 r).mpr hrw
      rcases hv_cov r (List.mem_append_left _ (List.mem_append_right _ hr1)) with h | h | h
      · exact ⟨v₀, by simp [taus], hsubT1 v₀ ▸ h⟩
      · exact ⟨v₁, by simp [taus], hsubT1 v₁ ▸ h⟩
      · exact ⟨v₂, by simp [taus], hsubT1 v₂ ▸ h⟩
    · have hr2 : r ∈ T1.leavesOf 2 := (hlvT1 2 r).mpr hrw
      rcases hv_cov r (List.mem_append_right _ hr2) with h | h | h
      · exact ⟨v₀, by simp [taus], hsubT1 v₀ ▸ h⟩
      · exact ⟨v₁, by simp [taus], hsubT1 v₁ ▸ h⟩
      · exact ⟨v₂, by simp [taus], hsubT1 v₂ ▸ h⟩
    · exact absurd hrw hr6
    · exact absurd hrw hr7
    · exact absurd hrw hr8

  let isZ : Fin 9 → Bool := fun v => v == 6 || v == 7 || v == 8
  have hnoZ : ∀ (p pa : Pos) (d : Bool) (S : Formula (Fin 9)),
      p ∈ T.leafPos → p = pa ++ [d] →
      (∃ v, T.varAt p = some v ∧ isZ v = true) →
      T.subAt (pa ++ [!d]) = some S →
      ∀ r ∈ T.subtreeLeaves (pa ++ [!d]), ∀ w, T.varAt r = some w → isZ w = false := by
    intro p pa d S hpl hpd ⟨v, hvp, hvZ⟩ hsib r hr w hwr
    cases hwZ : isZ w
    · rfl
    · exfalso
      rcases (mem_leafPos_iff T p).mp hpl with ⟨v', polp, hsubp⟩
      simp [varAt, hsubp] at hvp; rw [← hvp] at hvZ
      rcases (mem_leafPos_iff T r).mp ((mem_subtreeLeaves_iff T _ r).mp hr).1 with ⟨w', polr, hsubr⟩
      simp [varAt, hsubr] at hwr; rw [← hwr] at hwZ
      by_cases hvw : v' = w'
      · subst hvw
        have hv0 := lemma1_sib_varCount_zero r9_not_const hT hmin ((mem_leavesOf_iff v' T p).mpr ⟨polp, hsubp⟩) hpd hsib
        rcases (mem_subtreeLeaves_iff T _ r).mp hr with ⟨_, ⟨t, rfl⟩⟩
        rw [subAt_append, hsib] at hsubr
        have := List.length_pos_of_mem ((mem_leavesOf_iff v' S t).mpr ⟨polr, hsubr⟩)
        rw [leavesOf_length, hv0] at this; omega
      · obtain ⟨pa', d', _, _, ε, hpd', _, _, habs⟩ := absorbVal_isSome_of_size_ge_two hge2 hpl
        rw [hpd] at hpd'; have hsp := splitLast_append pa d; rw [hpd', splitLast_append] at hsp; cases hsp
        obtain ⟨T', T8, hres, _, hT8eval, hT8sz, hT8vc, _, _⟩ := r9_restrict_var_to_f8 T hT v' ε
        have hr_del := sib_not_surviving_of_assign_absorb hres hsubp hpd habs (by simp [singleAssign]) r hr
        have hdrop := varCount_drop_one_of_deleted hres ((mem_leavesOf_iff w' T r).mpr ⟨polr, hsubr⟩) hr_del
        have hdel := lemma1_restrict_size_le_of_val r9_not_const hT hmin hge2 v' ε hres
        have hp_in : p ∈ (T.leavesOf v').filter (fun q => T.absorbVal q == some ε) :=
          List.mem_filter.mpr ⟨(mem_leavesOf_iff v' T p).mpr ⟨polp, hsubp⟩, by simp [habs]⟩
        have h1le := sibSum_ge_one hge2 hp_in hpl
        have hcv2 : T.varCount v' = 2 := by fin_cases v' <;> simp [isZ] at hvZ <;> assumption
        have hcw2 : T.varCount w' = 2 := by fin_cases w' <;> simp [isZ] at hwZ <;> assumption
        have hT8_le21 : T8.size ≤ 21 := by
          have := Nat.le_trans (Nat.add_le_add_left h1le (T'.size + T.varCount v')) hdel; omega
        have hT8_w_le1 : T8.varCount (r9RestrictProj v' w') ≤ 1 := by rw [hT8vc w' (Ne.symm hvw)]; omega
        have hproj01 : r9RestrictProj v' w' = 0 ∨ r9RestrictProj v' w' = 1 := by
          fin_cases v' <;> fin_cases w' <;> simp [isZ] at hvZ hwZ <;>
            (try exact absurd rfl hvw) <;> decide
        cases ε
        · simp only [Bool.false_eq_true, ↓reduceIte] at hT8eval
          have hw_pos : 1 ≤ T8.varCount (r9RestrictProj v' w') := by
            rcases hproj01 with h | h <;> rw [h]
            · exact varCount_pos_of_dependsOn (i := 0) ⟨fin8Env false true true true false false false false, by decide⟩ T8 hT8eval
            · exact varCount_pos_of_dependsOn (i := 1) ⟨fin8Env true false true true false false false false, by decide⟩ T8 hT8eval
          have hor : T8.varCount 0 = 1 ∨ T8.varCount 1 = 1 := by
            rcases hproj01 with h | h <;> rw [h] at hT8_w_le1 hw_pos
            · exact Or.inl (by omega)
            · exact Or.inr (by omega)
          have := f8_single_bin_lower T8 hT8eval hor; omega
        · simp only [↓reduceIte] at hT8eval
          have hw_pos : 1 ≤ T8.varCount (r9RestrictProj v' w') := by
            rcases hproj01 with h | h <;> rw [h]
            · exact varCount_pos_of_dependsOn (i := 0) ⟨fin8Env false false true true false false false false, by decide⟩ T8 hT8eval
            · exact varCount_pos_of_dependsOn (i := 1) ⟨fin8Env false false true true false false false false, by decide⟩ T8 hT8eval
          have hor : T8.varCount 0 = 1 ∨ T8.varCount 1 = 1 := by
            rcases hproj01 with h | h <;> rw [h] at hT8_w_le1 hw_pos
            · exact Or.inl (by omega)
            · exact Or.inr (by omega)
          have := f8d_single_bin_lower T8 hT8eval hor; omega

  let LZ : List Pos := T.leavesOf 6 ++ T.leavesOf 7 ++ T.leavesOf 8
  have hLZ_len : LZ.length = 6 := by simp [LZ, leavesOf_length, hc6, hc7, hc8]
  have hLZ_nd : LZ.Nodup := by
    refine list_nodup_append (list_nodup_append (T.leavesOf_nodup 6) (T.leavesOf_nodup 7) (fun p h6 h7 => by
      rcases (mem_leavesOf_iff 6 T p).mp h6 with ⟨_, s6⟩; rcases (mem_leavesOf_iff 7 T p).mp h7 with ⟨_, s7⟩; rw [s6] at s7; cases s7))
      (T.leavesOf_nodup 8) (fun p h67 h8 => by
      rcases (mem_leavesOf_iff 8 T p).mp h8 with ⟨_, s8⟩
      rcases List.mem_append.mp h67 with h6 | h7
      · rcases (mem_leavesOf_iff 6 T p).mp h6 with ⟨_, s6⟩; rw [s6] at s8; cases s8
      · rcases (mem_leavesOf_iff 7 T p).mp h7 with ⟨_, s7⟩; rw [s7] at s8; cases s8)
  have hLZ_isZ : ∀ p ∈ LZ, p ∈ T.leafPos ∧ ∃ v, T.varAt p = some v ∧ isZ v = true := by
    intro p hp
    rcases List.mem_append.mp hp with h67 | h8
    · rcases List.mem_append.mp h67 with h6 | h7
      · rcases (mem_leavesOf_iff 6 T p).mp h6 with ⟨pol, hs⟩
        exact ⟨(List.mem_filter.mp h6).1, 6, by simp [varAt, hs], rfl⟩
      · rcases (mem_leavesOf_iff 7 T p).mp h7 with ⟨pol, hs⟩
        exact ⟨(List.mem_filter.mp h7).1, 7, by simp [varAt, hs], rfl⟩
    · rcases (mem_leavesOf_iff 8 T p).mp h8 with ⟨pol, hs⟩
      exact ⟨(List.mem_filter.mp h8).1, 8, by simp [varAt, hs], rfl⟩
  have hLZ_sib_ge3 : ∀ p ∈ LZ, ∃ pa d S, p = pa ++ [d] ∧ T.subAt (pa ++ [!d]) = some S ∧ 3 ≤ S.size := by
    intro p hp
    obtain ⟨hpl, hvZ⟩ := hLZ_isZ p hp
    obtain ⟨pa, d, _, S, _, hpd, _, hsib, _⟩ := absorbVal_isSome_of_size_ge_two hge2 hpl
    have hpos : 1 ≤ (T.subtreeLeaves (pa ++ [!d])).length := by rw [subtreeLeaves_length hsib]; exact S.size_pos
    obtain ⟨r, hr⟩ : ∃ r, r ∈ T.subtreeLeaves (pa ++ [!d]) := by
      cases hl : T.subtreeLeaves (pa ++ [!d]) with
      | nil => simp [hl] at hpos
      | cons a _ => exact ⟨a, by simp⟩
    have hrl : r ∈ T.leafPos := ((mem_subtreeLeaves_iff T _ r).mp hr).1
    rcases (mem_leafPos_iff T r).mp hrl with ⟨w, polw, hsubr⟩
    have hwF := hnoZ p pa d S hpl hpd hvZ hsib r hr w (by simp [varAt, hsubr])
    have hrn6 : r ∉ T.leavesOf 6 := fun h => by
      rcases (mem_leavesOf_iff 6 T r).mp h with ⟨_, hs⟩; rw [hsubr] at hs; cases hs; cases hwF
    have hrn7 : r ∉ T.leavesOf 7 := fun h => by
      rcases (mem_leavesOf_iff 7 T r).mp h with ⟨_, hs⟩; rw [hsubr] at hs; cases hs; cases hwF
    have hrn8 : r ∉ T.leavesOf 8 := fun h => by
      rcases (mem_leavesOf_iff 8 T r).mp h with ⟨_, hs⟩; rw [hsubr] at hs; cases hs; cases hwF
    obtain ⟨u, hu_mem, hru⟩ := htaus_cov r hrl hrn6 hrn7 hrn8
    have hp_not_u : p ∉ T.subtreeLeaves u := by
      intro hpu
      have ⟨h6, h7, h8⟩ := htaus_noZ u hu_mem p hpu
      rcases List.mem_append.mp hp with h67 | h8m
      · rcases List.mem_append.mp h67 with h6m | h7m
        · exact h6 h6m
        · exact h7 h7m
      · exact h8 h8m
    have hpref := sib_prefix_of_shared_leaf (hpd ▸ hpl) hr hru (hpd ▸ hp_not_u)
    have h3 : 3 ≤ (T.subtreeLeaves (pa ++ [!d])).length := by
      have hsub := list_length_le_of_subset_nodup (T.subtreeLeaves_nodup u) (fun x hx => by
        rcases (mem_subtreeLeaves_iff T u x).mp hx with ⟨hxl, hxp⟩
        exact (mem_subtreeLeaves_iff T _ x).mpr ⟨hxl, prefix_trans hpref hxp⟩)
      rw [htaus_len3 u hu_mem] at hsub; exact hsub
    rw [subtreeLeaves_length hsib] at h3
    exact ⟨pa, d, S, hpd, hsib, h3⟩

  have hLZ_sib_eq3 : ∀ p ∈ LZ, ∀ pa d S, p = pa ++ [d] → T.subAt (pa ++ [!d]) = some S → S.size = 3 := by
    intro p0 hp0 pa0 d0 S0 hpd0 hsib0

    let sibL : Pos → List Pos := fun p => match sibPos p with | some s => T.subtreeLeaves s | none => []
    have hsib_ge3 : ∀ p ∈ LZ, 3 ≤ (sibL p).length := by
      intro p hp; obtain ⟨pa, d, S, hpd, hsib, h3⟩ := hLZ_sib_ge3 p hp
      simp only [sibL, hpd, sibPos_append, subtreeLeaves_length hsib]; exact h3
    have hflat_nd : (LZ.flatMap sibL).Nodup := by
      refine list_nodup_flatMap hLZ_nd (fun p _ => by
        simp only [sibL]; cases sibPos p with | none => exact List.nodup_nil | some s => exact T.subtreeLeaves_nodup s) ?_
      intro p₁ p₂ hp₁ hp₂ hne r hr₁ hr₂
      obtain ⟨hpl₁, hvZ₁⟩ := hLZ_isZ p₁ hp₁
      obtain ⟨hpl₂, hvZ₂⟩ := hLZ_isZ p₂ hp₂
      obtain ⟨pa₁, d₁, _, _, _, hpd₁, _, _, _⟩ := absorbVal_isSome_of_size_ge_two hge2 hpl₁
      obtain ⟨pa₂, d₂, _, _, _, hpd₂, _, _, _⟩ := absorbVal_isSome_of_size_ge_two hge2 hpl₂
      simp only [sibL, hpd₁, hpd₂, sibPos_append] at hr₁ hr₂
      have hin := (lemma5_block_parents_incomp isZ hnoZ hpl₁ hpl₂ hne hpd₁ hpd₂ hvZ₁ hvZ₂).2
      exact subtreeLeaves_disjoint_of_incomp T hin r hr₁ hr₂
    have hdisj_all : ∀ r, r ∈ LZ → r ∈ LZ.flatMap sibL → False := by
      intro r hrZ hrS
      rcases List.mem_flatMap.mp hrS with ⟨p, hp, hrp⟩
      obtain ⟨hpl, hvZ⟩ := hLZ_isZ p hp
      obtain ⟨pa, d, _, S, _, hpd, _, hsib, _⟩ := absorbVal_isSome_of_size_ge_two hge2 hpl
      simp only [sibL, hpd, sibPos_append] at hrp
      obtain ⟨_, w, hwr, hwZ⟩ := hLZ_isZ r hrZ
      have hf := hnoZ p pa d S hpl hpd hvZ hsib r hrp w hwr
      rw [hwZ] at hf; cases hf
    have hnd_all := list_nodup_append hLZ_nd hflat_nd hdisj_all
    have hle24 := list_length_le_of_subset_nodup hnd_all (fun r hr => by
      rcases List.mem_append.mp hr with h1 | h2
      · exact (hLZ_isZ r h1).1
      · rcases List.mem_flatMap.mp h2 with ⟨p, _, hrp⟩
        simp only [sibL] at hrp
        cases hsp : sibPos p with
        | none => simp [hsp] at hrp
        | some s => simp only [hsp] at hrp; exact ((mem_subtreeLeaves_iff T s r).mp hrp).1)
    rw [List.length_append, hLZ_len, leafPos_length, hsz, List.length_flatMap] at hle24
    have hsum_bound : ∀ ls : List Pos, (∀ p ∈ ls, 3 ≤ (sibL p).length) → p0 ∈ ls →
        3 * ls.length + ((sibL p0).length - 3) ≤ (ls.map (fun p => (sibL p).length)).sum := by
      intro ls; induction ls with
      | nil => intro _ hm; cases hm
      | cons a as ih =>
        intro hall hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · have htail : ∀ bs : List Pos, (∀ q ∈ bs, 3 ≤ (sibL q).length) → 3 * bs.length ≤ (bs.map (fun p => (sibL p).length)).sum := by
            intro bs; induction bs with
            | nil => simp
            | cons b bs ihb => intro hb; simp only [List.map_cons, List.sum_cons, List.length_cons]
                               have := hb b (by simp); have := ihb (fun q hq => hb q (List.mem_cons_of_mem b hq)); omega
          have ha3 := hall p0 (by simp)
          have ht := htail as (fun q hq => hall q (List.mem_cons_of_mem p0 hq))
          simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
        · have ha3 := hall a (by simp)
          have ht := ih (fun q hq => hall q (List.mem_cons_of_mem a hq)) hm'
          simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    have hsb := hsum_bound LZ hsib_ge3 hp0
    rw [hLZ_len] at hsb
    have hp0_eq : (sibL p0).length = S0.size := by simp [sibL, hpd0, sibPos_append, subtreeLeaves_length hsib0]
    have hp0_ge3 := hsib_ge3 p0 hp0
    omega

  have hopp_abs : ∀ z : Fin 9, z = 6 ∨ z = 7 →
      ∃ p0 p1, p0 ∈ T.leavesOf z ∧ p1 ∈ T.leavesOf z ∧
        T.absorbVal p0 = some false ∧ T.absorbVal p1 = some true := by
    intro z hz
    have hcz : T.varCount z = 2 := by rcases hz with rfl | rfl <;> assumption
    have hno_same : ∀ ε : Bool, ((T.leavesOf z).filter (fun p => T.absorbVal p == some ε)).length ≤ 1 := by
      intro ε
      exact Classical.byContradiction fun hgt => by
        have hge2_f : 2 ≤ ((T.leavesOf z).filter (fun p => T.absorbVal p == some ε)).length := by omega
        obtain ⟨T', T8, hres, _, hT8eval, hT8sz, _, _, _⟩ := r9_restrict_var_to_f8 T hT z ε
        have hT'ge19 : 19 ≤ T'.size := by
          have h19 := formulaSize_le T8 hT8eval
          cases ε
          · simp only [Bool.false_eq_true, ↓reduceIte, f8_formula_size] at h19; omega
          · simp only [↓reduceIte, f8d_formula_size] at h19; omega
        have hbound := lemma1_restrict_size_le_of_val r9_not_const hT hmin hge2 z ε hres
        have hsum_ge : ∀ ls : List Pos, (∀ p ∈ ls, p ∈ LZ) →
            3 * ls.length ≤ (ls.map (fun p => match sibPos p with | some s => (T.subtreeLeaves s).length | none => 0)).sum := by
          intro ls; induction ls with
          | nil => simp
          | cons a as ih =>
            intro hall; simp only [List.map_cons, List.sum_cons, List.length_cons]
            obtain ⟨pa, d, S, hpd, hsib, h3⟩ := hLZ_sib_ge3 a (hall a (by simp))
            have hlen : (match sibPos a with | some s => (T.subtreeLeaves s).length | none => 0) = S.size := by
              simp [hpd, sibPos_append, subtreeLeaves_length hsib]
            have := ih (fun q hq => hall q (List.mem_cons_of_mem a hq)); omega
        have hsubLZ : ∀ p ∈ (T.leavesOf z).filter (fun p => T.absorbVal p == some ε), p ∈ LZ := by
          intro p hp; have hpm := (List.mem_filter.mp hp).1
          rcases hz with rfl | rfl
          · exact List.mem_append_left _ (List.mem_append_left _ hpm)
          · exact List.mem_append_left _ (List.mem_append_right _ hpm)
        have h6le := hsum_ge _ hsubLZ
        have := Nat.le_trans (Nat.add_le_add_left h6le (T'.size + T.varCount z)) hbound
        omega
    have hpart := absorbVal_partition_length hge2 z
    have h0 := hno_same false; have h1 := hno_same true
    have hlen0 : ((T.leavesOf z).filter (fun p => T.absorbVal p == some false)).length = 1 := by omega
    have hlen1 : ((T.leavesOf z).filter (fun p => T.absorbVal p == some true)).length = 1 := by omega
    cases hf0 : (T.leavesOf z).filter (fun p => T.absorbVal p == some false) with
    | nil => simp [hf0] at hlen0
    | cons p0 _ =>
      cases hf1 : (T.leavesOf z).filter (fun p => T.absorbVal p == some true) with
      | nil => simp [hf1] at hlen1
      | cons p1 _ =>
        have h0m : p0 ∈ (T.leavesOf z).filter (fun p => T.absorbVal p == some false) := by simp [hf0]
        have h1m : p1 ∈ (T.leavesOf z).filter (fun p => T.absorbVal p == some true) := by simp [hf1]
        exact ⟨p0, p1, (List.mem_filter.mp h0m).1, (List.mem_filter.mp h1m).1,
          by simpa using (List.mem_filter.mp h0m).2, by simpa using (List.mem_filter.mp h1m).2⟩

  obtain ⟨p60, _, hp60, _, habs60, _⟩ := hopp_abs 6 (Or.inl rfl)
  obtain ⟨p70, p71, hp70, hp71, habs70, habs71⟩ := hopp_abs 7 (Or.inr rfl)
  obtain ⟨pa60, d60, _, S60, _, hpd60, _, hsib60, _⟩ :=
    absorbVal_isSome_of_size_ge_two hge2 (List.mem_filter.mp hp60).1
  have hS60_sz : S60.size = 3 := hLZ_sib_eq3 p60 (List.mem_append_left _ (List.mem_append_left _ hp60)) pa60 d60 S60 hpd60 hsib60
  obtain ⟨T19, T8, hres6, _, hT8eval, hT8sz, _, hT8lv, hT8abs⟩ := r9_restrict_var_to_f8 T hT 6 false
  simp only [Bool.false_eq_true, ↓reduceIte] at hT8eval
  have hT19ge19 : 19 ≤ T19.size := by
    have := formulaSize_le T8 hT8eval; rw [f8_formula_size, hT8sz] at this; exact this

  let D : List Pos := T.leavesOf 6 ++ T.subtreeLeaves (pa60 ++ [!d60])
  have hD_nd : D.Nodup := list_nodup_append (T.leavesOf_nodup 6) (T.subtreeLeaves_nodup _) (fun r hr6 hrS => by
    rcases (mem_leavesOf_iff 6 T r).mp hr6 with ⟨_, hsr⟩
    have hf := hnoZ p60 pa60 d60 S60 (List.mem_filter.mp hp60).1 hpd60
      ⟨6, by rcases (mem_leavesOf_iff 6 T p60).mp hp60 with ⟨_, hs⟩; simp [varAt, hs], rfl⟩
      hsib60 r hrS 6 (by simp [varAt, hsr])
    cases hf)
  have hD_len : D.length = 5 := by
    simp [D, leavesOf_length, hc6, subtreeLeaves_length hsib60, hS60_sz]
  have hD_sub : ∀ r ∈ D, r ∈ T.leafPos := by
    intro r hr; rcases List.mem_append.mp hr with h1 | h2
    · exact (List.mem_filter.mp h1).1
    · exact ((mem_subtreeLeaves_iff T _ r).mp h2).1
  have hD_del : ∀ r ∈ D, r ∉ survivingLeaves (singleAssign 6 false) T T19 := by
    intro r hr; rcases List.mem_append.mp hr with h1 | h2
    · rcases (mem_leavesOf_iff 6 T r).mp h1 with ⟨pol, hs⟩
      exact not_mem_surviving_of_assigned (singleAssign 6 false) hres6 hs (b := false) (by simp [singleAssign])
    · rcases (mem_leavesOf_iff 6 T p60).mp hp60 with ⟨pol, hs⟩
      exact sib_not_surviving_of_assign_absorb hres6 hs hpd60 habs60 (by simp [singleAssign]) r h2
  have hle19 := size_add_deleted_le (singleAssign 6 false) hres6 hD_nd hD_sub hD_del
  rw [hD_len, hsz] at hle19
  have hT19_19 : T19.size = 19 := by omega
  have hsurv6 := mem_surviving_of_tight_deleted (singleAssign 6 false) hres6 hD_nd hD_sub hD_del (by rw [hT19_19, hD_len, hsz])

  have hp71_nD : p71 ∉ D := by
    intro hm; rcases List.mem_append.mp hm with h6 | hS
    · rcases (mem_leavesOf_iff 7 T p71).mp hp71 with ⟨_, s7⟩
      rcases (mem_leavesOf_iff 6 T p71).mp h6 with ⟨_, s6⟩; rw [s7] at s6; cases s6
    · rcases (mem_leavesOf_iff 7 T p71).mp hp71 with ⟨_, s7⟩
      have hf := hnoZ p60 pa60 d60 S60 (List.mem_filter.mp hp60).1 hpd60
        ⟨6, by rcases (mem_leavesOf_iff 6 T p60).mp hp60 with ⟨_, hs⟩; simp [varAt, hs], rfl⟩
        hsib60 p71 hS 7 (by simp [varAt, s7])
      cases hf
  rcases (survivingLeaves_mem_iff (singleAssign 6 false) hres6 p71).mp (hsurv6 p71 (List.mem_filter.mp hp71).1 hp71_nD)
    with ⟨q71, hq71, hor71⟩
  obtain ⟨pa71, d71, _, S71, _, hpd71, _, hsib71, _⟩ :=
    absorbVal_isSome_of_size_ge_two hge2 (List.mem_filter.mp hp71).1

  have hS71_pos : 1 ≤ (T.subtreeLeaves (pa71 ++ [!d71])).length := by rw [subtreeLeaves_length hsib71]; exact S71.size_pos
  obtain ⟨r71, hr71⟩ : ∃ r, r ∈ T.subtreeLeaves (pa71 ++ [!d71]) := by
    cases hl : T.subtreeLeaves (pa71 ++ [!d71]) with | nil => simp [hl] at hS71_pos | cons a _ => exact ⟨a, by simp⟩
  have hr71_nD : r71 ∉ D := by
    intro hm; rcases List.mem_append.mp hm with h6 | hS60
    · rcases (mem_leavesOf_iff 6 T r71).mp h6 with ⟨_, s6⟩
      have hf := hnoZ p71 pa71 d71 S71 (List.mem_filter.mp hp71).1 hpd71
        ⟨7, by rcases (mem_leavesOf_iff 7 T p71).mp hp71 with ⟨_, hs⟩; simp [varAt, hs], rfl⟩
        hsib71 r71 hr71 6 (by simp [varAt, s6])
      cases hf
    · have hp60_ne_p71 : p60 ≠ p71 := by
        intro heq; subst heq
        rcases (mem_leavesOf_iff 6 T p60).mp hp60 with ⟨_, s6⟩
        rcases (mem_leavesOf_iff 7 T p60).mp hp71 with ⟨_, s7⟩; rw [s6] at s7; cases s7
      have hin := (lemma5_block_parents_incomp isZ hnoZ (List.mem_filter.mp hp60).1 (List.mem_filter.mp hp71).1
        hp60_ne_p71 hpd60 hpd71
        ⟨6, by rcases (mem_leavesOf_iff 6 T p60).mp hp60 with ⟨_, hs⟩; simp [varAt, hs], rfl⟩
        ⟨7, by rcases (mem_leavesOf_iff 7 T p71).mp hp71 with ⟨_, hs⟩; simp [varAt, hs], rfl⟩).2
      exact subtreeLeaves_disjoint_of_incomp T hin r71 hS60 hr71
  have hr71_surv := hsurv6 r71 ((mem_subtreeLeaves_iff T _ r71).mp hr71).1 hr71_nD
  cases hS71r : S71.restrict (singleAssign 6 false) with
  | inl b =>
    exact absurd hr71_surv (not_mem_surviving_of_const_ancestor (singleAssign 6 false) hres6 hsib71 hS71r
      ((mem_subtreeLeaves_iff T _ r71).mp hr71).2)
  | inr S71' =>
    obtain ⟨_, _, _, _, _, _, haq71⟩ := unexposed_leaf_spec (singleAssign 6 false) hres6 hq71 hor71 hpd71 hsib71 hS71r
    have hq71_7 : q71 ∈ T19.leavesOf 7 := by
      rcases origPos_leaf (singleAssign 6 false) hres6 hq71 with ⟨p', v', pol', hor', _, hsubq', hsubp', _⟩
      rw [hor71] at hor'; cases hor'
      rcases (mem_leavesOf_iff 7 T p71).mp hp71 with ⟨_, hs7⟩; rw [hs7] at hsubp'; cases hsubp'
      exact (mem_leavesOf_iff 7 T19 q71).mpr ⟨pol', hsubq'⟩
    obtain ⟨_, _, h8a0, _⟩ := f8_min_rigidity T8 hT8eval (by omega)
    have h8q : q71 ∈ T8.leavesOf 0 := (hT8lv 7 q71 (by decide)).mpr hq71_7
    have hf := h8a0 q71 h8q
    rw [hT8abs q71, haq71, habs71] at hf
    cases hf




theorem r9_no_le23 {T : Formula (Fin 9)} (hT : T.eval = r9) (hmin : T.size = formulaSize r9)
    (hle : T.size ≤ 23) : False := by
  have hge19 := r9_size_ge_19 T hT
  have hge2 : 2 ≤ T.size := by omega
  have hsum : T.varCount 0 + T.varCount 1 + T.varCount 2 +
      T.varCount 3 + T.varCount 4 + T.varCount 5 +
      T.varCount 6 + T.varCount 7 + T.varCount 8 = T.size := by
    have := varCountSum_finRange T
    simp [varCountSum, List.finRange] at this
    omega

  have hex3 : ∃ v : Fin 9, 3 ≤ T.varCount v := by
    exact Classical.byContradiction fun hnot => by
      have hall : ∀ v : Fin 9, T.varCount v ≤ 2 := fun v =>
        Classical.byContradiction fun h => hnot ⟨v, by omega⟩
      have := hall 0; have := hall 1; have := hall 2; have := hall 3; have := hall 4
      have := hall 5; have := hall 6; have := hall 7; have := hall 8; omega
  rcases hex3 with ⟨v, hv3⟩
  have hpart := absorbVal_partition_length hge2 v
  have hex_maj : ∃ ε : Bool, 2 ≤ ((T.leavesOf v).filter (fun p => T.absorbVal p == some ε)).length := by
    by_cases h0 : 2 ≤ ((T.leavesOf v).filter (fun p => T.absorbVal p == some false)).length
    · exact ⟨false, h0⟩
    · exact ⟨true, by omega⟩
  rcases hex_maj with ⟨ε, hmaj2⟩
  obtain ⟨T', T8, hres, _, hT8eval, hT8sz, _, _, _⟩ := r9_restrict_var_to_f8 T hT v ε
  have hT'ge19 : 19 ≤ T'.size := by
    have h19 := formulaSize_le T8 hT8eval
    cases ε
    · simp only [Bool.false_eq_true, ↓reduceIte, f8_formula_size] at h19; omega
    · simp only [↓reduceIte, f8d_formula_size] at h19; omega
  have hbound := lemma1_restrict_size_le_of_val r9_not_const hT hmin hge2 v ε hres
  have hle_sum := sibSum_ge_len hge2 ((T.leavesOf v).filter (fun p => T.absorbVal p == some ε))
    (fun p hp => (List.mem_filter.mp (List.mem_filter.mp hp).1).1)
  have := Nat.le_trans (Nat.add_le_add_left hle_sum (T'.size + T.varCount v)) hbound
  omega


theorem r9_no_24 {T : Formula (Fin 9)} (hT : T.eval = r9) (hmin : T.size = formulaSize r9)
    (hsz : T.size = 24) : False := by
  have hge2 : 2 ≤ T.size := by omega
  have hsum : T.varCount 0 + T.varCount 1 + T.varCount 2 +
      T.varCount 3 + T.varCount 4 + T.varCount 5 +
      T.varCount 6 + T.varCount 7 + T.varCount 8 = 24 := by
    have := varCountSum_finRange T
    simp [varCountSum, List.finRange] at this
    omega

  have hge1 : ∀ v : Fin 9, 1 ≤ T.varCount v := fun v =>
    varCount_pos_of_dependsOn (r9_dependsOn v) T hT
  have hle3 : ∀ v : Fin 9, T.varCount v ≤ 3 := by
    intro v; exact Classical.byContradiction fun h4 => by
      have hpart := absorbVal_partition_length hge2 v
      have hex_maj : ∃ ε : Bool, 2 ≤ ((T.leavesOf v).filter (fun p => T.absorbVal p == some ε)).length := by
        by_cases h0 : 2 ≤ ((T.leavesOf v).filter (fun p => T.absorbVal p == some false)).length
        · exact ⟨false, h0⟩
        · exact ⟨true, by omega⟩
      rcases hex_maj with ⟨ε, hmaj2⟩
      obtain ⟨T', T8, hres, _, hT8eval, hT8sz, _, _, _⟩ := r9_restrict_var_to_f8 T hT v ε
      have hT'ge19 : 19 ≤ T'.size := by
        have h19 := formulaSize_le T8 hT8eval
        cases ε
        · simp only [Bool.false_eq_true, ↓reduceIte, f8_formula_size] at h19; omega
        · simp only [↓reduceIte, f8d_formula_size] at h19; omega
      have hbound := lemma1_restrict_size_le_of_val r9_not_const hT hmin hge2 v ε hres
      have hle_sum := sibSum_ge_len hge2 ((T.leavesOf v).filter (fun p => T.absorbVal p == some ε))
        (fun p hp => (List.mem_filter.mp (List.mem_filter.mp hp).1).1)
      have := Nat.le_trans (Nat.add_le_add_left hle_sum (T'.size + T.varCount v)) hbound
      omega

  have hno_c0_1 : ∀ S : Formula (Fin 9), S.eval = r9 → S.size = 24 → (∀ w, S.varCount w ≤ 3) → S.varCount 0 = 1 → False := by
    intro S hS hSsz hSle3 hSc0
    have hSsum : S.varCount 0 + S.varCount 1 + S.varCount 2 +
        S.varCount 3 + S.varCount 4 + S.varCount 5 +
        S.varCount 6 + S.varCount 7 + S.varCount 8 = 24 := by
      have := varCountSum_finRange S
      simp [varCountSum, List.finRange] at this
      omega
    have := hSle3 3; have := hSle3 4; have := hSle3 5; have := hSle3 6; have := hSle3 7; have := hSle3 8
    have h12_ge5 : 5 ≤ S.varCount 1 + S.varCount 2 := by omega
    obtain ⟨S', T7, hres, hT7eval, hT7sz, hT7c0⟩ := r9_restrict_12_to_k7 S hS
    have hnd12 : (S.leavesOf 1 ++ S.leavesOf 2).Nodup :=
      list_nodup_append (S.leavesOf_nodup 1) (S.leavesOf_nodup 2) (fun p h1 h2 => by
        rcases (mem_leavesOf_iff 1 S p).mp h1 with ⟨_, s1⟩
        rcases (mem_leavesOf_iff 2 S p).mp h2 with ⟨_, s2⟩; rw [s1] at s2; cases s2)
    have hdel := size_add_deleted_le _ hres hnd12
      (fun p hp => by rcases List.mem_append.mp hp with h | h <;> exact (List.mem_filter.mp h).1)
      (fun p hp => by
        rcases List.mem_append.mp hp with h1 | h2
        · rcases (mem_leavesOf_iff 1 S p).mp h1 with ⟨pol, hs⟩
          exact not_mem_surviving_of_assigned _ hres hs (b := false) (by simp)
        · rcases (mem_leavesOf_iff 2 S p).mp h2 with ⟨pol, hs⟩
          exact not_mem_surviving_of_assigned _ hres hs (b := true) (by simp))
    rw [List.length_append, leavesOf_length, leavesOf_length, hSsz] at hdel
    have hc0_le : S'.varCount 0 ≤ 1 := by have := varCount_restrict_le _ 0 S S' hres; omega
    have hc0_pos : 1 ≤ T7.varCount 0 :=
      varCount_pos_of_dependsOn (i := 0) ⟨fin7Env false true true false false false false, by decide⟩ T7 hT7eval
    have h21 := k7_single_a_lower T7 hT7eval (by omega)
    omega
  have hge2_var : ∀ v : Fin 9, 2 ≤ T.varCount v := by
    intro v
    by_cases hv1 : T.varCount v = 1
    · exfalso

      have h012 : ∀ a : Fin 9, (a = 0 ∨ a = 1 ∨ a = 2) → T.varCount a = 1 → False := by
        intro a ha hca
        let S := T.mapVars (swapFin9 a 0) (fun _ => false)
        exact hno_c0_1 S (r9_mapVars_swap_in_blk0 ha (Or.inl rfl) hT) (by simpa [S] using hsz)
          (fun w => by rw [varCount_mapVars_invol (swapFin9 a 0) (swapFin9_invol a 0)]; exact hle3 _)
          (by rw [varCount_mapVars_invol (swapFin9 a 0) (swapFin9_invol a 0)]
              rcases ha with rfl | rfl | rfl <;> simp [swapFin9] <;> exact hca)
      fin_cases v
      · exact h012 0 (Or.inl rfl) hv1
      · exact h012 1 (Or.inr (Or.inl rfl)) hv1
      · exact h012 2 (Or.inr (Or.inr rfl)) hv1
      · let T1 := T.mapVars swapBlk01 (fun _ => false)
        have hT1 := r9_mapVars_swapBlk01 hT
        exact hno_c0_1 T1 hT1 (by simpa [T1] using hsz)
          (fun w => by rw [varCount_mapVars_invol swapBlk01 swapBlk01_invol]; exact hle3 _)
          (by rw [varCount_mapVars_invol swapBlk01 swapBlk01_invol]; exact hv1)
      · let T1 := T.mapVars swapBlk01 (fun _ => false)
        let S := T1.mapVars (swapFin9 1 0) (fun _ => false)
        exact hno_c0_1 S (r9_mapVars_swap_in_blk0 (Or.inr (Or.inl rfl)) (Or.inl rfl) (r9_mapVars_swapBlk01 hT))
          (by simpa [S, T1] using hsz)
          (fun w => by rw [varCount_mapVars_invol _ (swapFin9_invol 1 0), varCount_mapVars_invol _ swapBlk01_invol]; exact hle3 _)
          (by rw [varCount_mapVars_invol _ (swapFin9_invol 1 0), varCount_mapVars_invol _ swapBlk01_invol]; exact hv1)
      · let T1 := T.mapVars swapBlk01 (fun _ => false)
        let S := T1.mapVars (swapFin9 2 0) (fun _ => false)
        exact hno_c0_1 S (r9_mapVars_swap_in_blk0 (Or.inr (Or.inr rfl)) (Or.inl rfl) (r9_mapVars_swapBlk01 hT))
          (by simpa [S, T1] using hsz)
          (fun w => by rw [varCount_mapVars_invol _ (swapFin9_invol 2 0), varCount_mapVars_invol _ swapBlk01_invol]; exact hle3 _)
          (by rw [varCount_mapVars_invol _ (swapFin9_invol 2 0), varCount_mapVars_invol _ swapBlk01_invol]; exact hv1)
      · let T1 := T.mapVars swapBlk02 (fun _ => false)
        exact hno_c0_1 T1 (r9_mapVars_swapBlk02 hT) (by simpa [T1] using hsz)
          (fun w => by rw [varCount_mapVars_invol swapBlk02 swapBlk02_invol]; exact hle3 _)
          (by rw [varCount_mapVars_invol swapBlk02 swapBlk02_invol]; exact hv1)
      · let T1 := T.mapVars swapBlk02 (fun _ => false)
        let S := T1.mapVars (swapFin9 1 0) (fun _ => false)
        exact hno_c0_1 S (r9_mapVars_swap_in_blk0 (Or.inr (Or.inl rfl)) (Or.inl rfl) (r9_mapVars_swapBlk02 hT))
          (by simpa [S, T1] using hsz)
          (fun w => by rw [varCount_mapVars_invol _ (swapFin9_invol 1 0), varCount_mapVars_invol _ swapBlk02_invol]; exact hle3 _)
          (by rw [varCount_mapVars_invol _ (swapFin9_invol 1 0), varCount_mapVars_invol _ swapBlk02_invol]; exact hv1)
      · let T1 := T.mapVars swapBlk02 (fun _ => false)
        let S := T1.mapVars (swapFin9 2 0) (fun _ => false)
        exact hno_c0_1 S (r9_mapVars_swap_in_blk0 (Or.inr (Or.inr rfl)) (Or.inl rfl) (r9_mapVars_swapBlk02 hT))
          (by simpa [S, T1] using hsz)
          (fun w => by rw [varCount_mapVars_invol _ (swapFin9_invol 2 0), varCount_mapVars_invol _ swapBlk02_invol]; exact hle3 _)
          (by rw [varCount_mapVars_invol _ (swapFin9_invol 2 0), varCount_mapVars_invol _ swapBlk02_invol]; exact hv1)
    · have := hge1 v; omega

  have hno_blk0_8 : ∀ S : Formula (Fin 9), S.eval = r9 → S.size = formulaSize r9 → S.size = 24 →
      (∀ w, 2 ≤ S.varCount w ∧ S.varCount w ≤ 3) →
      S.varCount 0 + S.varCount 1 + S.varCount 2 = 8 → False := by
    intro S hS hSmin hSsz hSb hS8
    have h0 := hSb 0; have h1 := hSb 1; have h2 := hSb 2
    by_cases hc2 : S.varCount 2 = 2
    · exact r9_no_block_233 hS hSmin hSsz (fun w => (hSb w).2) (by omega) (by omega) hc2
    · by_cases hc1 : S.varCount 1 = 2
      · let S' := S.mapVars (swapFin9 1 2) (fun _ => false)
        exact r9_no_block_233 (r9_mapVars_swap_in_blk0 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hS)
          (by simpa [S'] using hSmin) (by simpa [S'] using hSsz)
          (fun w => by rw [varCount_mapVars_invol _ (swapFin9_invol 1 2)]; exact (hSb _).2)
          (by rw [varCount_mapVars_invol _ (swapFin9_invol 1 2)]; simp [swapFin9]; omega)
          (by rw [varCount_mapVars_invol _ (swapFin9_invol 1 2)]; simp [swapFin9]; omega)
          (by rw [varCount_mapVars_invol _ (swapFin9_invol 1 2)]; simp [swapFin9]; exact hc1)
      · let S' := S.mapVars (swapFin9 0 2) (fun _ => false)
        exact r9_no_block_233 (r9_mapVars_swap_in_blk0 (Or.inl rfl) (Or.inr (Or.inr rfl)) hS)
          (by simpa [S'] using hSmin) (by simpa [S'] using hSsz)
          (fun w => by rw [varCount_mapVars_invol _ (swapFin9_invol 0 2)]; exact (hSb _).2)
          (by rw [varCount_mapVars_invol _ (swapFin9_invol 0 2)]; simp [swapFin9]; omega)
          (by rw [varCount_mapVars_invol _ (swapFin9_invol 0 2)]; simp [swapFin9]; omega)
          (by rw [varCount_mapVars_invol _ (swapFin9_invol 0 2)]; simp [swapFin9]; omega)
  have hB0_ne8 : T.varCount 0 + T.varCount 1 + T.varCount 2 ≠ 8 :=
    fun h => hno_blk0_8 T hT hmin hsz (fun w => ⟨hge2_var w, hle3 w⟩) h
  have hB1_ne8 : T.varCount 3 + T.varCount 4 + T.varCount 5 ≠ 8 := by
    intro h
    let T1 := T.mapVars swapBlk01 (fun _ => false)
    exact hno_blk0_8 T1 (r9_mapVars_swapBlk01 hT) (by simpa [T1] using hmin) (by simpa [T1] using hsz)
      (fun w => by rw [varCount_mapVars_invol swapBlk01 swapBlk01_invol]; exact ⟨hge2_var _, hle3 _⟩)
      (by simp only [T1, varCount_mapVars_invol swapBlk01 swapBlk01_invol, swapBlk01, fin_val_0, fin_val_1, fin_val_2]; exact h)
  have hB2_ne8 : T.varCount 6 + T.varCount 7 + T.varCount 8 ≠ 8 := by
    intro h
    let T1 := T.mapVars swapBlk02 (fun _ => false)
    exact hno_blk0_8 T1 (r9_mapVars_swapBlk02 hT) (by simpa [T1] using hmin) (by simpa [T1] using hsz)
      (fun w => by rw [varCount_mapVars_invol swapBlk02 swapBlk02_invol]; exact ⟨hge2_var _, hle3 _⟩)
      (by simp only [T1, varCount_mapVars_invol swapBlk02 swapBlk02_invol, swapBlk02, fin_val_0, fin_val_1, fin_val_2]; exact h)


  have h0b := hge2_var 0; have h1b := hge2_var 1; have h2b := hge2_var 2
  have h3b := hge2_var 3; have h4b := hge2_var 4; have h5b := hge2_var 5
  have h6b := hge2_var 6; have h7b := hge2_var 7; have h8b := hge2_var 8
  have h0u := hle3 0; have h1u := hle3 1; have h2u := hle3 2
  have h3u := hle3 3; have h4u := hle3 4; have h5u := hle3 5
  have h6u := hle3 6; have h7u := hle3 7; have h8u := hle3 8

  by_cases hB2_6 : T.varCount 6 + T.varCount 7 + T.varCount 8 = 6
  · exact r9_no_dist1 hT hmin hsz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hB1_6 : T.varCount 3 + T.varCount 4 + T.varCount 5 = 6
    · let T1 := T.mapVars swapBlk12 (fun _ => false)
      have hvc := fun w => varCount_mapVars_invol swapBlk12 swapBlk12_invol T w
      exact r9_no_dist1 (r9_mapVars_swapBlk12 hT) (by simpa [T1] using hmin) (by simpa [T1] using hsz)
        (by rw [hvc]; simp [swapBlk12]; omega) (by rw [hvc]; simp [swapBlk12]; omega) (by rw [hvc]; simp [swapBlk12]; omega)
        (by rw [hvc]; simp [swapBlk12]; omega) (by rw [hvc]; simp [swapBlk12]; omega) (by rw [hvc]; simp [swapBlk12]; omega)
        (by rw [hvc]; simp [swapBlk12]; omega) (by rw [hvc]; simp [swapBlk12]; omega) (by rw [hvc]; simp [swapBlk12]; omega)
    · have hB0_6 : T.varCount 0 + T.varCount 1 + T.varCount 2 = 6 := by omega
      let T1 := T.mapVars swapBlk02 (fun _ => false)
      have hvc := fun w => varCount_mapVars_invol swapBlk02 swapBlk02_invol T w
      exact r9_no_dist1 (r9_mapVars_swapBlk02 hT) (by simpa [T1] using hmin) (by simpa [T1] using hsz)
        (by rw [hvc]; simp [swapBlk02]; omega) (by rw [hvc]; simp [swapBlk02]; omega) (by rw [hvc]; simp [swapBlk02]; omega)
        (by rw [hvc]; simp [swapBlk02]; omega) (by rw [hvc]; simp [swapBlk02]; omega) (by rw [hvc]; simp [swapBlk02]; omega)
        (by rw [hvc]; simp [swapBlk02]; omega) (by rw [hvc]; simp [swapBlk02]; omega) (by rw [hvc]; simp [swapBlk02]; omega)


theorem maj3_comp_maj3_formula_size : formulaSize (comp maj3 maj3) = 25 := by
  apply formulaSize_eq_of _ _ (hasFormula_fin (by omega) r9)
  · have hup := formulaSize_comp_le (hasFormula_fin (by omega) maj3) (hasFormula_fin (by omega) maj3)
    rw [maj3_formula_size] at hup
    exact hup
  · intro T0 hT0
    exact Classical.byContradiction fun hlt => by
      obtain ⟨T, hT, hmin⟩ := exists_min_formula (hasFormula_fin (by omega) r9)
      have hle0 := formulaSize_le T0 hT0
      by_cases h23 : T.size ≤ 23
      · exact r9_no_le23 hT hmin h23
      · exact r9_no_24 hT hmin (by omega)




theorem H9m_exact_size {m : Nat} (hm : 0 < m)
    (h : (Fin m → Bool) → Bool) (hdep : DependsOnAll h) (hh : formulaSize h = m) :
    formulaSize (comp (comp maj3 maj3) h) = 25 * m := by
  have heq := comp_readOnce_formula_size (n := 9) (m := m) (by omega) hm r9 r9_not_const h hdep hh
  rw [show comp maj3 maj3 = r9 from rfl, heq, show formulaSize r9 = 25 from maj3_comp_maj3_formula_size]
  exact Nat.mul_comm m 25

end Maj3FormulaSize
