module

public import Maj3FormulaSize.Positions

@[expose] public section

namespace Maj3FormulaSize

open Formula

@[simp] theorem fin_val_0 {n : Nat} : (0 : Fin (n + 1)).val = 0 := rfl
@[simp] theorem fin_val_1 {n : Nat} : (1 : Fin (n + 2)).val = 1 := rfl
@[simp] theorem fin_val_2 {n : Nat} : (2 : Fin (n + 3)).val = 2 := rfl
@[simp] theorem fin_val_3 {n : Nat} : (3 : Fin (n + 4)).val = 3 := rfl
@[simp] theorem fin_val_4 {n : Nat} : (4 : Fin (n + 5)).val = 4 := rfl
@[simp] theorem fin_val_5 {n : Nat} : (5 : Fin (n + 6)).val = 5 := rfl
@[simp] theorem fin_val_6 {n : Nat} : (6 : Fin (n + 7)).val = 6 := rfl
@[simp] theorem fin_val_7 {n : Nat} : (7 : Fin (n + 8)).val = 7 := rfl
@[simp] theorem fin_val_8 {n : Nat} : (8 : Fin (n + 9)).val = 8 := rfl



theorem fin2_eq (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨n, hn⟩; match n with | 0 => exact Or.inl rfl | 1 => exact Or.inr rfl | _ + 2 => omega
theorem fin3_eq (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  rcases x with ⟨n, hn⟩; match n with | 0 => exact Or.inl rfl | 1 => exact Or.inr (Or.inl rfl) | 2 => exact Or.inr (Or.inr rfl) | _ + 3 => omega
theorem fin4_eq (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  rcases x with ⟨n, hn⟩; match n with | 0 => simp | 1 => simp | 2 => simp | 3 => simp | _ + 4 => omega
theorem fin5_eq (x : Fin 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  rcases x with ⟨n, hn⟩; match n with | 0 => simp | 1 => simp | 2 => simp | 3 => simp | 4 => simp | _ + 5 => omega
theorem fin6_eq (x : Fin 6) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  rcases x with ⟨n, hn⟩; match n with | 0 => simp | 1 => simp | 2 => simp | 3 => simp | 4 => simp | 5 => simp | _ + 6 => omega
theorem fin7_eq (x : Fin 7) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by
  rcases x with ⟨n, hn⟩; match n with | 0 => simp | 1 => simp | 2 => simp | 3 => simp | 4 => simp | 5 => simp | 6 => simp | _ + 7 => omega
theorem fin8_eq (x : Fin 8) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by
  rcases x with ⟨n, hn⟩; match n with | 0 => simp | 1 => simp | 2 => simp | 3 => simp | 4 => simp | 5 => simp | 6 => simp | 7 => simp | _ + 8 => omega
theorem fin9_eq (x : Fin 9) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 := by
  rcases x with ⟨n, hn⟩; match n with | 0 => simp | 1 => simp | 2 => simp | 3 => simp | 4 => simp | 5 => simp | 6 => simp | 7 => simp | 8 => simp | _ + 9 => omega

syntax "fin_cases " ident : tactic
macro_rules
  | `(tactic| fin_cases $x) => `(tactic| (
      first
      | (guard_hyp $x : Fin 2; rcases fin2_eq $x with h | h <;> subst h)
      | (guard_hyp $x : Fin 3; rcases fin3_eq $x with h | h | h <;> subst h)
      | (guard_hyp $x : Fin 4; rcases fin4_eq $x with h | h | h | h <;> subst h)
      | (guard_hyp $x : Fin 5; rcases fin5_eq $x with h | h | h | h | h <;> subst h)
      | (guard_hyp $x : Fin 6; rcases fin6_eq $x with h | h | h | h | h | h <;> subst h)
      | (guard_hyp $x : Fin 7; rcases fin7_eq $x with h | h | h | h | h | h | h <;> subst h)
      | (guard_hyp $x : Fin 8; rcases fin8_eq $x with h | h | h | h | h | h | h | h <;> subst h)
      | (guard_hyp $x : Fin 9; rcases fin9_eq $x with h | h | h | h | h | h | h | h | h <;> subst h)))




theorem eval_mono_inc_of_all_pos {α : Type} [DecidableEq α] (x : α) (T : Formula α)
    (hpos : ∀ p ∈ T.leavesOf x, T.polAt p = some true) (env : α → Bool) :
    T.eval (updateEnv env x false) = true → T.eval (updateEnv env x true) = true := by
  induction T with
  | lit v pol =>
    intro h
    by_cases hvx : v = x
    · subst hvx
      have hp : [] ∈ (Formula.lit v pol).leavesOf v := (mem_leavesOf_iff v _ []).mpr ⟨pol, rfl⟩
      have hpol := hpos [] hp
      simp [polAt, subAt] at hpol; subst hpol
      simp [eval, updateEnv] at h
    · simpa [eval, updateEnv, hvx] using h
  | node op l r ihl ihr =>
    have hl : ∀ p ∈ l.leavesOf x, l.polAt p = some true := by
      intro p hp
      rcases (mem_leavesOf_iff x l p).mp hp with ⟨pol, hs⟩
      have := hpos (false :: p) ((mem_leavesOf_iff x _ (false :: p)).mpr ⟨pol, by simpa [subAt] using hs⟩)
      simpa [polAt, subAt] using this
    have hr : ∀ p ∈ r.leavesOf x, r.polAt p = some true := by
      intro p hp
      rcases (mem_leavesOf_iff x r p).mp hp with ⟨pol, hs⟩
      have := hpos (true :: p) ((mem_leavesOf_iff x _ (true :: p)).mpr ⟨pol, by simpa [subAt] using hs⟩)
      simpa [polAt, subAt] using this
    exact GateOp.eval_mono (ihl hl) (ihr hr)


theorem eval_mono_dec_of_all_neg {α : Type} [DecidableEq α] (x : α) (T : Formula α)
    (hneg : ∀ p ∈ T.leavesOf x, T.polAt p = some false) (env : α → Bool) :
    T.eval (updateEnv env x true) = true → T.eval (updateEnv env x false) = true := by
  induction T with
  | lit v pol =>
    intro h
    by_cases hvx : v = x
    · subst hvx
      have hp : [] ∈ (Formula.lit v pol).leavesOf v := (mem_leavesOf_iff v _ []).mpr ⟨pol, rfl⟩
      have hpol := hneg [] hp
      simp [polAt, subAt] at hpol; subst hpol
      simp [eval, updateEnv] at h
    · simpa [eval, updateEnv, hvx] using h
  | node op l r ihl ihr =>
    have hl : ∀ p ∈ l.leavesOf x, l.polAt p = some false := by
      intro p hp
      rcases (mem_leavesOf_iff x l p).mp hp with ⟨pol, hs⟩
      have := hneg (false :: p) ((mem_leavesOf_iff x _ (false :: p)).mpr ⟨pol, by simpa [subAt] using hs⟩)
      simpa [polAt, subAt] using this
    have hr : ∀ p ∈ r.leavesOf x, r.polAt p = some false := by
      intro p hp
      rcases (mem_leavesOf_iff x r p).mp hp with ⟨pol, hs⟩
      have := hneg (true :: p) ((mem_leavesOf_iff x _ (true :: p)).mpr ⟨pol, by simpa [subAt] using hs⟩)
      simpa [polAt, subAt] using this
    exact GateOp.eval_mono (ihl hl) (ihr hr)



theorem both_polarities_of_nonmono {α : Type} [DecidableEq α] {f : (α → Bool) → Bool}
    (x : α) (T : Formula α) (hT : T.eval = f)
    (hinc : ∃ env, f (updateEnv env x false) = false ∧ f (updateEnv env x true) = true)
    (hdec : ∃ env, f (updateEnv env x false) = true ∧ f (updateEnv env x true) = false) :
    (∃ p₁ ∈ T.leavesOf x, T.polAt p₁ = some true) ∧
    (∃ p₂ ∈ T.leavesOf x, T.polAt p₂ = some false) ∧
    2 ≤ T.varCount x := by
  have hpos : ∃ p₁ ∈ T.leavesOf x, T.polAt p₁ = some true := by
    exact Classical.byContradiction fun hno => by
      have hall_neg : ∀ p ∈ T.leavesOf x, T.polAt p = some false := by
        intro p hp
        rcases (mem_leavesOf_iff x T p).mp hp with ⟨pol, hs⟩
        cases pol
        · simp [polAt, hs]
        · exact absurd ⟨p, hp, by simp [polAt, hs]⟩ hno
      rcases hinc with ⟨env, h0, h1⟩
      rw [← hT] at h0 h1
      have := eval_mono_dec_of_all_neg x T hall_neg env h1
      rw [h0] at this; cases this
  have hneg : ∃ p₂ ∈ T.leavesOf x, T.polAt p₂ = some false := by
    exact Classical.byContradiction fun hno => by
      have hall_pos : ∀ p ∈ T.leavesOf x, T.polAt p = some true := by
        intro p hp
        rcases (mem_leavesOf_iff x T p).mp hp with ⟨pol, hs⟩
        cases pol
        · exact absurd ⟨p, hp, by simp [polAt, hs]⟩ hno
        · simp [polAt, hs]
      rcases hdec with ⟨env, h0, h1⟩
      rw [← hT] at h0 h1
      have := eval_mono_inc_of_all_pos x T hall_pos env h0
      rw [h1] at this; cases this
  rcases hpos with ⟨p₁, hp₁, hpol₁⟩
  rcases hneg with ⟨p₂, hp₂, hpol₂⟩
  have hne : p₁ ≠ p₂ := by intro heq; rw [heq, hpol₂] at hpol₁; cases hpol₁
  have h2 : 2 ≤ (T.leavesOf x).length := by
    have hsub : ∀ p, p ∈ [p₁, p₂] → p ∈ T.leavesOf x := by
      intro p hp; simp at hp; rcases hp with rfl | rfl <;> assumption
    have hnd : ([p₁, p₂] : List Pos).Nodup := by simp [hne]
    exact list_length_le_of_subset_nodup hnd hsub
  rw [leavesOf_length] at h2
  exact ⟨⟨p₁, hp₁, hpol₁⟩, ⟨p₂, hp₂, hpol₂⟩, h2⟩


theorem exists_fold_of_not_const_all {α : Type} [DecidableEq α] (ls : List (Formula α))
    (hnc : ¬ IsConstant (fun env => ls.all (fun S => S.eval env))) :
    ∃ F : Formula α, F.eval = (fun env => ls.all (fun S => S.eval env)) ∧
      F.size = (ls.map Formula.size).sum ∧
      (∀ y, F.varCount y = (ls.map (fun S => S.varCount y)).sum) := by
  have hne : ls ≠ [] := by
    intro h; subst h; apply hnc; exact ⟨true, fun _ => rfl⟩
  obtain ⟨F, hF, hsz, hev⟩ := foldGate_some_of_ne_nil .and hne
  exact ⟨F, funext hev, hsz, fun y => foldGate_varCount .and y hF⟩

theorem exists_fold_of_not_const_any {α : Type} [DecidableEq α] (ls : List (Formula α))
    (hnc : ¬ IsConstant (fun env => ls.any (fun S => S.eval env))) :
    ∃ F : Formula α, F.eval = (fun env => ls.any (fun S => S.eval env)) ∧
      F.size = (ls.map Formula.size).sum ∧
      (∀ y, F.varCount y = (ls.map (fun S => S.varCount y)).sum) := by
  have hne : ls ≠ [] := by
    intro h; subst h; apply hnc; exact ⟨false, fun _ => rfl⟩
  obtain ⟨F, hF, hsz, hev⟩ := foldGate_some_of_ne_nil .or hne
  exact ⟨F, funext hev, hsz, fun y => foldGate_varCount .or y hF⟩



def fin2Env (a b : Bool) : Fin 2 → Bool := fun i => match i.val with | 0 => a | _ => b
def fin3Env (a b c : Bool) : Fin 3 → Bool := fun i => match i.val with | 0 => a | 1 => b | _ => c
def fin4Env (a b c d : Bool) : Fin 4 → Bool := fun i => match i.val with | 0 => a | 1 => b | 2 => c | _ => d
def fin5Env (a b c d e : Bool) : Fin 5 → Bool :=
  fun i => match i.val with | 0 => a | 1 => b | 2 => c | 3 => d | _ => e
def fin6Env (a b c d e g : Bool) : Fin 6 → Bool :=
  fun i => match i.val with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => g
def fin7Env (x0 x1 x2 x3 x4 x5 x6 : Bool) : Fin 7 → Bool :=
  fun i => match i.val with | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5 | _ => x6


theorem size_ge_two_of_two_deps {α : Type} [DecidableEq α] {f : (α → Bool) → Bool}
    {x y : α} (hxy : x ≠ y) (hx : DependsOn f x) (hy : DependsOn f y)
    (T : Formula α) (hT : T.eval = f) : 2 ≤ T.size := by
  have h1 := varCount_pos_of_dependsOn hx T hT
  have h2 := varCount_pos_of_dependsOn hy T hT
  have hsum := varCountSum_le_size_of_nodup (xs := [x, y]) (by simp [hxy]) T
  simp [varCountSum] at hsum; omega



theorem and2_not_const : ¬ IsConstant and2 := by
  rintro ⟨b, hb⟩
  have h0 := hb (fin2Env false false)
  have h1 := hb (fin2Env true true)
  simp [and2, fin2Env] at h0 h1; simp_all

theorem or2_not_const : ¬ IsConstant or2 := by
  rintro ⟨b, hb⟩
  have h0 := hb (fin2Env false false)
  have h1 := hb (fin2Env true true)
  simp [or2, fin2Env] at h0 h1; simp_all

theorem xor2_not_const : ¬ IsConstant xor2 := by
  rintro ⟨b, hb⟩
  have h0 := hb (fin2Env false false)
  have h1 := hb (fin2Env true false)
  simp [xor2, fin2Env] at h0 h1; simp_all

theorem maj3_not_const : ¬ IsConstant maj3 := by
  rintro ⟨b, hb⟩
  have h0 := hb (fin3Env false false false)
  have h1 := hb (fin3Env true true true)
  simp [maj3, maj3Val, fin3Env] at h0 h1; simp_all

theorem and2_formula_size : formulaSize and2 = 2 := by
  apply formulaSize_eq_of _ _ (hasFormula_fin (by omega) and2)
  · exact formulaSize_le (.node .and (.lit 0 true) (.lit 1 true))
      (funext fun env => by simp [Formula.eval, GateOp.eval, and2])
  · intro T hT
    refine size_ge_two_of_two_deps (x := 0) (y := 1) (by decide) ?_ ?_ T hT
    · exact ⟨fin2Env false true, by decide⟩
    · exact ⟨fin2Env true false, by decide⟩

theorem or2_formula_size : formulaSize or2 = 2 := by
  have hd : fnDual and2 = or2 := funext fun env => by
    simp [fnDual, and2, or2]
  rw [← hd, formulaSize_fnDual, and2_formula_size]

theorem xor2_formula_size : formulaSize xor2 = 4 := by
  apply formulaSize_eq_of _ _ (hasFormula_fin (by omega) xor2)
  · let T : Formula (Fin 2) :=
      .node .and (.node .or (.lit 0 true) (.lit 1 true))
                 (.node .or (.lit 0 false) (.lit 1 false))
    exact formulaSize_le T (funext fun env => by
      simp [T, Formula.eval, GateOp.eval, xor2]; cases env 0 <;> cases env 1 <;> rfl)
  · intro T hT
    have h0 := (both_polarities_of_nonmono (0 : Fin 2) T hT
      ⟨fin2Env false false, by decide, by decide⟩
      ⟨fin2Env false true, by decide, by decide⟩).2.2
    have h1 := (both_polarities_of_nonmono (1 : Fin 2) T hT
      ⟨fin2Env false false, by decide, by decide⟩
      ⟨fin2Env true false, by decide, by decide⟩).2.2
    have hsum := varCountSum_le_size_of_nodup (xs := [(0 : Fin 2), 1]) (by decide) T
    simp [varCountSum] at hsum; omega


def maj3Formula : Formula (Fin 3) :=
  .node .or (.node .and (.lit 0 true) (.lit 1 true))
            (.node .and (.lit 2 true) (.node .or (.lit 0 true) (.lit 1 true)))

theorem eval_maj3Formula : maj3Formula.eval = maj3 := by
  funext env
  simp [maj3Formula, Formula.eval, GateOp.eval, maj3, maj3Val]

theorem size_maj3Formula : maj3Formula.size = 5 := rfl
theorem depth_maj3Formula : maj3Formula.depth = 3 := rfl

theorem maj3_formula_size : formulaSize maj3 = 5 := by
  apply formulaSize_eq_of (by simpa [size_maj3Formula] using formulaSize_le maj3Formula eval_maj3Formula) _ (hasFormula_fin (by omega) maj3)

  have hmin_ge : 5 ≤ formulaSize maj3 := by
    rcases exists_min_formula (hasFormula_fin (by omega) maj3) with ⟨T, hT, hsz⟩
    rw [← hsz]

    have hc0 := varCount_pos_of_dependsOn (i := 0) ⟨fin3Env false true false, by decide⟩ T hT
    have hc1 := varCount_pos_of_dependsOn (i := 1) ⟨fin3Env true false false, by decide⟩ T hT
    have hc2 := varCount_pos_of_dependsOn (i := 2) ⟨fin3Env true false false, by decide⟩ T hT
    have hsum := varCountSum_finRange T
    simp [varCountSum, List.finRange] at hsum
    have hge3 : 3 ≤ T.size := by omega

    have hres_ge2 : ∀ (i : Fin 3) (b : Bool),
        2 ≤ formulaSizeStar (fnRestrict (singleAssign i b) maj3) := by
      intro i b
      have hother : ∃ j k : Fin 3, j ≠ k ∧ j ≠ i ∧ k ≠ i := by
        fin_cases i
        · exact ⟨1, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 1, by decide, by decide, by decide⟩
      rcases hother with ⟨j, k, hjk, hji, hki⟩
      have hnc : ¬ IsConstant (fnRestrict (singleAssign i b) maj3) := by
        rintro ⟨c, hc⟩
        have h0 := hc (fun _ => false)
        have h1 := hc (fun _ => true)
        fin_cases i <;> cases b <;> simp [fnRestrict, applyAssign, singleAssign, maj3, maj3Val] at h0 h1 <;>
          simp_all
      rw [formulaSizeStar_eq_of_not_const hnc]
      rcases exists_min_formula (hasFormula_fin (by omega) (fnRestrict (singleAssign i b) maj3)) with ⟨S, hS, hSsz⟩
      rw [← hSsz]
      refine size_ge_two_of_two_deps hjk ?_ ?_ S hS
      · refine ⟨fun u => if u = k then !b else false, ?_⟩
        fin_cases i <;> fin_cases j <;> fin_cases k <;> cases b <;>
          first | contradiction | decide
      · refine ⟨fun u => if u = j then !b else false, ?_⟩
        fin_cases i <;> fin_cases j <;> fin_cases k <;> cases b <;>
          first | contradiction | decide
    by_cases h4 : T.size ≤ 4
    · exfalso

      by_cases h2 : 2 ≤ T.varCount 0 ∨ 2 ≤ T.varCount 1 ∨ 2 ≤ T.varCount 2
      · rcases h2 with h | h | h
        · obtain ⟨ε, hε⟩ := lemma1_elim maj3_not_const hT hsz (by omega) 0
          have := hres_ge2 0 ε; omega
        · obtain ⟨ε, hε⟩ := lemma1_elim maj3_not_const hT hsz (by omega) 1
          have := hres_ge2 1 ε; omega
        · obtain ⟨ε, hε⟩ := lemma1_elim maj3_not_const hT hsz (by omega) 2
          have := hres_ge2 2 ε; omega
      ·
        obtain ⟨ε, hε⟩ := lemma1_elim maj3_not_const hT hsz (by omega) 0
        have := hres_ge2 0 ε; omega
    · omega
  intro T hT
  have := formulaSize_le T hT
  omega



theorem maj3_varCountSum_ge {α : Type} [DecidableEq α] {F : (α → Bool) → Bool}
    (T : Formula α) (hT : T.eval = F)
    (x y z : α) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (assign : α → Option Bool) (hassign : ∀ v, v ∉ [x, y, z] → (assign v).isSome)
    (hmatch : ∀ env : Fin 3 → Bool,
      F (applyAssign assign (fun v => if v = x then env 0 else if v = y then env 1 else env 2)) = maj3 env) :
    5 ≤ T.varCount x + T.varCount y + T.varCount z := by
  have hnd : ([x, y, z] : List α).Nodup := by simp [hxy, hxz, hyz]
  have hproj := varCountSum_ge_of_projection T hT [x, y, z] hnd assign hassign
    (fun v => if v = x then 0 else if v = y then 1 else 2) maj3_not_const (fun env => by
      have hfun : (fun v => env (if v = x then 0 else if v = y then 1 else 2)) =
          (fun v => if v = x then env 0 else if v = y then env 1 else env 2) := by
        funext v; split
        · rfl
        · split <;> rfl
      rw [hfun]; exact hmatch env)
  rw [maj3_formula_size] at hproj
  simp [varCountSum] at hproj
  omega




theorem corollary3_1_single_slot {α : Type} [DecidableEq α] {F : (α → Bool) → Bool}
    (w : α) (T : Formula α) (hT : T.eval = F) (hcnt : T.varCount w = 1)
    (U V : List α) (hU : U.Nodup) (hV : V.Nodup)
    (_hwU : w ∉ U) (_hwV : w ∉ V) (hUV : ∀ x, x ∈ U → x ∉ V)
    (lU lV : Nat)
    (hinc : ∃ env0, F (updateEnv env0 w false) = false ∧ F (updateEnv env0 w true) = true)
    (hαU : ∀ Tα : Formula α,
      (∀ env, F (updateEnv env w false) = false → F (updateEnv env w true) = true → Tα.eval env = true) →
      (∀ env, F (updateEnv env w true) = false → Tα.eval env = false) →
      lU ≤ Tα.varCountSum U)
    (hαV : ∀ Tα : Formula α,
      (∀ env, F (updateEnv env w false) = false → F (updateEnv env w true) = true → Tα.eval env = true) →
      (∀ env, F (updateEnv env w true) = false → Tα.eval env = false) →
      lV ≤ Tα.varCountSum V)
    (hβU : ∀ Tβ : Formula α,
      (∀ env, F (updateEnv env w false) = false → F (updateEnv env w true) = true → Tβ.eval env = false) →
      (∀ env, F (updateEnv env w false) = true → Tβ.eval env = true) →
      lU ≤ Tβ.varCountSum U)
    (hβV : ∀ Tβ : Formula α,
      (∀ env, F (updateEnv env w false) = false → F (updateEnv env w true) = true → Tβ.eval env = false) →
      (∀ env, F (updateEnv env w false) = true → Tβ.eval env = true) →
      lV ≤ Tβ.varCountSum V)
    (hα_nc : ∃ e1 e2,
      (F (updateEnv e1 w false) = false ∧ F (updateEnv e1 w true) = true) ∧
      F (updateEnv e2 w true) = false)
    (hβ_nc : ∃ e1 e2,
      (F (updateEnv e1 w false) = false ∧ F (updateEnv e1 w true) = true) ∧
      F (updateEnv e2 w false) = true) :
    1 + 2 * (lU + lV) ≤ T.size := by
  rw [← hT] at hinc
  obtain ⟨andLs, orLs, hsz, _, _, _, hD, hZ1, hO0⟩ := lemma3_single_leaf_decomp w T hcnt hinc
  have hα_not_const : ¬ IsConstant (fun env => andLs.all (fun S => S.eval env)) := by
    rintro ⟨b, hb⟩
    rcases hα_nc with ⟨e1, e2, ⟨h10, h11⟩, h21⟩
    rw [← hT] at h10 h11 h21
    have ha1 := (hD e1 h10 h11).1
    have ha2 := hZ1 e2 h21
    rw [hb e1] at ha1; rw [hb e2] at ha2; simp_all
  have hβ_not_const : ¬ IsConstant (fun env => orLs.any (fun S => S.eval env)) := by
    rintro ⟨b, hb⟩
    rcases hβ_nc with ⟨e1, e2, ⟨h10, h11⟩, h20⟩
    rw [← hT] at h10 h11 h20
    have hb1 := (hD e1 h10 h11).2
    have hb2 := hO0 e2 h20
    rw [hb e1] at hb1; rw [hb e2] at hb2; simp_all
  obtain ⟨Tα, hTα, hszα, _⟩ := exists_fold_of_not_const_all andLs hα_not_const
  obtain ⟨Tβ, hTβ, hszβ, _⟩ := exists_fold_of_not_const_any orLs hβ_not_const
  have hαD : ∀ env, F (updateEnv env w false) = false → F (updateEnv env w true) = true → Tα.eval env = true := by
    intro env h0 h1; rw [hTα]; rw [← hT] at h0 h1; exact (hD env h0 h1).1
  have hαZ : ∀ env, F (updateEnv env w true) = false → Tα.eval env = false := by
    intro env h1; rw [hTα]; rw [← hT] at h1; exact hZ1 env h1
  have hβD : ∀ env, F (updateEnv env w false) = false → F (updateEnv env w true) = true → Tβ.eval env = false := by
    intro env h0 h1; rw [hTβ]; rw [← hT] at h0 h1; exact (hD env h0 h1).2
  have hβO : ∀ env, F (updateEnv env w false) = true → Tβ.eval env = true := by
    intro env h0; rw [hTβ]; rw [← hT] at h0; exact hO0 env h0
  have hα_ge : lU + lV ≤ Tα.size := by
    have h1 := hαU Tα hαD hαZ
    have h2 := hαV Tα hαD hαZ
    have hnd : (U ++ V).Nodup := list_nodup_append hU hV hUV
    have hle := varCountSum_le_size_of_nodup hnd Tα
    rw [varCountSum_append] at hle; omega
  have hβ_ge : lU + lV ≤ Tβ.size := by
    have h1 := hβU Tβ hβD hβO
    have h2 := hβV Tβ hβD hβO
    have hnd : (U ++ V).Nodup := list_nodup_append hU hV hUV
    have hle := varCountSum_le_size_of_nodup hnd Tβ
    rw [varCountSum_append] at hle; omega
  omega




def qAndMaj3 : (Fin 4 → Bool) → Bool := fun x => x 0 && maj3Val (x 1) (x 2) (x 3)
def qOrMaj3  : (Fin 4 → Bool) → Bool := fun x => x 0 || maj3Val (x 1) (x 2) (x 3)

theorem qAndMaj3_not_const : ¬ IsConstant qAndMaj3 := by
  rintro ⟨b, hb⟩
  have h0 := hb (fin4Env false false false false)
  have h1 := hb (fin4Env true true true true)
  simp [qAndMaj3, maj3Val, fin4Env] at h0 h1; simp_all

theorem qAndMaj3_formula_size : formulaSize qAndMaj3 = 6 := by
  apply formulaSize_eq_of _ _ (hasFormula_fin (by omega) qAndMaj3)
  · let T : Formula (Fin 4) := .node .and (.lit 0 true) (maj3Formula.mapVars (fun i => ⟨i.val + 1, by omega⟩) (fun _ => false))
    exact formulaSize_le T (funext fun env => by
      simp [T, Formula.eval, GateOp.eval, maj3Formula, qAndMaj3, maj3Val])
  · intro T hT
    have hc0 : 1 ≤ T.varCount 0 :=
      varCount_pos_of_dependsOn (i := 0) ⟨fin4Env false true true false, by decide⟩ T hT
    have hz : 5 ≤ T.varCount 1 + T.varCount 2 + T.varCount 3 := by
      refine maj3_varCountSum_ge T hT 1 2 3 (by decide) (by decide) (by decide)
        (singleAssign 0 true) (fun v hv => by fin_cases v <;> simp_all [singleAssign]) (fun env => ?_)
      simp [qAndMaj3, maj3, applyAssign, singleAssign]
    have hsum := varCountSum_finRange T
    simp [varCountSum, List.finRange] at hsum
    omega

theorem qOrMaj3_formula_size : formulaSize qOrMaj3 = 6 := by
  have hd : fnDual qAndMaj3 = qOrMaj3 := funext fun env => by
    simp [fnDual, qAndMaj3, qOrMaj3]
    cases env 0 <;> cases env 1 <;> cases env 2 <;> cases env 3 <;> rfl
  rw [← hd, formulaSize_fnDual, qAndMaj3_formula_size]


def maj3AndMaj3 : (Fin 6 → Bool) → Bool :=
  fun x => maj3Val (x 0) (x 1) (x 2) && maj3Val (x 3) (x 4) (x 5)

def maj3OrMaj3 : (Fin 6 → Bool) → Bool :=
  fun x => maj3Val (x 0) (x 1) (x 2) || maj3Val (x 3) (x 4) (x 5)

theorem maj3AndMaj3_formula_size : formulaSize maj3AndMaj3 = 10 := by
  apply formulaSize_eq_of _ _ (hasFormula_fin (by omega) maj3AndMaj3)
  · let Ty := maj3Formula.mapVars (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin 6)) (fun _ => false)
    let Tz := maj3Formula.mapVars (fun i : Fin 3 => (⟨i.val + 3, by omega⟩ : Fin 6)) (fun _ => false)
    exact formulaSize_le (.node .and Ty Tz) (funext fun env => by
      simp [Ty, Tz, Formula.eval, GateOp.eval, maj3Formula, maj3AndMaj3, maj3Val])
  · intro T hT
    have hy : 5 ≤ T.varCount 0 + T.varCount 1 + T.varCount 2 := by
      refine maj3_varCountSum_ge T hT 0 1 2 (by decide) (by decide) (by decide)
        (fun v => if v.val < 3 then none else some true)
        (fun v hv => by fin_cases v <;> simp_all) (fun env => ?_)
      simp [maj3AndMaj3, maj3, maj3Val, applyAssign]
    have hz : 5 ≤ T.varCount 3 + T.varCount 4 + T.varCount 5 := by
      refine maj3_varCountSum_ge T hT 3 4 5 (by decide) (by decide) (by decide)
        (fun v => if v.val < 3 then some true else none)
        (fun v hv => by fin_cases v <;> simp_all) (fun env => ?_)
      simp [maj3AndMaj3, maj3, maj3Val, applyAssign]
    have hsum := varCountSum_finRange T
    simp [varCountSum, List.finRange] at hsum
    omega

theorem maj3OrMaj3_formula_size : formulaSize maj3OrMaj3 = 10 := by
  have hd : fnDual maj3AndMaj3 = maj3OrMaj3 := funext fun env => by
    simp only [fnDual, maj3AndMaj3, maj3OrMaj3, Bool.not_and]
    have h1 : (!maj3Val (!env 0) (!env 1) (!env 2)) = maj3Val (env 0) (env 1) (env 2) := by
      cases env 0 <;> cases env 1 <;> cases env 2 <;> rfl
    have h2 : (!maj3Val (!env 3) (!env 4) (!env 5)) = maj3Val (env 3) (env 4) (env 5) := by
      cases env 3 <;> cases env 4 <;> cases env 5 <;> rfl
    rw [h1, h2]
  rw [← hd, formulaSize_fnDual, maj3AndMaj3_formula_size]


theorem j4_not_const : ¬ IsConstant j4 := by
  rintro ⟨b, hb⟩
  have h0 := hb (fin4Env false false false false)
  have h1 := hb (fin4Env true true true true)
  simp [j4, maj3Val, fin4Env] at h0 h1; simp_all

theorem j4_formula_size : formulaSize j4 = 6 := by
  apply formulaSize_eq_of _ _ (hasFormula_fin (by omega) j4)
  · let T : Formula (Fin 4) :=
      .node .or (.node .and (.lit 0 true) (.lit 1 true))
                (.node .and (.node .and (.lit 2 true) (.lit 3 true)) (.node .or (.lit 0 true) (.lit 1 true)))
    exact formulaSize_le T (funext fun env => by
      simp [T, Formula.eval, GateOp.eval, j4, maj3Val])
  · intro T hT
    have hc2 : 1 ≤ T.varCount 2 :=
      varCount_pos_of_dependsOn (i := 2) ⟨fin4Env true false false true, by decide⟩ T hT
    have hrest : 5 ≤ T.varCount 0 + T.varCount 1 + T.varCount 3 := by
      refine maj3_varCountSum_ge T hT 0 1 3 (by decide) (by decide) (by decide)
        (singleAssign 2 true) (fun v hv => by fin_cases v <;> simp_all [singleAssign]) (fun env => ?_)
      simp [j4, maj3, maj3Val, applyAssign, singleAssign]
    have hsum := varCountSum_finRange T
    simp [varCountSum, List.finRange] at hsum
    omega


theorem j5_single_b_lower (T : Formula (Fin 5)) (hT : T.eval = j5) (hc1 : T.varCount 1 = 1) :
    13 ≤ T.size := by
  have h := corollary3_1_single_slot (w := (1 : Fin 5)) T hT hc1
    [0] [2, 3, 4] (by decide) (by decide) (by decide) (by decide) (by decide) 1 5
    ⟨fin5Env false false true true false, by decide, by decide⟩

    (fun Tα hαD hαZ => by
      have hdep : DependsOn Tα.eval 0 := by
        refine ⟨fin5Env false false false false false, ?_⟩
        have h0 : Tα.eval (updateEnv (fin5Env false false false false false) 0 false) = false :=
          hαZ _ (by decide)
        have h1 : Tα.eval (updateEnv (fin5Env false false false false false) 0 true) = true :=
          hαD _ (by decide) (by decide)
        rw [h0, h1]; decide
      have := varCount_pos_of_dependsOn hdep Tα rfl
      simp [varCountSum]; omega)

    (fun Tα hαD hαZ => by
      have hge := maj3_varCountSum_ge Tα rfl 2 3 4 (by decide) (by decide) (by decide)
        (fun v => if v.val < 2 then some false else none)
        (fun v hv => by fin_cases v <;> simp_all)
        (fun env => by
          cases hm : maj3 env
          · exact hαZ _ (by simp only [j5, applyAssign, updateEnv]; simp [maj3Val]; simpa [maj3, maj3Val] using hm)
          · exact hαD _ (by simp only [j5, applyAssign, updateEnv]; simp [maj3Val])
                        (by simp only [j5, applyAssign, updateEnv]; simp [maj3Val]; simpa [maj3, maj3Val] using hm))
      simp [varCountSum]; omega)

    (fun Tβ hβD hβO => by
      have hdep : DependsOn Tβ.eval 0 := by
        refine ⟨fin5Env false false true true true, ?_⟩
        have h0 : Tβ.eval (updateEnv (fin5Env false false true true true) 0 false) = false :=
          hβD _ (by decide) (by decide)
        have h1 : Tβ.eval (updateEnv (fin5Env false false true true true) 0 true) = true :=
          hβO _ (by decide)
        rw [h0, h1]; decide
      have := varCount_pos_of_dependsOn hdep Tβ rfl
      simp [varCountSum]; omega)

    (fun Tβ hβD hβO => by
      have hge := maj3_varCountSum_ge Tβ rfl 2 3 4 (by decide) (by decide) (by decide)
        (fun v => if v.val < 2 then some true else none)
        (fun v hv => by fin_cases v <;> simp_all)
        (fun env => by
          cases hm : maj3 env
          · exact hβD _ (by simp only [j5, applyAssign, updateEnv]; simp [maj3Val]; simpa [maj3, maj3Val] using hm)
                        (by simp only [j5, applyAssign, updateEnv]; simp [maj3Val])
          · exact hβO _ (by simp only [j5, applyAssign, updateEnv]; simp [maj3Val]; simpa [maj3, maj3Val] using hm))
      simp [varCountSum]; omega)
    ⟨fin5Env false false true true false, fin5Env false false false false false, ⟨by decide, by decide⟩, by decide⟩
    ⟨fin5Env true false false false false, fin5Env true false true true true, ⟨by decide, by decide⟩, by decide⟩
  omega

theorem j5_single_a_lower (T : Formula (Fin 5)) (hT : T.eval = j5) (hc0 : T.varCount 0 = 1) :
    13 ≤ T.size := by
  let swap01 : Fin 5 → Fin 5 := fun i => if i = 0 then 1 else if i = 1 then 0 else i
  let T' := T.mapVars swap01 (fun _ => false)
  have hT' : T'.eval = j5 := funext fun env => by
    simp only [T', eval_mapVars, hT, j5, Bool.false_eq_true, ↓reduceIte]
    exact maj3Val_sym12 (env 1) (env 0) _
  have hc1 : T'.varCount 1 = 1 := by
    have aux : ∀ S : Formula (Fin 5), (S.mapVars swap01 (fun _ => false)).varCount 1 = S.varCount 0 := by
      intro S; induction S with
      | lit v pol => fin_cases v <;> rfl
      | node _ _ _ ihl ihr => simp [mapVars, varCount, ihl, ihr]
    rw [aux]; exact hc0
  have := j5_single_b_lower T' hT' hc1
  simpa [T'] using this


theorem j5_not_const : ¬ IsConstant j5 := by
  rintro ⟨b, hb⟩
  have h0 := hb (fin5Env false false false false false)
  have h1 := hb (fin5Env true true true true true)
  simp [j5, maj3Val, fin5Env] at h0 h1; simp_all

theorem j5_formula_size : formulaSize j5 = 9 := by
  apply formulaSize_eq_of _ _ (hasFormula_fin (by omega) j5)
  · let Tz := maj3Formula.mapVars (fun i : Fin 3 => (⟨i.val + 2, by omega⟩ : Fin 5)) (fun _ => false)
    let T : Formula (Fin 5) :=
      .node .or (.node .and (.lit 0 true) (.lit 1 true))
                (.node .and Tz (.node .or (.lit 0 true) (.lit 1 true)))
    exact formulaSize_le T (funext fun env => by
      simp [T, Tz, Formula.eval, GateOp.eval, maj3Formula, j5, maj3Val])
  · have hmin_ge : 9 ≤ formulaSize j5 := by
      rcases exists_min_formula (hasFormula_fin (by omega) j5) with ⟨T, hT, hsz⟩
      rw [← hsz]
      have hge5 : 5 ≤ T.varCount 2 + T.varCount 3 + T.varCount 4 := by
        refine maj3_varCountSum_ge T hT 2 3 4 (by decide) (by decide) (by decide)
          (fun v => if v = 0 then some true else if v = 1 then some false else none)
          (fun v hv => by fin_cases v <;> simp_all) (fun env => by simp [j5, maj3, maj3Val, applyAssign])
      have hsum := varCountSum_finRange T
      simp [varCountSum, List.finRange] at hsum
      have hge2 : 2 ≤ T.size := by omega

      have hres_ge6 : ∀ (z : Fin 5), z = 2 ∨ z = 3 ∨ z = 4 → ∀ b : Bool,
          6 ≤ formulaSizeStar (fnRestrict (singleAssign z b) j5) := by
        intro z hz b
        have hnc : ¬ IsConstant (fnRestrict (singleAssign z b) j5) := by
          rintro ⟨c, hc⟩
          have h0 := hc (fun _ => false); have h1 := hc (fun _ => true)
          rcases hz with rfl | rfl | rfl <;> cases b <;>
            simp [fnRestrict, applyAssign, singleAssign, j5, maj3Val] at h0 h1 <;>
            simp_all
        rw [formulaSizeStar_eq_of_not_const hnc]
        rcases exists_min_formula (hasFormula_fin (by omega) (fnRestrict (singleAssign z b) j5)) with ⟨S, hS, hSsz⟩
        rw [← hSsz]

        let π : Fin 5 → Fin 4 :=
          if z = 2 then fun i => match i.val with | 0 => 0 | 1 => 1 | 3 => 2 | _ => 3
          else if z = 3 then fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3
          else fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3
        let S4 := S.mapVars π (fun _ => false)
        have htarget : S4.eval = if b then fnDual j4 else j4 := by
          funext env
          simp only [S4, eval_mapVars, hS, fnRestrict, j5, Bool.false_eq_true, ↓reduceIte]
          rcases hz with rfl | rfl | rfl <;> cases b <;>
            simp [π, applyAssign, singleAssign, fnDual, j4, maj3Val] <;>
            (cases env 0 <;> cases env 1 <;> cases env 2 <;> cases env 3 <;> rfl)
        have hle := formulaSize_le S4 htarget
        simp only [S4, size_mapVars] at hle
        cases b
        · simp [j4_formula_size] at hle; exact hle
        · simp [formulaSize_fnDual, j4_formula_size] at hle; exact hle
      by_cases hle8 : T.size ≤ 8
      · exfalso
        by_cases h2 : 2 ≤ T.varCount 2 ∨ 2 ≤ T.varCount 3 ∨ 2 ≤ T.varCount 4
        · rcases h2 with h | h | h
          · obtain ⟨ε, hε⟩ := lemma1_elim j5_not_const hT hsz hge2 2
            have := hres_ge6 2 (Or.inl rfl) ε; omega
          · obtain ⟨ε, hε⟩ := lemma1_elim j5_not_const hT hsz hge2 3
            have := hres_ge6 3 (Or.inr (Or.inl rfl)) ε; omega
          · obtain ⟨ε, hε⟩ := lemma1_elim j5_not_const hT hsz hge2 4
            have := hres_ge6 4 (Or.inr (Or.inr rfl)) ε; omega
        · omega
      · omega
    intro T hT; have := formulaSize_le T hT; omega


theorem j6_single_a_lower (T : Formula (Fin 6)) (hT : T.eval = j6) (hc0 : T.varCount 0 = 1) :
    15 ≤ T.size := by
  have h := corollary3_1_single_slot (w := (0 : Fin 6)) T hT hc0
    [1, 2] [3, 4, 5] (by decide) (by decide) (by decide) (by decide) (by decide) 2 5
    ⟨fin6Env false false false true true false, by decide, by decide⟩

    (fun Tα hαD hαZ => by
      have h1 : 1 ≤ Tα.varCount 1 := varCount_pos_of_dependsOn (i := 1) ⟨fin6Env false false true false false false, by
        have h0 := hαZ (updateEnv (fin6Env false false true false false false) 1 false) (by decide)
        have h1 := hαD (updateEnv (fin6Env false false true false false false) 1 true) (by decide) (by decide)
        rw [h0, h1]; decide⟩ Tα rfl
      have h2 : 1 ≤ Tα.varCount 2 := varCount_pos_of_dependsOn (i := 2) ⟨fin6Env false true false false false false, by
        have h0 := hαZ (updateEnv (fin6Env false true false false false false) 2 false) (by decide)
        have h1 := hαD (updateEnv (fin6Env false true false false false false) 2 true) (by decide) (by decide)
        rw [h0, h1]; decide⟩ Tα rfl
      simp [varCountSum]; omega)

    (fun Tα hαD hαZ => by
      have hge := maj3_varCountSum_ge Tα rfl 3 4 5 (by decide) (by decide) (by decide)
        (fun v => if v.val < 3 then some false else none)
        (fun v hv => by fin_cases v <;> simp_all)
        (fun env => by
          cases hm : maj3 env
          · exact hαZ _ (by simp only [j6, applyAssign, updateEnv]; simp [maj3Val]; simpa [maj3, maj3Val] using hm)
          · exact hαD _ (by simp only [j6, applyAssign, updateEnv]; simp [maj3Val])
                        (by simp only [j6, applyAssign, updateEnv]; simp [maj3Val]; simpa [maj3, maj3Val] using hm))
      simp [varCountSum]; omega)

    (fun Tβ hβD hβO => by
      have h1 : 1 ≤ Tβ.varCount 1 := varCount_pos_of_dependsOn (i := 1) ⟨fin6Env false false true true true true, by
        have h0 := hβD (updateEnv (fin6Env false false true true true true) 1 false) (by decide) (by decide)
        have h1 := hβO (updateEnv (fin6Env false false true true true true) 1 true) (by decide)
        rw [h0, h1]; decide⟩ Tβ rfl
      have h2 : 1 ≤ Tβ.varCount 2 := varCount_pos_of_dependsOn (i := 2) ⟨fin6Env false true false true true true, by
        have h0 := hβD (updateEnv (fin6Env false true false true true true) 2 false) (by decide) (by decide)
        have h1 := hβO (updateEnv (fin6Env false true false true true true) 2 true) (by decide)
        rw [h0, h1]; decide⟩ Tβ rfl
      simp [varCountSum]; omega)

    (fun Tβ hβD hβO => by
      have hge := maj3_varCountSum_ge Tβ rfl 3 4 5 (by decide) (by decide) (by decide)
        (fun v => if v.val < 3 then some true else none)
        (fun v hv => by fin_cases v <;> simp_all)
        (fun env => by
          cases hm : maj3 env
          · exact hβD _ (by simp only [j6, applyAssign, updateEnv]; simp [maj3Val]; simpa [maj3, maj3Val] using hm)
                        (by simp only [j6, applyAssign, updateEnv]; simp [maj3Val])
          · exact hβO _ (by simp only [j6, applyAssign, updateEnv]; simp [maj3Val]; simpa [maj3, maj3Val] using hm))
      simp [varCountSum]; omega)
    ⟨fin6Env false false false true true false, fin6Env false false false false false false, ⟨by decide, by decide⟩, by decide⟩
    ⟨fin6Env false true true false false false, fin6Env false true true true true true, ⟨by decide, by decide⟩, by decide⟩
  omega

theorem j6d_single_a_lower (T : Formula (Fin 6)) (hT : T.eval = fnDual j6) (hc0 : T.varCount 0 = 1) :
    15 ≤ T.size := by
  have hTd : T.dual.eval = j6 := funext fun env => by
    simp [eval_dual, hT, fnDual]
  have := j6_single_a_lower T.dual hTd (by simpa using hc0)
  simpa using this


theorem j6_pq_ge_two (T : Formula (Fin 6)) (hT : T.eval = j6) (hle : T.size ≤ 13) :
    2 ≤ T.varCount 1 ∧ 2 ≤ T.varCount 2 := by
  have hc1 : 1 ≤ T.varCount 1 := varCount_pos_of_dependsOn (i := 1) ⟨fin6Env true false true false false false, by decide⟩ T hT
  have hc2 : 1 ≤ T.varCount 2 := varCount_pos_of_dependsOn (i := 2) ⟨fin6Env true true false false false false, by decide⟩ T hT
  have hq : 2 ≤ T.varCount 2 := by
    by_cases h1 : T.varCount 2 = 1
    · exfalso
      have hnc : ¬ IsConstant (fnRestrict (singleAssign 1 true) j6) := by
        rintro ⟨b, hb⟩
        have h0 := hb (fun _ => false); have h1' := hb (fun _ => true)
        simp [fnRestrict, applyAssign, singleAssign, j6, maj3Val] at h0 h1'; simp_all
      obtain ⟨T', hres, hT'⟩ := restrict_eq_inr_of_not_const (singleAssign 1 true) T hT hnc
      have hlt : T'.size < T.size := size_restrict_lt_of_varCount_pos hc1 hres
      let π : Fin 6 → Fin 5 := fun i => match i.val with | 0 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | _ => 4
      let T5 := T'.mapVars π (fun _ => false)
      have hT5 : T5.eval = j5 := funext fun env => by
        simp only [T5, eval_mapVars, hT', fnRestrict, j6, j5, Bool.false_eq_true, ↓reduceIte]
        simp [π, applyAssign, singleAssign, maj3Val]
      have hvc0 : T'.varCount 1 = 0 := varCount_restrict_eq_zero_of_some (singleAssign 1 true) 1 true (by simp [singleAssign]) T T' hres
      have hvc2_le : T'.varCount 2 ≤ 1 := by
        have := varCount_restrict_le (singleAssign 1 true) 2 T T' hres; omega
      have hvc5 : T5.varCount 1 = T'.varCount 2 := by
        have aux : ∀ S : Formula (Fin 6), S.varCount 1 = 0 → (S.mapVars π (fun _ => false)).varCount 1 = S.varCount 2 := by
          intro S; induction S with
          | lit v pol => intro h0; fin_cases v <;> simp [mapVars, varCount, π] at h0 ⊢
          | node _ l r ihl ihr =>
            intro h0; simp only [varCount] at h0
            simp [mapVars, varCount, ihl (by omega), ihr (by omega)]
        exact aux T' hvc0
      have hdep1 : 1 ≤ T5.varCount 1 :=
        varCount_pos_of_dependsOn (i := 1) ⟨fin5Env false false true true false, by decide⟩ T5 hT5
      have h13 := j5_single_b_lower T5 hT5 (by omega)
      simp [T5] at h13; omega
    · omega
  have hp : 2 ≤ T.varCount 1 := by

    let sw : Fin 6 → Fin 6 := fun i => if i = 1 then 2 else if i = 2 then 1 else i
    let Tsw := T.mapVars sw (fun _ => false)
    have hTsw : Tsw.eval = j6 := funext fun env => by
      simp only [Tsw, eval_mapVars, hT, j6, Bool.false_eq_true, ↓reduceIte]
      simp [sw, Bool.and_comm]
    have hszsw : Tsw.size ≤ 13 := by simpa [Tsw] using hle
    have hc1sw : Tsw.varCount 2 = T.varCount 1 := by
      have aux : ∀ S : Formula (Fin 6), (S.mapVars sw (fun _ => false)).varCount 2 = S.varCount 1 := by
        intro S; induction S with
        | lit v pol => fin_cases v <;> rfl
        | node _ l r ihl ihr => simp [mapVars, varCount, ihl, ihr]
      exact aux T

    by_cases h1 : Tsw.varCount 2 = 1
    · exfalso
      have hc1' : 1 ≤ Tsw.varCount 1 := varCount_pos_of_dependsOn (i := 1) ⟨fin6Env true false true false false false, by decide⟩ Tsw hTsw
      have hnc : ¬ IsConstant (fnRestrict (singleAssign 1 true) j6) := by
        rintro ⟨b, hb⟩
        have h0 := hb (fun _ => false); have h1' := hb (fun _ => true)
        simp [fnRestrict, applyAssign, singleAssign, j6, maj3Val] at h0 h1'; simp_all
      obtain ⟨T', hres, hT'⟩ := restrict_eq_inr_of_not_const (singleAssign 1 true) Tsw hTsw hnc
      have hlt : T'.size < Tsw.size := size_restrict_lt_of_varCount_pos hc1' hres
      let π : Fin 6 → Fin 5 := fun i => match i.val with | 0 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | _ => 4
      let T5 := T'.mapVars π (fun _ => false)
      have hT5 : T5.eval = j5 := funext fun env => by
        simp only [T5, eval_mapVars, hT', fnRestrict, j6, j5, Bool.false_eq_true, ↓reduceIte]
        simp [π, applyAssign, singleAssign, maj3Val]
      have hvc0 : T'.varCount 1 = 0 := varCount_restrict_eq_zero_of_some (singleAssign 1 true) 1 true (by simp [singleAssign]) Tsw T' hres
      have hvc2_le : T'.varCount 2 ≤ 1 := by
        have := varCount_restrict_le (singleAssign 1 true) 2 Tsw T' hres; omega
      have hvc5 : T5.varCount 1 = T'.varCount 2 := by
        have aux : ∀ S : Formula (Fin 6), S.varCount 1 = 0 → (S.mapVars π (fun _ => false)).varCount 1 = S.varCount 2 := by
          intro S; induction S with
          | lit v pol => intro h0; fin_cases v <;> simp [mapVars, varCount, π] at h0 ⊢
          | node _ l r ihl ihr =>
            intro h0; simp only [varCount] at h0
            simp [mapVars, varCount, ihl (by omega), ihr (by omega)]
        exact aux T' hvc0
      have hdep1 : 1 ≤ T5.varCount 1 :=
        varCount_pos_of_dependsOn (i := 1) ⟨fin5Env false false true true false, by decide⟩ T5 hT5
      have h13 := j5_single_b_lower T5 hT5 (by omega)
      simp [T5] at h13; omega
    · omega
  exact ⟨hp, hq⟩

theorem j6d_pq_ge_two (T : Formula (Fin 6)) (hT : T.eval = fnDual j6) (hle : T.size ≤ 13) :
    2 ≤ T.varCount 1 ∧ 2 ≤ T.varCount 2 := by
  have hTd : T.dual.eval = j6 := funext fun env => by
    simp [eval_dual, hT, fnDual]
  simpa using j6_pq_ge_two T.dual hTd (by simpa using hle)


theorem j6_formula_size : formulaSize j6 = 11 := by
  apply formulaSize_eq_of _ _ (hasFormula_fin (by omega) j6)
  · let pq : Formula (Fin 6) := .node .and (.lit 1 true) (.lit 2 true)
    let Tz := maj3Formula.mapVars (fun i : Fin 3 => (⟨i.val + 3, by omega⟩ : Fin 6)) (fun _ => false)
    let T : Formula (Fin 6) :=
      .node .or (.node .and (.lit 0 true) pq)
                (.node .and Tz (.node .or (.lit 0 true) pq))
    exact formulaSize_le T (funext fun env => by
      simp [T, pq, Tz, Formula.eval, GateOp.eval, maj3Formula, j6, maj3Val])
  · intro T hT
    by_cases hle10 : T.size ≤ 10
    · exfalso
      have hp2 := (j6_pq_ge_two T hT (by omega)).1
      have hnc : ¬ IsConstant (fnRestrict (singleAssign 1 true) j6) := by
        rintro ⟨b, hb⟩
        have h0 := hb (fun _ => false); have h1 := hb (fun _ => true)
        simp [fnRestrict, applyAssign, singleAssign, j6, maj3Val] at h0 h1; simp_all
      obtain ⟨T', hres, hT'⟩ := restrict_eq_inr_of_not_const (singleAssign 1 true) T hT hnc
      have hdel := size_add_deleted_le (singleAssign 1 true) hres (T.leavesOf_nodup 1)
        (fun p hp => by rcases (mem_leavesOf_iff 1 T p).mp hp with ⟨pol, hs⟩; exact (mem_leafPos_iff T p).mpr ⟨1, pol, hs⟩)
        (fun p hp => by rcases (mem_leavesOf_iff 1 T p).mp hp with ⟨pol, hs⟩; exact not_mem_surviving_of_assigned (singleAssign 1 true) hres hs (b := true) (by simp [singleAssign]))
      rw [leavesOf_length] at hdel
      let π : Fin 6 → Fin 5 := fun i => match i.val with | 0 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | _ => 4
      let T5 := T'.mapVars π (fun _ => false)
      have hT5 : T5.eval = j5 := funext fun env => by
        simp only [T5, eval_mapVars, hT', fnRestrict, j6, j5, Bool.false_eq_true, ↓reduceIte]
        simp [π, applyAssign, singleAssign, maj3Val]
      have h9 := formulaSize_le T5 hT5
      rw [j5_formula_size] at h9; simp [T5] at h9; omega
    · omega

theorem j6d_formula_size : formulaSize (fnDual j6) = 11 := by
  rw [formulaSize_fnDual, j6_formula_size]

theorem j6_min_counts (T : Formula (Fin 6)) (hT : T.eval = j6) (hsz : T.size = 11) :
    T.varCount 0 = 2 ∧ T.varCount 1 = 2 ∧ T.varCount 2 = 2 ∧
    T.varCount 3 + T.varCount 4 + T.varCount 5 = 5 := by
  have ha : 2 ≤ T.varCount 0 := by
    have hc0 := varCount_pos_of_dependsOn (i := 0) ⟨fin6Env false false false true true false, by decide⟩ T hT
    by_cases h1 : T.varCount 0 = 1
    · have := j6_single_a_lower T hT h1; omega
    · omega
  obtain ⟨hp, hq⟩ := j6_pq_ge_two T hT (by omega)
  have hz : 5 ≤ T.varCount 3 + T.varCount 4 + T.varCount 5 := by
    refine maj3_varCountSum_ge T hT 3 4 5 (by decide) (by decide) (by decide)
      (fun v => if v = 0 then some true else if v.val < 3 then some false else none)
      (fun v hv => by fin_cases v <;> simp_all) (fun env => by simp [j6, maj3, maj3Val, applyAssign])
  have hsum := varCountSum_finRange T
  simp [varCountSum, List.finRange] at hsum
  omega


theorem j7aa_formula_size : formulaSize j7aa = 13 := by
  apply formulaSize_eq_of _ _ (hasFormula_fin (by omega) j7aa)
  · let x23 : Formula (Fin 7) := .node .and (.lit 0 true) (.lit 1 true)
    let y23 : Formula (Fin 7) := .node .and (.lit 2 true) (.lit 3 true)
    let Tz := maj3Formula.mapVars (fun i : Fin 3 => (⟨i.val + 4, by omega⟩ : Fin 7)) (fun _ => false)
    let T : Formula (Fin 7) :=
      .node .or (.node .and x23 y23) (.node .and Tz (.node .or x23 y23))
    exact formulaSize_le T (funext fun env => by
      simp [T, x23, y23, Tz, Formula.eval, GateOp.eval, maj3Formula, j7aa, maj3Val])
  · intro T hT
    by_cases hle12 : T.size ≤ 12
    · exfalso
      have hc0 := varCount_pos_of_dependsOn (i := 0) ⟨fin7Env false true false false true true false, by decide⟩ T hT
      have hc1 := varCount_pos_of_dependsOn (i := 1) ⟨fin7Env true false false false true true false, by decide⟩ T hT
      have hrestrict : ∀ (k : Fin 7), (k = 0 ∨ k = 1) →
          ∃ T6 : Formula (Fin 6), T6.eval = j6 ∧ T6.size + T.varCount k ≤ T.size ∧
          (k = 0 → T6.varCount 0 ≤ T.varCount 1) := by
        intro k hk
        have hnc : ¬ IsConstant (fnRestrict (singleAssign k true) j7aa) := by
          rintro ⟨b, hb⟩
          have h0 := hb (fun _ => false); have h1 := hb (fun _ => true)
          rcases hk with rfl | rfl <;>
            simp [fnRestrict, applyAssign, singleAssign, j7aa, maj3Val] at h0 h1 <;>
            simp_all
        obtain ⟨T', hres, hT'⟩ := restrict_eq_inr_of_not_const (singleAssign k true) T hT hnc
        have hdel := size_add_deleted_le (singleAssign k true) hres (T.leavesOf_nodup k)
          (fun p hp => by rcases (mem_leavesOf_iff k T p).mp hp with ⟨pol, hs⟩; exact (mem_leafPos_iff T p).mpr ⟨k, pol, hs⟩)
          (fun p hp => by rcases (mem_leavesOf_iff k T p).mp hp with ⟨pol, hs⟩; exact not_mem_surviving_of_assigned (singleAssign k true) hres hs (b := true) (by simp [singleAssign]))
        rw [leavesOf_length] at hdel
        let π : Fin 7 → Fin 6 := fun i =>
          match i.val with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | _ => 5
        let T6 := T'.mapVars π (fun _ => false)
        have hT6 : T6.eval = j6 := funext fun env => by
          simp only [T6, eval_mapVars, hT', fnRestrict, j7aa, j6, Bool.false_eq_true, ↓reduceIte]
          rcases hk with rfl | rfl <;> simp [π, applyAssign, singleAssign, maj3Val]
        refine ⟨T6, hT6, by simpa [T6] using hdel, ?_⟩
        intro hk0; subst hk0
        have hv0 : T'.varCount 0 = 0 :=
          varCount_restrict_eq_zero_of_some (singleAssign 0 true) 0 true (by simp [singleAssign]) T T' hres
        have hvc : T6.varCount 0 = T'.varCount 1 := by
          have aux : ∀ S : Formula (Fin 7), S.varCount 0 = 0 → (S.mapVars π (fun _ => false)).varCount 0 = S.varCount 1 := by
            intro S; induction S with
            | lit v pol => intro h0; fin_cases v <;> simp [mapVars, varCount, π] at h0 ⊢
            | node _ l r ihl ihr => intro h0; simp only [varCount] at h0; simp [mapVars, varCount, ihl (by omega), ihr (by omega)]
          exact aux T' hv0
        have := varCount_restrict_le (singleAssign 0 true) 1 T T' hres
        omega
      by_cases h2 : 2 ≤ T.varCount 0
      · obtain ⟨T6, hT6, hdel, _⟩ := hrestrict 0 (Or.inl rfl)
        have := formulaSize_le T6 hT6; rw [j6_formula_size] at this; omega
      · by_cases h2' : 2 ≤ T.varCount 1
        · obtain ⟨T6, hT6, hdel, _⟩ := hrestrict 1 (Or.inr rfl)
          have := formulaSize_le T6 hT6; rw [j6_formula_size] at this; omega
        · obtain ⟨T6, hT6, hdel, hc⟩ := hrestrict 0 (Or.inl rfl)
          have hdep0 := varCount_pos_of_dependsOn (i := 0) ⟨fin6Env false false false true true false, by decide⟩ T6 hT6
          have := j6_single_a_lower T6 hT6 (by have := hc rfl; omega)
          omega
    · omega

theorem j7ao_formula_size : formulaSize j7ao = 13 := by
  apply formulaSize_eq_of _ _ (hasFormula_fin (by omega) j7ao)
  · let x23 : Formula (Fin 7) := .node .and (.lit 0 true) (.lit 1 true)
    let y23 : Formula (Fin 7) := .node .or (.lit 2 true) (.lit 3 true)
    let Tz := maj3Formula.mapVars (fun i : Fin 3 => (⟨i.val + 4, by omega⟩ : Fin 7)) (fun _ => false)
    let T : Formula (Fin 7) :=
      .node .or (.node .and x23 y23) (.node .and Tz (.node .or x23 y23))
    exact formulaSize_le T (funext fun env => by
      simp [T, x23, y23, Tz, Formula.eval, GateOp.eval, maj3Formula, j7ao, maj3Val])
  · intro T hT
    by_cases hle12 : T.size ≤ 12
    · exfalso
      have hc0 := varCount_pos_of_dependsOn (i := 0) ⟨fin7Env false true true false false false false, by decide⟩ T hT
      have hc1 := varCount_pos_of_dependsOn (i := 1) ⟨fin7Env true false true false false false false, by decide⟩ T hT
      have hrestrict : ∀ (k : Fin 7), (k = 0 ∨ k = 1) →
          ∃ T6 : Formula (Fin 6), T6.eval = fnDual j6 ∧ T6.size + T.varCount k ≤ T.size ∧
          (k = 0 → T6.varCount 0 ≤ T.varCount 1) := by
        intro k hk
        have hnc : ¬ IsConstant (fnRestrict (singleAssign k true) j7ao) := by
          rintro ⟨b, hb⟩
          have h0 := hb (fun _ => false); have h1 := hb (fun _ => true)
          rcases hk with rfl | rfl <;>
            simp [fnRestrict, applyAssign, singleAssign, j7ao, maj3Val] at h0 h1 <;>
            simp_all
        obtain ⟨T', hres, hT'⟩ := restrict_eq_inr_of_not_const (singleAssign k true) T hT hnc
        have hdel := size_add_deleted_le (singleAssign k true) hres (T.leavesOf_nodup k)
          (fun p hp => by rcases (mem_leavesOf_iff k T p).mp hp with ⟨pol, hs⟩; exact (mem_leafPos_iff T p).mpr ⟨k, pol, hs⟩)
          (fun p hp => by rcases (mem_leavesOf_iff k T p).mp hp with ⟨pol, hs⟩; exact not_mem_surviving_of_assigned (singleAssign k true) hres hs (b := true) (by simp [singleAssign]))
        rw [leavesOf_length] at hdel
        let π : Fin 7 → Fin 6 := fun i =>
          match i.val with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | _ => 5
        let T6 := T'.mapVars π (fun _ => false)
        have hT6 : T6.eval = fnDual j6 := funext fun env => by
          simp only [T6, eval_mapVars, hT', fnRestrict, j7ao, fnDual, j6, Bool.false_eq_true, ↓reduceIte]
          have hmd : !maj3Val (!env 3) (!env 4) (!env 5) = maj3Val (env 3) (env 4) (env 5) := by
            cases env 3 <;> cases env 4 <;> cases env 5 <;> rfl
          rcases hk with rfl | rfl <;>
            simp [π, applyAssign, singleAssign] <;>
            (cases env 0 <;> cases env 1 <;> cases env 2 <;> cases env 3 <;> cases env 4 <;> cases env 5 <;> rfl)
        refine ⟨T6, hT6, by simpa [T6] using hdel, ?_⟩
        intro hk0; subst hk0
        have hv0 : T'.varCount 0 = 0 :=
          varCount_restrict_eq_zero_of_some (singleAssign 0 true) 0 true (by simp [singleAssign]) T T' hres
        have hvc : T6.varCount 0 = T'.varCount 1 := by
          have aux : ∀ S : Formula (Fin 7), S.varCount 0 = 0 → (S.mapVars π (fun _ => false)).varCount 0 = S.varCount 1 := by
            intro S; induction S with
            | lit v pol => intro h0; fin_cases v <;> simp [mapVars, varCount, π] at h0 ⊢
            | node _ l r ihl ihr => intro h0; simp only [varCount] at h0; simp [mapVars, varCount, ihl (by omega), ihr (by omega)]
          exact aux T' hv0
        have := varCount_restrict_le (singleAssign 0 true) 1 T T' hres
        omega
      by_cases h2 : 2 ≤ T.varCount 0
      · obtain ⟨T6, hT6, hdel, _⟩ := hrestrict 0 (Or.inl rfl)
        have := formulaSize_le T6 hT6; rw [j6d_formula_size] at this; omega
      · by_cases h2' : 2 ≤ T.varCount 1
        · obtain ⟨T6, hT6, hdel, _⟩ := hrestrict 1 (Or.inr rfl)
          have := formulaSize_le T6 hT6; rw [j6d_formula_size] at this; omega
        · obtain ⟨T6, hT6, hdel, hc⟩ := hrestrict 0 (Or.inl rfl)
          have hdep0 := varCount_pos_of_dependsOn (i := 0) ⟨fin6Env false true true false false false, by
            simp [fnDual, j6, maj3Val, fin6Env, updateEnv]⟩ T6 hT6
          have := j6d_single_a_lower T6 hT6 (by have := hc rfl; omega)
          omega
    · omega





theorem j5_optimal_ab_cherries (T : Formula (Fin 5)) (hT : T.eval = j5)
    (hsz : T.size = 9) (hc0 : T.varCount 0 = 2) (hc1 : T.varCount 1 = 2) :
    ∀ p ∈ T.leavesOf 0, ∃ q ∈ T.leavesOf 1, sibPos p = some q := by
  have hmin : T.size = formulaSize j5 := by rw [j5_formula_size, hsz]
  have hge2 : 2 ≤ T.size := by omega

  have hres0 : ∀ ε : Bool, ∃ T', T.restrict (singleAssign 0 ε) = .inr T' ∧
      6 ≤ T'.size ∧ 5 ≤ T'.varCount 2 + T'.varCount 3 + T'.varCount 4 := by
    intro ε
    have hnc : ¬ IsConstant (fnRestrict (singleAssign 0 ε) j5) := by
      rintro ⟨b, hb⟩
      have h0 := hb (fun _ => false); have h1 := hb (fun _ => true)
      cases ε <;> simp [fnRestrict, applyAssign, singleAssign, j5, maj3Val] at h0 h1 <;>
        simp_all
    obtain ⟨T', hres, hT'⟩ := restrict_eq_inr_of_not_const (singleAssign 0 ε) T hT hnc
    let π : Fin 5 → Fin 4 := fun i => match i.val with | 1 => 0 | 2 => 1 | 3 => 2 | _ => 3
    let T4 := T'.mapVars π (fun _ => false)
    have hT4 : T4.eval = if ε then qOrMaj3 else qAndMaj3 := funext fun env => by
      simp only [T4, eval_mapVars, hT', fnRestrict, j5, Bool.false_eq_true, ↓reduceIte]
      cases ε <;> simp [π, applyAssign, singleAssign, qAndMaj3, qOrMaj3, maj3Val] <;>
        (cases env 0 <;> cases env 1 <;> cases env 2 <;> cases env 3 <;> rfl)
    have h6 : 6 ≤ T'.size := by
      have := formulaSize_le T4 hT4; simp [T4] at this
      cases ε <;> simp [qAndMaj3_formula_size, qOrMaj3_formula_size] at this <;> exact this
    have hz5 : 5 ≤ T'.varCount 2 + T'.varCount 3 + T'.varCount 4 := by
      refine maj3_varCountSum_ge T' hT' 2 3 4 (by decide) (by decide) (by decide)
        (fun v => if v = 0 then some ε else if v = 1 then some (!ε) else none)
        (fun v hv => by fin_cases v <;> simp_all)
        (fun env => by
          cases ε <;> simp [fnRestrict, j5, maj3, maj3Val, applyAssign, singleAssign])
    exact ⟨T', hres, h6, hz5⟩

  intro p hp
  rcases (mem_leavesOf_iff 0 T p).mp hp with ⟨polp, hsubp⟩
  obtain ⟨pa, d, op, S, ε, hpd, hop, hsib, habs⟩ :=
    absorbVal_isSome_of_size_ge_two hge2 ((mem_leafPos_iff T p).mpr ⟨0, polp, hsubp⟩)
  obtain ⟨T', hres, h6, hz5⟩ := hres0 ε
  have hbound := lemma1_restrict_size_le_of_val j5_not_const hT hmin hge2 0 ε hres
  dsimp only at hbound
  let absL := (T.leavesOf 0).filter (fun r => T.absorbVal r == some ε)
  have hp_in : p ∈ absL := List.mem_filter.mpr ⟨hp, by simp [habs]⟩

  have hS_le1 : S.size = 1 := by
    have hle_sum : S.size ≤ (((T.leavesOf 0).filter (fun p => T.absorbVal p == some ε)).map
        (fun p => match sibPos p with | some s => (T.subtreeLeaves s).length | none => 0)).sum := by
      have aux : ∀ (ls : List Pos) (f : Pos → Nat), p ∈ ls → f p ≤ (ls.map f).sum := by
        intro ls f hm; induction ls with
        | nil => cases hm
        | cons a as ih =>
          rcases List.mem_cons.mp hm with rfl | hm'
          · simp
          · simp; have := ih hm'; omega
      have := aux ((T.leavesOf 0).filter (fun p => T.absorbVal p == some ε))
        (fun p => match sibPos p with | some s => (T.subtreeLeaves s).length | none => 0) hp_in
      simpa [hpd, sibPos_append, subtreeLeaves_length hsib] using this
    have hle' : T'.size + T.varCount 0 + S.size ≤ T.size :=
      Nat.le_trans (Nat.add_le_add_left hle_sum (T'.size + T.varCount 0)) hbound
    have hpos := S.size_pos
    omega

  cases S with
  | node _ l r => simp [size] at hS_le1; have := l.size_pos; have := r.size_pos; omega
  | lit v pols =>


    have hv0 : v ≠ 0 := by
      have hz := lemma1_sib_varCount_zero j5_not_const hT hmin hp hpd hsib
      intro h; subst h; simp [varCount] at hz

    have hsumZ : T.varCount 2 + T.varCount 3 + T.varCount 4 = 5 := by
      have hsum := varCountSum_finRange T
      simp [varCountSum, List.finRange] at hsum; omega
    have hv_not_Z : v ≠ 2 ∧ v ≠ 3 ∧ v ≠ 4 := by
      have hdel_sib : pa ++ [!d] ∉ survivingLeaves (singleAssign 0 ε) T T' := by

        obtain ⟨op', l0, r0, hpa, hchild, hsib'⟩ :=
          subAt_parent_of_leaf ((mem_leafPos_iff T p).mpr ⟨0, polp, hsubp⟩) hpd
        have hop_eq : op' = op := by simp [parentOp, hpd, splitLast_append, hpa] at hop; exact hop
        subst hop_eq
        have hev := evalLit_absorbVal hsubp hop habs
        rw [hpd] at hsubp
        have hpa_const : (Formula.node op' l0 r0).restrict (singleAssign 0 ε) = .inl op'.absorb := by
          cases d
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hchild hsib'
            rw [hchild] at hsubp; cases hsubp
            simp only [restrict, singleAssign, ↓reduceIte, hev]
            cases r0.restrict (singleAssign 0 ε) <;> simp
          · simp only [↓reduceIte, Bool.not_true] at hchild hsib'
            rw [hchild] at hsubp; cases hsubp
            simp only [restrict, singleAssign, ↓reduceIte, hev]
            cases l0.restrict (singleAssign 0 ε) <;> simp
        exact not_mem_surviving_of_const_ancestor (singleAssign 0 ε) hres hpa hpa_const ⟨[!d], rfl⟩

      have hdrop : ∀ z : Fin 5, v = z → T'.varCount z + 1 ≤ T.varCount z := by
        intro z hvz; subst hvz
        let survZ := (T'.leavesOf v).filterMap (origPos (singleAssign 0 ε) T)
        have hnd : ((pa ++ [!d]) :: survZ).Nodup := by
          rw [List.nodup_cons]
          refine ⟨?_, ?_⟩
          · intro hm
            rcases List.mem_filterMap.mp hm with ⟨q, hq, hor⟩
            have hqleaf : q ∈ T'.leafPos := (List.mem_filter.mp hq).1
            exact hdel_sib ((survivingLeaves_mem_iff (singleAssign 0 ε) hres _).mpr ⟨q, hqleaf, hor⟩)
          · have hsub_nd : ∀ (qs : List Pos), qs.Nodup → (qs.filterMap (origPos (singleAssign 0 ε) T)).Nodup := by
              intro qs hqnd; induction qs with
              | nil => exact List.nodup_nil
              | cons a as ih =>
                rcases List.nodup_cons.mp hqnd with ⟨ha, hqnd'⟩
                cases ho : origPos (singleAssign 0 ε) T a with
                | none => simp [ho, ih hqnd']
                | some u =>
                  simp only [List.filterMap_cons, ho, List.nodup_cons]
                  refine ⟨?_, ih hqnd'⟩
                  intro hm'; rcases List.mem_filterMap.mp hm' with ⟨b, hb, hob⟩
                  exact ha ((origPos_inj _ _ ho hob) ▸ hb)
            exact hsub_nd _ (T'.leavesOf_nodup v)
        have hsub : ∀ r ∈ (pa ++ [!d]) :: survZ, r ∈ T.leavesOf v := by
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact (mem_leavesOf_iff v T _).mpr ⟨pols, hsib⟩
          · rcases List.mem_filterMap.mp hr' with ⟨q, hq, hor⟩
            rcases (mem_leavesOf_iff v T' q).mp hq with ⟨polq, hsubq⟩
            rcases origPos_leaf (singleAssign 0 ε) hres ((mem_leafPos_iff T' q).mpr ⟨v, polq, hsubq⟩) with
              ⟨p', v', pol', hor', _, hsubq', hsubp', _⟩
            rw [hor] at hor'; cases hor'
            rw [hsubq] at hsubq'; cases hsubq'
            exact (mem_leavesOf_iff v T r).mpr ⟨polq, hsubp'⟩
        have hlen_surv : survZ.length = T'.varCount v := by
          rw [← leavesOf_length v T']
          have aux : ∀ qs : List Pos, (∀ q ∈ qs, (origPos (singleAssign 0 ε) T q).isSome) →
              (qs.filterMap (origPos (singleAssign 0 ε) T)).length = qs.length := by
            intro qs hall; induction qs with
            | nil => rfl
            | cons a as ih =>
              have hs := hall a (List.mem_cons_self ..)
              cases ho : origPos (singleAssign 0 ε) T a with
              | none => simp [ho] at hs
              | some u => simp [ho, ih (fun b hb => hall b (List.mem_cons_of_mem a hb))]
          refine aux _ (fun q hq => ?_)
          rcases origPos_leaf (singleAssign 0 ε) hres (List.mem_filter.mp hq).1 with ⟨p', _, _, hor', _, _, _, _⟩
          simp [hor']
        have hle := list_length_le_of_subset_nodup hnd hsub
        rw [List.length_cons, hlen_surv, leavesOf_length] at hle
        exact hle
      have hle2 := varCount_restrict_le (singleAssign 0 ε) 2 T T' hres
      have hle3 := varCount_restrict_le (singleAssign 0 ε) 3 T T' hres
      have hle4 := varCount_restrict_le (singleAssign 0 ε) 4 T T' hres
      refine ⟨fun hv2 => ?_, fun hv3 => ?_, fun hv4 => ?_⟩
      · have := hdrop 2 hv2; omega
      · have := hdrop 3 hv3; omega
      · have := hdrop 4 hv4; omega
    have hv1 : v = 1 := by fin_cases v <;> simp_all
    subst hv1
    exact ⟨pa ++ [!d], (mem_leavesOf_iff 1 T _).mpr ⟨pols, hsib⟩, by rw [hpd, sibPos_append]⟩





theorem lemma6_j6_triples (T : Formula (Fin 6)) (hT : T.eval = j6) (hsz : T.size = 11) :
    ∃ u₁ u₂ : Pos, ∃ τ₁ τ₂ : Formula (Fin 6),
      Incomp u₁ u₂ ∧ T.subAt u₁ = some τ₁ ∧ T.subAt u₂ = some τ₂ ∧
      τ₁.size = 3 ∧ τ₂.size = 3 ∧
      τ₁.varCount 0 = 1 ∧ τ₁.varCount 1 = 1 ∧ τ₁.varCount 2 = 1 ∧
      τ₂.varCount 0 = 1 ∧ τ₂.varCount 1 = 1 ∧ τ₂.varCount 2 = 1 ∧
      (∀ z : Fin 6, 3 ≤ z.val → τ₁.varCount z = 0 ∧ τ₂.varCount z = 0) := by
  obtain ⟨hc0, hc1, hc2, hZ5⟩ := j6_min_counts T hT hsz



  have hrestrict_one : ∀ (v_fix v_keep : Fin 6), (v_fix = 1 ∧ v_keep = 2) ∨ (v_fix = 2 ∧ v_keep = 1) →
      ∀ pa_leaf ∈ T.leavesOf 0,
      ∃ u S, T.subAt u = some S ∧ pa_leaf ∈ T.subtreeLeaves u ∧
        (∃ pk ∈ T.leavesOf v_keep, pk ∈ T.subtreeLeaves u) ∧
        (∀ r ∈ T.subtreeLeaves u, r = pa_leaf ∨ r ∈ T.leavesOf v_keep ∨ r ∈ T.leavesOf v_fix) ∧
        (∀ r ∈ T.subtreeLeaves u, r ∈ T.leavesOf 0 → r = pa_leaf) := by
    intro v_fix v_keep hpair pa_leaf hpa_mem
    have hnc : ¬ IsConstant (fnRestrict (singleAssign v_fix true) j6) := by
      rintro ⟨b, hb⟩
      have h0 := hb (fun _ => false); have h1 := hb (fun _ => true)
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [fnRestrict, applyAssign, singleAssign, j6, maj3Val] at h0 h1 <;>
        simp_all
    obtain ⟨T', hres, hT'⟩ := restrict_eq_inr_of_not_const (singleAssign v_fix true) T hT hnc

    let π : Fin 6 → Fin 5 :=
      if v_fix = 1 then fun i => match i.val with | 0 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | _ => 4
      else fun i => match i.val with | 0 => 0 | 1 => 1 | 3 => 2 | 4 => 3 | _ => 4
    let T5 := T'.mapVars π (fun _ => false)
    have hT5 : T5.eval = j5 := funext fun env => by
      simp only [T5, eval_mapVars, hT', fnRestrict, j6, j5, Bool.false_eq_true, ↓reduceIte]
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [π, applyAssign, singleAssign, maj3Val]

    have h9le : 9 ≤ T'.size := by
      have := formulaSize_le T5 hT5; rw [j5_formula_size] at this; simpa [T5] using this
    have hDdel : ∀ r ∈ T.leavesOf v_fix, r ∉ survivingLeaves (singleAssign v_fix true) T T' := by
      intro r hr; rcases (mem_leavesOf_iff v_fix T r).mp hr with ⟨pol, hs⟩
      exact not_mem_surviving_of_assigned (singleAssign v_fix true) hres hs (b := true) (by simp [singleAssign])
    have hDsub : ∀ r ∈ T.leavesOf v_fix, r ∈ T.leafPos := by
      intro r hr; rcases (mem_leavesOf_iff v_fix T r).mp hr with ⟨pol, hs⟩
      exact (mem_leafPos_iff T r).mpr ⟨v_fix, pol, hs⟩
    have hdel_le := size_add_deleted_le (singleAssign v_fix true) hres (T.leavesOf_nodup v_fix) hDsub hDdel
    have hvfix_cnt : (T.leavesOf v_fix).length = 2 := by
      rw [leavesOf_length]; rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hT'9 : T'.size = 9 := by omega
    have htight : T'.size + (T.leavesOf v_fix).length = T.size := by omega

    have hall_surv := mem_surviving_of_tight_deleted (singleAssign v_fix true) hres
      (T.leavesOf_nodup v_fix) hDsub hDdel htight
    have hT'vfix0 : T'.varCount v_fix = 0 :=
      varCount_restrict_eq_zero_of_some (singleAssign v_fix true) v_fix true (by simp [singleAssign]) T T' hres

    have hT'cnt : ∀ x : Fin 6, x ≠ v_fix → T'.varCount x = T.varCount x := by
      intro x hx
      have hle := varCount_restrict_le (singleAssign v_fix true) x T T' hres

      have hge : T.varCount x ≤ T'.varCount x := by
        rw [← leavesOf_length x T, ← leavesOf_length x T']
        have hch : ∀ p, ∃ q : Pos, p ∈ T.leavesOf x → q ∈ T'.leavesOf x ∧ origPos (singleAssign v_fix true) T q = some p := by
          intro p
          by_cases hpx : p ∈ T.leavesOf x
          · rcases (mem_leavesOf_iff x T p).mp hpx with ⟨pol, hsubp⟩
            have hp_not_fix : p ∉ T.leavesOf v_fix := by
              intro hm; rcases (mem_leavesOf_iff v_fix T p).mp hm with ⟨_, hs'⟩
              rw [hsubp] at hs'; cases hs'; exact hx rfl
            have hsurv := hall_surv p ((mem_leafPos_iff T p).mpr ⟨x, pol, hsubp⟩) hp_not_fix
            rcases (survivingLeaves_mem_iff (singleAssign v_fix true) hres p).mp hsurv with ⟨q, hq, hor⟩
            rcases origPos_leaf (singleAssign v_fix true) hres hq with ⟨p', v', pol', hor', _, hsubq', hsubp', _⟩
            rw [hor] at hor'; cases hor'; rw [hsubp] at hsubp'; cases hsubp'
            exact ⟨q, fun _ => ⟨(mem_leavesOf_iff x T' q).mpr ⟨pol, hsubq'⟩, hor⟩⟩
          · exact ⟨[], fun h => absurd h hpx⟩
        let g : Pos → Pos := fun p => Classical.choose (hch p)
        refine list_length_le_of_inj (T.leavesOf_nodup x) g ?_ (fun p hp => (Classical.choose_spec (hch p) hp).1)
        intro p₁ p₂ hp₁ hp₂ hgeq
        have h1 : origPos (singleAssign v_fix true) T (g p₁) = some p₁ := (Classical.choose_spec (hch p₁) hp₁).2
        have h2 : origPos (singleAssign v_fix true) T (g p₂) = some p₂ := (Classical.choose_spec (hch p₂) hp₂).2
        rw [hgeq] at h1; rw [h1] at h2; cases h2; rfl
      omega

    have hT5_c0 : T5.varCount 0 = 2 := by
      have aux : ∀ S : Formula (Fin 6), S.varCount v_fix = 0 → (S.mapVars π (fun _ => false)).varCount 0 = S.varCount 0 := by
        intro S; induction S with
        | lit v pol => intro h0; rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases v <;> simp [mapVars, varCount, π] at h0 ⊢
        | node _ l r ihl ihr => intro h0; simp only [varCount] at h0; simp [mapVars, varCount, ihl (by omega), ihr (by omega)]
      rw [aux T' hT'vfix0, hT'cnt 0 (by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide), hc0]
    have hT5_c1 : T5.varCount 1 = 2 := by
      have aux : ∀ S : Formula (Fin 6), S.varCount v_fix = 0 → (S.mapVars π (fun _ => false)).varCount 1 = S.varCount v_keep := by
        intro S; induction S with
        | lit v pol => intro h0; rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases v <;> simp [mapVars, varCount, π] at h0 ⊢
        | node _ l r ihl ihr => intro h0; simp only [varCount] at h0; simp [mapVars, varCount, ihl (by omega), ihr (by omega)]
      rw [aux T' hT'vfix0, hT'cnt v_keep (by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)]
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption

    rcases (mem_leavesOf_iff 0 T pa_leaf).mp hpa_mem with ⟨pol_a, hsub_a⟩
    have hpa_not_fix : pa_leaf ∉ T.leavesOf v_fix := by
      intro hm; rcases (mem_leavesOf_iff v_fix T pa_leaf).mp hm with ⟨_, hs'⟩
      rw [hsub_a] at hs'; cases hs'
      rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
    have hpa_surv := hall_surv pa_leaf ((mem_leafPos_iff T pa_leaf).mpr ⟨0, pol_a, hsub_a⟩) hpa_not_fix
    rcases (survivingLeaves_mem_iff (singleAssign v_fix true) hres pa_leaf).mp hpa_surv with ⟨qa_leaf, hqa_leaf, hor_a⟩

    have hsubAt_mapVars : ∀ (S : Formula (Fin 6)) (q : Pos),
        (S.mapVars π (fun _ => false)).subAt q = (S.subAt q).map (fun F => F.mapVars π (fun _ => false)) := by
      intro S q; induction S generalizing q with
      | lit _ _ => cases q <;> simp [mapVars, subAt]
      | node _ l r ihl ihr => cases q with | nil => simp [mapVars, subAt] | cons d q' => cases d <;> simp [mapVars, subAt, ihl, ihr]
    rcases origPos_leaf (singleAssign v_fix true) hres hqa_leaf with ⟨pa', v', pol', hor', _, hsub_qa, hsub_pa', _⟩
    rw [hor_a] at hor'; cases hor'; rw [hsub_a] at hsub_pa'; cases hsub_pa'
    have hqa_in_T5 : qa_leaf ∈ T5.leavesOf 0 := by
      rw [mem_leavesOf_iff]
      refine ⟨pol_a, ?_⟩
      rw [hsubAt_mapVars, hsub_qa]
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [mapVars, π]

    obtain ⟨qk_leaf, hqk_in_T5, hsib_q⟩ :=
      j5_optimal_ab_cherries T5 hT5 (by simpa [T5] using hT'9) hT5_c0 hT5_c1 qa_leaf hqa_in_T5

    simp only [sibPos, Option.map_eq_some_iff] at hsib_q
    rcases hsib_q with ⟨⟨qa, d⟩, hsp, rfl⟩
    rw [splitLast_eq_some_iff] at hsp

    have hqk_sub_T' : ∃ polk, T'.subAt (qa ++ [!d]) = some (.lit v_keep polk) := by
      rcases (mem_leavesOf_iff 1 T5 (qa ++ [!d])).mp hqk_in_T5 with ⟨polk, hsub5⟩
      rw [hsubAt_mapVars] at hsub5
      cases hq' : T'.subAt (qa ++ [!d]) with
      | none => simp [hq'] at hsub5
      | some S0 =>
        cases S0 with
        | node _ _ _ => simp [hq', mapVars] at hsub5
        | lit vk pol0 =>
          simp [hq', mapVars] at hsub5
          rcases hsub5 with ⟨hπ, rfl⟩
          have hvk_ne : vk ≠ v_fix := by
            intro heq
            have hmem := (mem_leavesOf_iff v_fix T' (qa ++ [!d])).mpr ⟨pol0, heq ▸ hq'⟩
            have hpos := List.length_pos_of_mem hmem
            rw [leavesOf_length, hT'vfix0] at hpos; omega
          have hvk_eq : vk = v_keep := by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases vk <;> simp_all [π]
          subst hvk_eq; exact ⟨pol0, rfl⟩
    rcases hqk_sub_T' with ⟨polk, hsub_qk⟩
    have hqk_leaf : qa ++ [!d] ∈ T'.leafPos := (mem_leafPos_iff T' _).mpr ⟨v_keep, polk, hsub_qk⟩
    rcases origPos_leaf (singleAssign v_fix true) hres hqk_leaf with ⟨pk_leaf, vk', polk', hor_k, hpk_leaf, hsub_qk', hsub_pk, _⟩
    rw [hsub_qk] at hsub_qk'; cases hsub_qk'
    have hpk_mem : pk_leaf ∈ T.leavesOf v_keep := (mem_leavesOf_iff v_keep T pk_leaf).mpr ⟨polk, hsub_pk⟩
    obtain ⟨op_qa, l_qa, r_qa, hsub_qa_node, _, _⟩ := subAt_parent_of_leaf hqa_leaf hsp
    obtain ⟨u, S, hor_u, hsub_u, _⟩ := origPos_subAt (singleAssign v_fix true) hres hsub_qa_node
    refine ⟨u, S, hsub_u, ?_, ⟨pk_leaf, hpk_mem, ?_⟩, ?_, ?_⟩
    ·
      rw [mem_subtreeLeaves_iff]
      refine ⟨(mem_leafPos_iff T pa_leaf).mpr ⟨0, pol_a, hsub_a⟩, ?_⟩
      exact (origPos_prefix_iff _ T hor_u hor_a).mp ⟨[d], hsp.symm⟩
    ·
      rw [mem_subtreeLeaves_iff]
      refine ⟨hpk_leaf, ?_⟩
      exact (origPos_prefix_iff _ T hor_u hor_k).mp ⟨[!d], rfl⟩
    ·
      intro r hr
      rw [mem_subtreeLeaves_iff] at hr
      by_cases hfix : r ∈ T.leavesOf v_fix
      · exact Or.inr (Or.inr hfix)
      · have hsurv_r := hall_surv r hr.1 hfix
        rcases (survivingLeaves_mem_iff (singleAssign v_fix true) hres r).mp hsurv_r with ⟨qr, hqr_leaf, hor_r⟩
        have hqa_pref : qa <+: qr := (origPos_prefix_iff _ T hor_u hor_r).mpr hr.2


        rcases hqa_pref with ⟨t, rfl⟩
        cases t with
        | nil =>
          simp at hqr_leaf
          rcases (mem_leafPos_iff T' qa).mp hqr_leaf with ⟨_, _, hs⟩
          rw [hsub_qa_node] at hs; cases hs
        | cons dt ts =>
          by_cases hdt : dt = d
          · rw [hdt] at hqr_leaf hor_r
            have heq : qa ++ d :: ts = qa_leaf := by
              have hpref : qa_leaf <+: qa ++ d :: ts := by rw [hsp]; exact ⟨ts, by simp⟩
              exact Classical.byContradiction fun hne => (leafPos_incomp hqa_leaf hqr_leaf (Ne.symm hne)).1 hpref
            rw [heq, hor_a] at hor_r; cases hor_r; exact Or.inl rfl
          · have hdt' : dt = !d := by cases dt <;> cases d <;> simp_all
            rw [hdt'] at hqr_leaf hor_r
            have heq : qa ++ (!d) :: ts = qa ++ [!d] := by
              have hpref : qa ++ [!d] <+: qa ++ (!d) :: ts := ⟨ts, by simp⟩
              exact Classical.byContradiction fun hne => (leafPos_incomp hqk_leaf hqr_leaf (Ne.symm hne)).1 hpref
            rw [heq, hor_k] at hor_r; cases hor_r; exact Or.inr (Or.inl hpk_mem)
    ·
      intro r hr hr0
      by_cases hfix : r ∈ T.leavesOf v_fix
      · rcases (mem_leavesOf_iff 0 T r).mp hr0 with ⟨_, h0⟩
        rcases (mem_leavesOf_iff v_fix T r).mp hfix with ⟨_, h1⟩
        rw [h0] at h1; cases h1; rcases hpair with ⟨h', _⟩ | ⟨h', _⟩ <;> simp at h'
      · rw [mem_subtreeLeaves_iff] at hr
        have hsurv_r := hall_surv r hr.1 hfix
        rcases (survivingLeaves_mem_iff (singleAssign v_fix true) hres r).mp hsurv_r with ⟨qr, hqr_leaf, hor_r⟩
        have hqa_pref : qa <+: qr := (origPos_prefix_iff _ T hor_u hor_r).mpr hr.2
        rcases hqa_pref with ⟨t, rfl⟩
        cases t with
        | nil =>
          simp at hqr_leaf; rcases (mem_leafPos_iff T' qa).mp hqr_leaf with ⟨_, _, hs⟩
          rw [hsub_qa_node] at hs; cases hs
        | cons dt ts =>
          by_cases hdt : dt = d
          · rw [hdt] at hqr_leaf hor_r
            have heq : qa ++ d :: ts = qa_leaf := by
              have hpref : qa_leaf <+: qa ++ d :: ts := by rw [hsp]; exact ⟨ts, by simp⟩
              exact Classical.byContradiction fun hne => (leafPos_incomp hqa_leaf hqr_leaf (Ne.symm hne)).1 hpref
            rw [heq, hor_a] at hor_r; cases hor_r; rfl
          · have hdt' : dt = !d := by cases dt <;> cases d <;> simp_all
            rw [hdt'] at hqr_leaf hor_r
            have heq : qa ++ (!d) :: ts = qa ++ [!d] := by
              have hpref : qa ++ [!d] <+: qa ++ (!d) :: ts := ⟨ts, by simp⟩
              exact Classical.byContradiction fun hne => (leafPos_incomp hqk_leaf hqr_leaf (Ne.symm hne)).1 hpref
            rw [heq, hor_k] at hor_r; cases hor_r
            rcases (mem_leavesOf_iff 0 T pk_leaf).mp hr0 with ⟨_, h0⟩
            rw [hsub_pk] at h0; cases h0; rcases hpair with ⟨_, h'⟩ | ⟨_, h'⟩ <;> simp at h'

  have hlen0 : (T.leavesOf 0).length = 2 := by rw [leavesOf_length, hc0]
  cases ha_list : T.leavesOf 0 with
  | nil => simp [ha_list] at hlen0
  | cons a₁ rest =>
    cases rest with
    | nil => simp [ha_list] at hlen0
    | cons a₂ rest' =>
      cases rest' with
      | cons _ _ => simp [ha_list] at hlen0
      | nil =>
        have hnd0 := T.leavesOf_nodup 0
        rw [ha_list] at hnd0
        have ha12 : a₁ ≠ a₂ := by simp at hnd0; exact hnd0
        have ha₁ : a₁ ∈ T.leavesOf 0 := by rw [ha_list]; simp
        have ha₂ : a₂ ∈ T.leavesOf 0 := by rw [ha_list]; simp

        have mkTriple : ∀ a_leaf ∈ T.leavesOf 0,
            ∃ w τ, T.subAt w = some τ ∧ a_leaf ∈ T.subtreeLeaves w ∧
              (∃ p1 ∈ T.leavesOf 1, p1 ∈ T.subtreeLeaves w) ∧
              (∃ p2 ∈ T.leavesOf 2, p2 ∈ T.subtreeLeaves w) ∧
              (∀ r ∈ T.subtreeLeaves w, r ∈ T.leavesOf 0 → r = a_leaf) ∧
              (∀ r ∈ T.subtreeLeaves w, r ∈ T.leavesOf 0 ∨ r ∈ T.leavesOf 1 ∨ r ∈ T.leavesOf 2) := by
          intro a_leaf ha_m
          obtain ⟨u, Su, hsu, hau, ⟨pq, hpq, hpqu⟩, hmemu, huniq_u⟩ := hrestrict_one 1 2 (Or.inl ⟨rfl, rfl⟩) a_leaf ha_m
          obtain ⟨v, Sv, hsv, hav, ⟨pp, hpp, hppv⟩, hmemv, huniq_v⟩ := hrestrict_one 2 1 (Or.inr ⟨rfl, rfl⟩) a_leaf ha_m
          have hau' := (mem_subtreeLeaves_iff T u a_leaf).mp hau
          have hav' := (mem_subtreeLeaves_iff T v a_leaf).mp hav
          rcases prefix_comparable_of_common_desc hau'.2 hav'.2 with huv | hvu
          ·
            have hppu : pp ∈ T.subtreeLeaves u := by
              rw [mem_subtreeLeaves_iff] at hppv ⊢
              exact ⟨hppv.1, prefix_trans huv hppv.2⟩
            refine ⟨u, Su, hsu, hau, ⟨pp, hpp, hppu⟩, ⟨pq, hpq, hpqu⟩, huniq_u, ?_⟩
            intro r hr
            rcases hmemu r hr with rfl | h2 | h1
            · exact Or.inl ha_m
            · exact Or.inr (Or.inr h2)
            · exact Or.inr (Or.inl h1)
          ·
            have hpqv : pq ∈ T.subtreeLeaves v := by
              rw [mem_subtreeLeaves_iff] at hpqu ⊢
              exact ⟨hpqu.1, prefix_trans hvu hpqu.2⟩
            refine ⟨v, Sv, hsv, hav, ⟨pp, hpp, hppv⟩, ⟨pq, hpq, hpqv⟩, huniq_v, ?_⟩
            intro r hr
            rcases hmemv r hr with rfl | h1 | h2
            · exact Or.inl ha_m
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr h2)
        obtain ⟨u₁, τ₁, hsu₁, ha₁u₁, ⟨p1₁, hp1₁, hp1₁u₁⟩, ⟨p2₁, hp2₁, hp2₁u₁⟩, huniq₁, hall₁⟩ := mkTriple a₁ ha₁
        obtain ⟨u₂, τ₂, hsu₂, ha₂u₂, ⟨p1₂, hp1₂, hp1₂u₂⟩, ⟨p2₂, hp2₂, hp2₂u₂⟩, huniq₂, hall₂⟩ := mkTriple a₂ ha₂

        have hin : Incomp u₁ u₂ := by
          constructor
          · intro h12
            have ha₂in₁ : a₂ ∈ T.subtreeLeaves u₁ := by
              rw [mem_subtreeLeaves_iff] at ha₂u₂ ⊢
              exact ⟨ha₂u₂.1, prefix_trans h12 ha₂u₂.2⟩
            exact ha12 (huniq₁ a₂ ha₂in₁ ha₂).symm
          · intro h21
            have ha₁in₂ : a₁ ∈ T.subtreeLeaves u₂ := by
              rw [mem_subtreeLeaves_iff] at ha₁u₁ ⊢
              exact ⟨ha₁u₁.1, prefix_trans h21 ha₁u₁.2⟩
            exact ha12 (huniq₂ a₁ ha₁in₂ ha₁)

        have hsub_cnt_ge1 : ∀ (u : Pos) (τ : Formula (Fin 6)) (x : Fin 6) (r : Pos),
            T.subAt u = some τ → r ∈ T.leavesOf x → r ∈ T.subtreeLeaves u → 1 ≤ τ.varCount x := by
          intro u τ x r hsu hrx hru
          rw [mem_subtreeLeaves_iff] at hru
          rcases hru.2 with ⟨t, rfl⟩
          rcases (mem_leavesOf_iff x T _).mp hrx with ⟨pol, hsubr⟩
          rw [subAt_append, hsu] at hsubr
          have hm : t ∈ τ.leavesOf x := (mem_leavesOf_iff x τ t).mpr ⟨pol, hsubr⟩
          rw [← leavesOf_length x τ]; have := List.length_pos_of_mem hm; omega
        have hsub_noZ : ∀ (u : Pos) (τ : Formula (Fin 6)),
            T.subAt u = some τ →
            (∀ r ∈ T.subtreeLeaves u, r ∈ T.leavesOf 0 ∨ r ∈ T.leavesOf 1 ∨ r ∈ T.leavesOf 2) →
            ∀ z : Fin 6, 3 ≤ z.val → τ.varCount z = 0 := by
          intro u τ hsu hall z hz
          cases Nat.eq_zero_or_pos (τ.varCount z) with
          | inl h0 => exact h0
          | inr hpos =>
            exfalso
            rw [← leavesOf_length] at hpos
            cases hl : τ.leavesOf z with
            | nil => simp [hl] at hpos
            | cons t _ =>
              have htm : t ∈ τ.leavesOf z := by simp [hl]
              rcases (mem_leavesOf_iff z τ t).mp htm with ⟨pol, hsubt⟩
              have hru : u ++ t ∈ T.subtreeLeaves u := by
                rw [mem_subtreeLeaves_iff]
                refine ⟨(mem_leafPos_iff T _).mpr ⟨z, pol, by rw [subAt_append, hsu]; exact hsubt⟩, ⟨t, rfl⟩⟩
              have hsub_ut : T.subAt (u ++ t) = some (.lit z pol) := by rw [subAt_append, hsu]; exact hsubt
              rcases hall (u ++ t) hru with h0 | h1 | h2
              · rcases (mem_leavesOf_iff 0 T _).mp h0 with ⟨_, h'⟩; rw [hsub_ut] at h'; cases h'; simp at hz
              · rcases (mem_leavesOf_iff 1 T _).mp h1 with ⟨_, h'⟩; rw [hsub_ut] at h'; cases h'; simp at hz
              · rcases (mem_leavesOf_iff 2 T _).mp h2 with ⟨_, h'⟩; rw [hsub_ut] at h'; cases h'; simp at hz
        have hτ₁_0 : 1 ≤ τ₁.varCount 0 := hsub_cnt_ge1 u₁ τ₁ 0 a₁ hsu₁ ha₁ ha₁u₁
        have hτ₁_1 : 1 ≤ τ₁.varCount 1 := hsub_cnt_ge1 u₁ τ₁ 1 p1₁ hsu₁ hp1₁ hp1₁u₁
        have hτ₁_2 : 1 ≤ τ₁.varCount 2 := hsub_cnt_ge1 u₁ τ₁ 2 p2₁ hsu₁ hp2₁ hp2₁u₁
        have hτ₂_0 : 1 ≤ τ₂.varCount 0 := hsub_cnt_ge1 u₂ τ₂ 0 a₂ hsu₂ ha₂ ha₂u₂
        have hτ₂_1 : 1 ≤ τ₂.varCount 1 := hsub_cnt_ge1 u₂ τ₂ 1 p1₂ hsu₂ hp1₂ hp1₂u₂
        have hτ₂_2 : 1 ≤ τ₂.varCount 2 := hsub_cnt_ge1 u₂ τ₂ 2 p2₂ hsu₂ hp2₂ hp2₂u₂
        have hτ₁_noZ := hsub_noZ u₁ τ₁ hsu₁ hall₁
        have hτ₂_noZ := hsub_noZ u₂ τ₂ hsu₂ hall₂

        have hdisj_cnt : ∀ x : Fin 6, τ₁.varCount x + τ₂.varCount x ≤ T.varCount x := by
          intro x
          let l1 := (τ₁.leavesOf x).map (u₁ ++ ·)
          let l2 := (τ₂.leavesOf x).map (u₂ ++ ·)
          have hnd1 : l1.Nodup := list_nodup_map (fun _ _ h => List.append_cancel_left h) (τ₁.leavesOf_nodup x)
          have hnd2 : l2.Nodup := list_nodup_map (fun _ _ h => List.append_cancel_left h) (τ₂.leavesOf_nodup x)
          have hnd12 : (l1 ++ l2).Nodup := list_nodup_append hnd1 hnd2 (fun r hr1 hr2 => by
            rcases List.mem_map.mp hr1 with ⟨t₁, ht₁, rfl⟩
            rcases List.mem_map.mp hr2 with ⟨t₂, ht₂, heq⟩
            rcases prefix_comparable_of_common_desc ⟨t₁, rfl⟩ ⟨t₂, heq⟩ with h | h
            · exact hin.1 h
            · exact hin.2 h)
          have hsub12 : ∀ r ∈ l1 ++ l2, r ∈ T.leavesOf x := by
            intro r hr
            rcases List.mem_append.mp hr with hr1 | hr2
            · rcases List.mem_map.mp hr1 with ⟨t, ht, rfl⟩
              rcases (mem_leavesOf_iff x τ₁ t).mp ht with ⟨pol, hs⟩
              exact (mem_leavesOf_iff x T _).mpr ⟨pol, by rw [subAt_append, hsu₁]; exact hs⟩
            · rcases List.mem_map.mp hr2 with ⟨t, ht, rfl⟩
              rcases (mem_leavesOf_iff x τ₂ t).mp ht with ⟨pol, hs⟩
              exact (mem_leavesOf_iff x T _).mpr ⟨pol, by rw [subAt_append, hsu₂]; exact hs⟩
          have hle := list_length_le_of_subset_nodup hnd12 hsub12
          simp [l1, l2, leavesOf_length] at hle
          exact hle
        have hd0 := hdisj_cnt 0
        have hd1 := hdisj_cnt 1
        have hd2 := hdisj_cnt 2
        have hsum1 := varCountSum_finRange τ₁; simp [varCountSum, List.finRange] at hsum1
        have hsum2 := varCountSum_finRange τ₂; simp [varCountSum, List.finRange] at hsum2
        have h13 := hτ₁_noZ 3 (by decide); have h14 := hτ₁_noZ 4 (by decide); have h15 := hτ₁_noZ 5 (by decide)
        have h23 := hτ₂_noZ 3 (by decide); have h24 := hτ₂_noZ 4 (by decide); have h25 := hτ₂_noZ 5 (by decide)
        refine ⟨u₁, u₂, τ₁, τ₂, hin, hsu₁, hsu₂, by omega, by omega,
          by omega, by omega, by omega, by omega, by omega, by omega,
          fun z hz => ⟨hτ₁_noZ z hz, hτ₂_noZ z hz⟩⟩


theorem lemma6_j6d_triples (T : Formula (Fin 6)) (hT : T.eval = fnDual j6) (hsz : T.size = 11) :
    ∃ u₁ u₂ : Pos, ∃ τ₁ τ₂ : Formula (Fin 6),
      Incomp u₁ u₂ ∧ T.subAt u₁ = some τ₁ ∧ T.subAt u₂ = some τ₂ ∧
      τ₁.size = 3 ∧ τ₂.size = 3 ∧
      τ₁.varCount 0 = 1 ∧ τ₁.varCount 1 = 1 ∧ τ₁.varCount 2 = 1 ∧
      τ₂.varCount 0 = 1 ∧ τ₂.varCount 1 = 1 ∧ τ₂.varCount 2 = 1 ∧
      (∀ z : Fin 6, 3 ≤ z.val → τ₁.varCount z = 0 ∧ τ₂.varCount z = 0) := by
  have hTd : T.dual.eval = j6 := funext fun env => by
    simp [eval_dual, hT, fnDual]
  obtain ⟨u₁, u₂, τ₁, τ₂, hin, hsu₁, hsu₂, h1, h2, h3, h4, h5, h6, h7, h8, hZ⟩ :=
    lemma6_j6_triples T.dual hTd (by simpa using hsz)
  rw [subAt_dual] at hsu₁ hsu₂
  rcases Option.map_eq_some_iff.mp hsu₁ with ⟨τ₁', hsu₁', rfl⟩
  rcases Option.map_eq_some_iff.mp hsu₂ with ⟨τ₂', hsu₂', rfl⟩
  exact ⟨u₁, u₂, τ₁', τ₂', hin, hsu₁', hsu₂',
    by simpa using h1, by simpa using h2,
    by simpa using h3, by simpa using h4, by simpa using h5,
    by simpa using h6, by simpa using h7, by simpa using h8,
    fun z hz => by simpa using hZ z hz⟩

end Maj3FormulaSize
