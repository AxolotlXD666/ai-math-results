module

public import Maj3FormulaSize.MajMaj

@[expose] public section

namespace Maj3FormulaSize

open Formula





theorem single_leaf_pol_true_of_rising {α : Type} [DecidableEq α] {T : Formula α} {v : α}
    (hc1 : T.varCount v = 1) (env : α → Bool)
    (h0 : T.eval (updateEnv env v false) = false)
    (h1 : T.eval (updateEnv env v true) = true) :
    ∀ p ∈ T.leavesOf v, T.polAt p = some true := by
  intro p hp
  rcases (mem_leavesOf_iff v T p).mp hp with ⟨polp, hsubp⟩
  cases polp
  · exfalso
    have hall : ∀ q ∈ T.leavesOf v, T.polAt q = some false := by
      intro q hq
      have hlen : (T.leavesOf v).length = 1 := by rw [leavesOf_length, hc1]
      cases hl : T.leavesOf v with
      | nil => simp [hl] at hlen
      | cons a rest =>
        cases rest with
        | cons _ _ => simp [hl] at hlen
        | nil =>
          rw [hl] at hp hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
          subst hp; subst hq; simp [polAt, hsubp]
    have hcontra := eval_mono_dec_of_all_neg v T hall env h1
    rw [h0] at hcontra; cases hcontra
  · simp [polAt, hsubp]





def q4Pol (flipB : Bool) : (Fin 4 → Bool) → Bool :=
  fun x => maj3Val (x 0) (evalLit flipB (x 1)) (x 2 != x 3)

theorem q4Pol_true_eq : q4Pol true = q4 := by
  funext x; simp [q4Pol, q4, evalLit]

theorem q4_not_const : ¬ IsConstant q4 := by
  rintro ⟨b, hb⟩
  have h0 := hb (fin4Env false false false false)
  have h1 := hb (fin4Env true true false false)
  simp [q4, maj3Val, fin4Env] at h0 h1; simp_all

theorem q4_single_a_lower (T : Formula (Fin 4)) (hT : T.eval = q4)
    (hc0 : T.varCount 0 = 1) : 11 ≤ T.size := by
  have h11 := corollary3_1_single_slot (0 : Fin 4) T hT hc0
    [1] [2, 3] (by decide) (by decide) (by decide) (by decide) (by intro x hx; simp at hx; subst hx; decide)
    1 4
    ⟨fin4Env false true false false, by decide, by decide⟩
    (fun Tα hD hZ1 => by
      have h1 : 1 ≤ Tα.varCount 1 := varCount_pos_of_dependsOn (i := 1) ⟨fin4Env false false false false, by
        have ha := hZ1 (updateEnv (fin4Env false false false false) 1 false) (by decide)
        have hb := hD (updateEnv (fin4Env false false false false) 1 true) (by decide) (by decide)
        rw [ha, hb]; decide⟩ Tα rfl
      simp [varCountSum]; exact h1)
    (fun Tα hD hZ1 => by
      have h2 := (both_polarities_of_nonmono (2 : Fin 4) Tα rfl
        ⟨fin4Env false false false false,
          hZ1 _ (by decide), hD _ (by decide) (by decide)⟩
        ⟨fin4Env false false false true,
          hD _ (by decide) (by decide), hZ1 _ (by decide)⟩).2.2
      have h3 := (both_polarities_of_nonmono (3 : Fin 4) Tα rfl
        ⟨fin4Env false false false false,
          hZ1 _ (by decide), hD _ (by decide) (by decide)⟩
        ⟨fin4Env false false true false,
          hD _ (by decide) (by decide), hZ1 _ (by decide)⟩).2.2
      simp [varCountSum]; omega)
    (fun Tβ hD hO0 => by
      have h1 : 1 ≤ Tβ.varCount 1 := varCount_pos_of_dependsOn (i := 1) ⟨fin4Env false false true false, by
        have ha := hD (updateEnv (fin4Env false false true false) 1 false) (by decide) (by decide)
        have hb := hO0 (updateEnv (fin4Env false false true false) 1 true) (by decide)
        rw [ha, hb]; decide⟩ Tβ rfl
      simp [varCountSum]; exact h1)
    (fun Tβ hD hO0 => by
      have h2 := (both_polarities_of_nonmono (2 : Fin 4) Tβ rfl
        ⟨fin4Env false true false false,
          hD _ (by decide) (by decide), hO0 _ (by decide)⟩
        ⟨fin4Env false true false true,
          hO0 _ (by decide), hD _ (by decide) (by decide)⟩).2.2
      have h3 := (both_polarities_of_nonmono (3 : Fin 4) Tβ rfl
        ⟨fin4Env false true false false,
          hD _ (by decide) (by decide), hO0 _ (by decide)⟩
        ⟨fin4Env false true true false,
          hO0 _ (by decide), hD _ (by decide) (by decide)⟩).2.2
      simp [varCountSum]; omega)
    ⟨fin4Env false true false false, fin4Env false false false false, ⟨by decide, by decide⟩, by decide⟩
    ⟨fin4Env false true false false, fin4Env false true true false, ⟨by decide, by decide⟩, by decide⟩
  omega

theorem q4_single_b_lower (T : Formula (Fin 4)) (hT : T.eval = q4)
    (hc1 : T.varCount 1 = 1) : 11 ≤ T.size := by
  let sw : Fin 4 → Fin 4 := fun i => match i.val with | 0 => 1 | 1 => 0 | 2 => 2 | _ => 3
  let T' := T.mapVars sw (fun _ => false)
  have hT' : T'.eval = q4 := by
    funext env; simp only [T', eval_mapVars, hT, Bool.false_eq_true, ↓reduceIte, q4, sw,
      fin_val_0, fin_val_1, fin_val_2, fin_val_3]
    exact maj3Val_sym12 _ _ _
  have hc0 : T'.varCount 0 = 1 := by
    rw [varCount_mapVars_invol sw (fun x => by fin_cases x <;> rfl)]
    exact hc1
  have h11 := q4_single_a_lower T' hT' hc0
  simpa [T'] using h11

theorem q4Pol_single_b_lower (flipB : Bool) (T : Formula (Fin 4)) (hT : T.eval = q4Pol flipB)
    (hc1 : T.varCount 1 = 1) : 11 ≤ T.size := by
  cases flipB
  · let T' := T.mapVars id (fun i => i == 1)
    have hT' : T'.eval = q4 := by
      funext env; simp only [T', eval_mapVars, hT, q4Pol, q4, evalLit, id,
        show ((0 : Fin 4) == 1) = false by decide, show ((1 : Fin 4) == 1) = true by decide,
        show ((2 : Fin 4) == 1) = false by decide, show ((3 : Fin 4) == 1) = false by decide,
        Bool.false_eq_true, ↓reduceIte]
      cases env 0 <;> cases env 1 <;> cases (env 2 != env 3) <;> rfl
    have hc1' : T'.varCount 1 = 1 := by
      have aux : ∀ S : Formula (Fin 4), (S.mapVars id (fun i => i == 1)).varCount 1 = S.varCount 1 := by
        intro S; induction S with | lit u pol => simp [mapVars, varCount] | node _ l r ihl ihr => simp [mapVars, varCount, ihl, ihr]
      rw [aux]; exact hc1
    have := q4_single_b_lower T' hT' hc1'
    simpa [T'] using this
  · exact q4_single_b_lower T (q4Pol_true_eq ▸ hT) hc1


theorem q4_formula_size : formulaSize q4 = 8 := by
  apply formulaSize_eq_of _ _ (hasFormula_fin (by omega) q4)
  · let x23 : Formula (Fin 4) :=
      .node .and (.node .or (.lit 2 true) (.lit 3 true)) (.node .or (.lit 2 false) (.lit 3 false))
    let T : Formula (Fin 4) :=
      .node .or (.node .and (.lit 0 true) (.lit 1 true))
                (.node .and (.node .or (.lit 0 true) (.lit 1 true)) x23)
    exact formulaSize_le T (funext fun env => by
      simp only [T, x23, Formula.eval, GateOp.eval, evalLit, q4]
      cases env 0 <;> cases env 1 <;> cases env 2 <;> cases env 3 <;> rfl)
  · intro T hT
    have h0pos := varCount_pos_of_dependsOn (i := 0) ⟨fin4Env false true false false, by decide⟩ T hT
    have h1pos := varCount_pos_of_dependsOn (i := 1) ⟨fin4Env true false false false, by decide⟩ T hT
    by_cases h01 : T.varCount 0 = 1
    · have := q4_single_a_lower T hT h01; omega
    · by_cases h11 : T.varCount 1 = 1
      · have := q4_single_b_lower T hT h11; omega
      · have ⟨_, _, hc2⟩ := both_polarities_of_nonmono (2 : Fin 4) T hT
          ⟨fin4Env false true false false, by decide, by decide⟩
          ⟨fin4Env false true false true, by decide, by decide⟩
        have ⟨_, _, hc3⟩ := both_polarities_of_nonmono (3 : Fin 4) T hT
          ⟨fin4Env false true false false, by decide, by decide⟩
          ⟨fin4Env false true true false, by decide, by decide⟩
        have hsum := varCountSum_finRange T
        simp [varCountSum, List.finRange] at hsum
        omega

theorem q4Pol_formula_size (flipB : Bool) : formulaSize (q4Pol flipB) = 8 := by
  cases flipB
  · apply formulaSize_eq_of _ _ (hasFormula_fin (by omega) (q4Pol false))
    · obtain ⟨T, hT, hsz⟩ := exists_min_formula (hasFormula_fin (by omega) q4)
      let T' := T.mapVars id (fun i => i == 1)
      have hT' : T'.eval = q4Pol false := by
        funext env; simp only [T', eval_mapVars, hT, q4, q4Pol, evalLit, id,
          show ((0 : Fin 4) == 1) = false by decide, show ((1 : Fin 4) == 1) = true by decide,
          show ((2 : Fin 4) == 1) = false by decide, show ((3 : Fin 4) == 1) = false by decide,
          Bool.false_eq_true, ↓reduceIte]
      have hle := formulaSize_le T' hT'
      rw [size_mapVars, hsz, q4_formula_size] at hle; exact hle
    · intro T hT
      let T' := T.mapVars id (fun i => i == 1)
      have hT' : T'.eval = q4 := by
        funext env; simp only [T', eval_mapVars, hT, q4, q4Pol, evalLit, id,
          show ((0 : Fin 4) == 1) = false by decide, show ((1 : Fin 4) == 1) = true by decide,
          show ((2 : Fin 4) == 1) = false by decide, show ((3 : Fin 4) == 1) = false by decide,
          Bool.false_eq_true, ↓reduceIte]
        cases env 0 <;> cases env 1 <;> cases (env 2 != env 3) <;> rfl
      have hle := formulaSize_le T' hT'
      rw [size_mapVars, q4_formula_size] at hle; exact hle
  · rw [q4Pol_true_eq, q4_formula_size]






theorem q4_min_rigidity (T : Formula (Fin 4)) (hT : T.eval = q4) (hsz : T.size = 8) :
    T.varCount 0 = 2 ∧ T.varCount 1 = 2 ∧ T.varCount 2 = 2 ∧ T.varCount 3 = 2 ∧
    (∀ p ∈ T.leavesOf 0, ∃ s ∈ T.leavesOf 1, sibPos p = some s) ∧
    (∀ p ∈ T.leavesOf 1, ∃ s ∈ T.leavesOf 0, sibPos p = some s) ∧
    (∀ p ∈ T.leavesOf 0, T.polAt p = some true) ∧
    (∀ p ∈ T.leavesOf 1, T.polAt p = some true) := by
  have hmin : T.size = formulaSize q4 := by rw [q4_formula_size, hsz]
  have hge2 : 2 ≤ T.size := by omega
  have hc0_ge2 : 2 ≤ T.varCount 0 := by
    have hpos := varCount_pos_of_dependsOn (i := 0) ⟨fin4Env false true false false, by decide⟩ T hT
    by_cases h1 : T.varCount 0 = 1
    · have := q4_single_a_lower T hT h1; omega
    · omega
  have hc1_ge2 : 2 ≤ T.varCount 1 := by
    have hpos := varCount_pos_of_dependsOn (i := 1) ⟨fin4Env true false false false, by decide⟩ T hT
    by_cases h1 : T.varCount 1 = 1
    · have := q4_single_b_lower T hT h1; omega
    · omega
  have ⟨_, _, hc2_ge2⟩ := both_polarities_of_nonmono (2 : Fin 4) T hT
    ⟨fin4Env false true false false, by decide, by decide⟩
    ⟨fin4Env false true false true, by decide, by decide⟩
  have ⟨_, _, hc3_ge2⟩ := both_polarities_of_nonmono (3 : Fin 4) T hT
    ⟨fin4Env false true false false, by decide, by decide⟩
    ⟨fin4Env false true true false, by decide, by decide⟩
  have hsum := varCountSum_finRange T
  simp [varCountSum, List.finRange] at hsum
  have hc0 : T.varCount 0 = 2 := by omega
  have hc1 : T.varCount 1 = 2 := by omega
  have hc2 : T.varCount 2 = 2 := by omega
  have hc3 : T.varCount 3 = 2 := by omega

  have hres0 : ∀ ε : Bool, ∃ T', T.restrict (singleAssign 0 ε) = .inr T' ∧
      1 ≤ T'.varCount 1 ∧ 2 ≤ T'.varCount 2 ∧ 2 ≤ T'.varCount 3 ∧ 5 ≤ T'.size := by
    intro ε
    have hnc : ¬ IsConstant (fnRestrict (singleAssign 0 ε) q4) := by
      rintro ⟨b, hb⟩
      have ha := hb (fin4Env false false false false)
      have hb' := hb (fin4Env false true true false)
      cases ε <;> simp [fnRestrict, applyAssign, singleAssign, q4, maj3Val, fin4Env] at ha hb' <;> simp_all
    obtain ⟨T', hres, hT'⟩ := restrict_eq_inr_of_not_const (singleAssign 0 ε) T hT hnc
    have h1 : 1 ≤ T'.varCount 1 := by
      cases ε
      · exact varCount_pos_of_dependsOn (i := 1) ⟨fin4Env false false true false, by decide⟩ T' hT'
      · exact varCount_pos_of_dependsOn (i := 1) ⟨fin4Env false false false false, by decide⟩ T' hT'
    have h2 : 2 ≤ T'.varCount 2 := by
      cases ε
      · exact (both_polarities_of_nonmono (2 : Fin 4) T' hT'
          ⟨fin4Env false true false false, by decide, by decide⟩
          ⟨fin4Env false true false true, by decide, by decide⟩).2.2
      · exact (both_polarities_of_nonmono (2 : Fin 4) T' hT'
          ⟨fin4Env false false false false, by decide, by decide⟩
          ⟨fin4Env false false false true, by decide, by decide⟩).2.2
    have h3 : 2 ≤ T'.varCount 3 := by
      cases ε
      · exact (both_polarities_of_nonmono (3 : Fin 4) T' hT'
          ⟨fin4Env false true false false, by decide, by decide⟩
          ⟨fin4Env false true true false, by decide, by decide⟩).2.2
      · exact (both_polarities_of_nonmono (3 : Fin 4) T' hT'
          ⟨fin4Env false false false false, by decide, by decide⟩
          ⟨fin4Env false false true false, by decide, by decide⟩).2.2
    have hs := varCountSum_finRange T'; simp [varCountSum, List.finRange] at hs
    exact ⟨T', hres, h1, h2, h3, by omega⟩
  obtain ⟨T0', hres0f, h0c1, h0c2, h0c3, h0sz⟩ := hres0 false
  obtain ⟨T1', hres0t, h1c1, h1c2, h1c3, h1sz⟩ := hres0 true
  have hpart0 := absorbVal_partition_length hge2 (0 : Fin 4)
  have hle1 : ∀ ε : Bool, ((T.leavesOf 0).filter (fun p => T.absorbVal p == some ε)).length ≤ 1 := by
    intro ε; cases ε
    · have hb := lemma1_restrict_size_le_of_val q4_not_const hT hmin hge2 0 false hres0f
      have hs := sibSum_ge_len hge2 ((T.leavesOf 0).filter (fun p => T.absorbVal p == some false))
        (fun p hp => (List.mem_filter.mp (List.mem_filter.mp hp).1).1)
      have := Nat.le_trans (Nat.add_le_add_left hs (T0'.size + T.varCount 0)) hb; omega
    · have hb := lemma1_restrict_size_le_of_val q4_not_const hT hmin hge2 0 true hres0t
      have hs := sibSum_ge_len hge2 ((T.leavesOf 0).filter (fun p => T.absorbVal p == some true))
        (fun p hp => (List.mem_filter.mp (List.mem_filter.mp hp).1).1)
      have := Nat.le_trans (Nat.add_le_add_left hs (T1'.size + T.varCount 0)) hb; omega
  have hlen0 : ((T.leavesOf 0).filter (fun p => T.absorbVal p == some false)).length = 1 := by
    have := hle1 false; have := hle1 true; omega
  have hlen1 : ((T.leavesOf 0).filter (fun p => T.absorbVal p == some true)).length = 1 := by
    have := hle1 false; have := hle1 true; omega

  have h0sz_eq : T0'.size = 5 := by
    have hb := lemma1_restrict_size_le_of_val q4_not_const hT hmin hge2 0 false hres0f
    have hs := sibSum_ge_len hge2 ((T.leavesOf 0).filter (fun p => T.absorbVal p == some false))
      (fun p hp => (List.mem_filter.mp (List.mem_filter.mp hp).1).1)
    have := Nat.le_trans (Nat.add_le_add_left hs (T0'.size + T.varCount 0)) hb; omega
  have h1sz_eq : T1'.size = 5 := by
    have hb := lemma1_restrict_size_le_of_val q4_not_const hT hmin hge2 0 true hres0t
    have hs := sibSum_ge_len hge2 ((T.leavesOf 0).filter (fun p => T.absorbVal p == some true))
      (fun p hp => (List.mem_filter.mp (List.mem_filter.mp hp).1).1)
    have := Nat.le_trans (Nat.add_le_add_left hs (T1'.size + T.varCount 0)) hb; omega
  have ht0 := tight_single_restrict_spec q4_not_const hT hmin hge2 0 false hres0f (by omega)
  have ht1 := tight_single_restrict_spec q4_not_const hT hmin hge2 0 true hres0t (by omega)

  have hex_sib : ∀ (ε : Bool) (T' : Formula (Fin 4)) (hres : T.restrict (singleAssign 0 ε) = .inr T')
      (ht : T'.size + T.varCount 0 + ((T.leavesOf 0).filter (fun p => T.absorbVal p == some ε)).length = T.size),
      2 ≤ T'.varCount 2 → 2 ≤ T'.varCount 3 →
      ((T.leavesOf 0).filter (fun p => T.absorbVal p == some ε)).length = 1 →
      ∃ p s, p ∈ T.leavesOf 0 ∧ T.absorbVal p = some ε ∧ sibPos p = some s ∧
        s ∈ T.leavesOf 1 ∧ s ∉ survivingLeaves (singleAssign 0 ε) T T' ∧
        (∀ r ∈ T.leafPos, r ∉ T.leavesOf 0 → r ≠ s → r ∈ survivingLeaves (singleAssign 0 ε) T T') := by
    intro ε T' hres htight hc2' hc3' hlen
    have hsp := tight_single_restrict_spec q4_not_const hT hmin hge2 0 ε hres htight
    cases hfl : (T.leavesOf 0).filter (fun p => T.absorbVal p == some ε) with
    | nil => simp [hfl] at hlen
    | cons p rest =>
      cases rest with
      | cons _ _ => simp [hfl] at hlen
      | nil =>
        have hpm : p ∈ (T.leavesOf 0).filter (fun p => T.absorbVal p == some ε) := by simp [hfl]
        obtain ⟨pa, d, w, polw, hpd, hsib, hw0⟩ := hsp.1 p hpm
        let s := pa ++ [!d]
        have hs_eq : sibPos p = some s := by rw [hpd, sibPos_append]
        have hs_del : s ∉ survivingLeaves (singleAssign 0 ε) T T' := by
          refine hsp.2.2.2.1 s (List.mem_append_right _ ?_)
          rw [hfl]; simp [hs_eq]
        have hw1 : w = 1 := by
          fin_cases w
          · exact absurd rfl hw0
          · rfl
          · exfalso; have := varCount_drop_one_of_deleted hres ((mem_leavesOf_iff 2 T s).mpr ⟨polw, hsib⟩) hs_del; omega
          · exfalso; have := varCount_drop_one_of_deleted hres ((mem_leavesOf_iff 3 T s).mpr ⟨polw, hsib⟩) hs_del; omega
        subst hw1
        exact ⟨p, s, (List.mem_filter.mp hpm).1, by simpa using (List.mem_filter.mp hpm).2, hs_eq,
          (mem_leavesOf_iff 1 T s).mpr ⟨polw, hsib⟩, hs_del, fun r hrl hr0 hrs => hsp.2.2.2.2 r hrl (by
            intro hm; rcases List.mem_append.mp hm with h1 | h2
            · exact hr0 h1
            · rw [hfl] at h2; simp [hs_eq] at h2; exact hrs h2)⟩
  obtain ⟨p0, s0, hp0, ha0, hs0, hs0_1, hs0_del, hsurv0⟩ := hex_sib false T0' hres0f (by omega) h0c2 h0c3 hlen0
  obtain ⟨p1, s1, hp1, ha1, hs1, hs1_1, hs1_del, hsurv1⟩ := hex_sib true T1' hres0t (by omega) h1c2 h1c3 hlen1
  have hp0_ne_p1 : p0 ≠ p1 := fun h => by rw [h, ha1] at ha0; cases ha0
  have hs0_ne_s1 : s0 ≠ s1 := fun h => by
    have h1 := sibPos_sym hs0; have h2 := sibPos_sym hs1
    rw [h, h2] at h1; cases h1; exact hp0_ne_p1 rfl
  have h0_all : ∀ p ∈ T.leavesOf 0, p = p0 ∨ p = p1 := by
    intro p hp
    have hlen : (T.leavesOf 0).length = 2 := by rw [leavesOf_length, hc0]
    have hnd2 : [p0, p1].Nodup := by simp [hp0_ne_p1]
    have hsub := list_eq_of_subset_nodup_length hnd2 (T.leavesOf_nodup 0)
      (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> assumption) (by simp [hlen]) p hp
    simp at hsub; exact hsub
  have h1_all : ∀ s ∈ T.leavesOf 1, s = s0 ∨ s = s1 := by
    intro s hs
    have hlen : (T.leavesOf 1).length = 2 := by rw [leavesOf_length, hc1]
    have hnd2 : [s0, s1].Nodup := by simp [hs0_ne_s1]
    have hsub := list_eq_of_subset_nodup_length hnd2 (T.leavesOf_nodup 1)
      (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> assumption) (by simp [hlen]) s hs
    simp at hsub; exact hsub

  have hs1_pol : T.polAt s1 = some true := by
    have hT0'c1 : T0'.varCount 1 = 1 := by
      have h0v0 := varCount_restrict_eq_zero_of_some (singleAssign 0 false) 0 false (by simp [singleAssign]) T T0' hres0f
      have hs := varCountSum_finRange T0'; simp [varCountSum, List.finRange] at hs; omega
    have hs1_n0 : s1 ∉ T.leavesOf 0 := fun h => leavesOf_disj (by decide) hs1_1 h
    have hs1_surv := hsurv0 s1 (List.mem_filter.mp hs1_1).1 hs1_n0 hs0_ne_s1.symm
    rcases (survivingLeaves_mem_iff (singleAssign 0 false) hres0f s1).mp hs1_surv with ⟨q1, hq1, hor1⟩
    rcases origPos_leaf (singleAssign 0 false) hres0f hq1 with ⟨p', v', pol', hor', _, hsubq', hsubp', _⟩
    rw [hor1] at hor'; cases hor'
    rcases (mem_leavesOf_iff 1 T s1).mp hs1_1 with ⟨pol1, hss1⟩
    rw [hss1] at hsubp'; cases hsubp'
    have hT0'eval : T0'.eval = fnRestrict (singleAssign 0 false) q4 := by
      funext env; have h := eval_restrict (singleAssign 0 false) T env; rw [hres0f, hT] at h; exact h
    have hpol := single_leaf_pol_true_of_rising hT0'c1 (fin4Env false false true false)
      (by rw [hT0'eval]; decide) (by rw [hT0'eval]; decide) q1 ((mem_leavesOf_iff 1 T0' q1).mpr ⟨pol', hsubq'⟩)
    simp [polAt, hsubq'] at hpol; subst hpol; simp [polAt, hss1]
  have hs0_pol : T.polAt s0 = some true := by
    have hT1'c1 : T1'.varCount 1 = 1 := by
      have h1v0 := varCount_restrict_eq_zero_of_some (singleAssign 0 true) 0 true (by simp [singleAssign]) T T1' hres0t
      have hs := varCountSum_finRange T1'; simp [varCountSum, List.finRange] at hs; omega
    have hs0_n0 : s0 ∉ T.leavesOf 0 := fun h => leavesOf_disj (by decide) hs0_1 h
    have hs0_surv := hsurv1 s0 (List.mem_filter.mp hs0_1).1 hs0_n0 hs0_ne_s1
    rcases (survivingLeaves_mem_iff (singleAssign 0 true) hres0t s0).mp hs0_surv with ⟨q0, hq0, hor0⟩
    rcases origPos_leaf (singleAssign 0 true) hres0t hq0 with ⟨p', v', pol', hor', _, hsubq', hsubp', _⟩
    rw [hor0] at hor'; cases hor'
    rcases (mem_leavesOf_iff 1 T s0).mp hs0_1 with ⟨pol0, hss0⟩
    rw [hss0] at hsubp'; cases hsubp'
    have hT1'eval : T1'.eval = fnRestrict (singleAssign 0 true) q4 := by
      funext env; have h := eval_restrict (singleAssign 0 true) T env; rw [hres0t, hT] at h; exact h
    have hpol := single_leaf_pol_true_of_rising hT1'c1 (fin4Env false false false false)
      (by rw [hT1'eval]; decide) (by rw [hT1'eval]; decide) q0 ((mem_leavesOf_iff 1 T1' q0).mpr ⟨pol', hsubq'⟩)
    simp [polAt, hsubq'] at hpol; subst hpol; simp [polAt, hss0]

  have hpol0 : ∀ p ∈ T.leavesOf 0, T.polAt p = some true := by



    intro p hp




    exact Classical.byContradiction fun hnot => by





      have hex_sib1 : ∃ s ∈ T.leavesOf 1, sibPos p = some s := by
        rcases h0_all p hp with rfl | rfl
        · exact ⟨s0, hs0_1, hs0⟩
        · exact ⟨s1, hs1_1, hs1⟩
      rcases hex_sib1 with ⟨s, hs1m, hsps⟩
      obtain ⟨pas, ds, _, _, εs, hspd, _, _, habss⟩ := absorbVal_isSome_of_size_ge_two hge2 (List.mem_filter.mp hs1m).1

      have hnc1 : ¬ IsConstant (fnRestrict (singleAssign 1 (!εs)) q4) := by
        rintro ⟨b, hb⟩
        have ha := hb (fin4Env false false false false)
        have hb' := hb (fin4Env true false true false)
        cases εs <;> simp [fnRestrict, applyAssign, singleAssign, q4, maj3Val, fin4Env] at ha hb' <;> simp_all
      obtain ⟨T', hres', hT'⟩ := restrict_eq_inr_of_not_const (singleAssign 1 (!εs)) T hT hnc1
      have hT'c0 : 1 ≤ T'.varCount 0 := by
        cases εs
        · exact varCount_pos_of_dependsOn (i := 0) ⟨fin4Env false false false false, by decide⟩ T' hT'
        · exact varCount_pos_of_dependsOn (i := 0) ⟨fin4Env false false true false, by decide⟩ T' hT'
      have hT'c2 : 2 ≤ T'.varCount 2 := by
        cases εs
        · exact (both_polarities_of_nonmono (2 : Fin 4) T' hT'
            ⟨fin4Env false false false false, by decide, by decide⟩
            ⟨fin4Env false false false true, by decide, by decide⟩).2.2
        · exact (both_polarities_of_nonmono (2 : Fin 4) T' hT'
            ⟨fin4Env true false false false, by decide, by decide⟩
            ⟨fin4Env true false false true, by decide, by decide⟩).2.2
      have hT'c3 : 2 ≤ T'.varCount 3 := by
        cases εs
        · exact (both_polarities_of_nonmono (3 : Fin 4) T' hT'
            ⟨fin4Env false false false false, by decide, by decide⟩
            ⟨fin4Env false false true false, by decide, by decide⟩).2.2
        · exact (both_polarities_of_nonmono (3 : Fin 4) T' hT'
            ⟨fin4Env true false false false, by decide, by decide⟩
            ⟨fin4Env true false true false, by decide, by decide⟩).2.2
      have hT'v1 : T'.varCount 1 = 0 := varCount_restrict_eq_zero_of_some (singleAssign 1 (!εs)) 1 (!εs) (by simp [singleAssign]) T T' hres'
      have hs' := varCountSum_finRange T'; simp [varCountSum, List.finRange] at hs'
      have hT'ge5 : 5 ≤ T'.size := by omega

      have hpart1 := absorbVal_partition_length hge2 (1 : Fin 4)
      have hle1_f : ((T.leavesOf 1).filter (fun q => T.absorbVal q == some (!εs))).length ≤ 1 := by
        have hb := lemma1_restrict_size_le_of_val q4_not_const hT hmin hge2 1 (!εs) hres'
        have hss := sibSum_ge_len hge2 ((T.leavesOf 1).filter (fun q => T.absorbVal q == some (!εs)))
          (fun q hq => (List.mem_filter.mp (List.mem_filter.mp hq).1).1)
        have := Nat.le_trans (Nat.add_le_add_left hss (T'.size + T.varCount 1)) hb; omega
      have hnc1' : ¬ IsConstant (fnRestrict (singleAssign 1 εs) q4) := by
        rintro ⟨b, hb⟩
        have ha := hb (fin4Env false false false false)
        have hb' := hb (fin4Env true false true false)
        cases εs <;> simp [fnRestrict, applyAssign, singleAssign, q4, maj3Val, fin4Env] at ha hb' <;> simp_all
      obtain ⟨T'', hres'', hT''⟩ := restrict_eq_inr_of_not_const (singleAssign 1 εs) T hT hnc1'
      have hT''ge5 : 5 ≤ T''.size := by
        have h1 : 1 ≤ T''.varCount 0 := by
          cases εs
          · exact varCount_pos_of_dependsOn (i := 0) ⟨fin4Env false false true false, by decide⟩ T'' hT''
          · exact varCount_pos_of_dependsOn (i := 0) ⟨fin4Env false false false false, by decide⟩ T'' hT''
        have h2 : 2 ≤ T''.varCount 2 := by
          cases εs
          · exact (both_polarities_of_nonmono (2 : Fin 4) T'' hT''
              ⟨fin4Env true false false false, by decide, by decide⟩
              ⟨fin4Env true false false true, by decide, by decide⟩).2.2
          · exact (both_polarities_of_nonmono (2 : Fin 4) T'' hT''
              ⟨fin4Env false false false false, by decide, by decide⟩
              ⟨fin4Env false false false true, by decide, by decide⟩).2.2
        have h3 : 2 ≤ T''.varCount 3 := by
          cases εs
          · exact (both_polarities_of_nonmono (3 : Fin 4) T'' hT''
              ⟨fin4Env true false false false, by decide, by decide⟩
              ⟨fin4Env true false true false, by decide, by decide⟩).2.2
          · exact (both_polarities_of_nonmono (3 : Fin 4) T'' hT''
              ⟨fin4Env false false false false, by decide, by decide⟩
              ⟨fin4Env false false true false, by decide, by decide⟩).2.2
        have hs'' := varCountSum_finRange T''; simp [varCountSum, List.finRange] at hs''; omega
      have hle1_t : ((T.leavesOf 1).filter (fun q => T.absorbVal q == some εs)).length ≤ 1 := by
        have hb := lemma1_restrict_size_le_of_val q4_not_const hT hmin hge2 1 εs hres''
        have hss := sibSum_ge_len hge2 ((T.leavesOf 1).filter (fun q => T.absorbVal q == some εs))
          (fun q hq => (List.mem_filter.mp (List.mem_filter.mp hq).1).1)
        have := Nat.le_trans (Nat.add_le_add_left hss (T''.size + T.varCount 1)) hb; omega
      have hlen_not : ((T.leavesOf 1).filter (fun q => T.absorbVal q == some (!εs))).length = 1 := by
        cases εs <;> simp at hpart1 hle1_f hle1_t ⊢ <;> omega
      have hT'5 : T'.size = 5 := by
        have hb := lemma1_restrict_size_le_of_val q4_not_const hT hmin hge2 1 (!εs) hres'
        have hss := sibSum_ge_len hge2 ((T.leavesOf 1).filter (fun q => T.absorbVal q == some (!εs)))
          (fun q hq => (List.mem_filter.mp (List.mem_filter.mp hq).1).1)
        have := Nat.le_trans (Nat.add_le_add_left hss (T'.size + T.varCount 1)) hb; omega
      have hT'c0_eq1 : T'.varCount 0 = 1 := by omega
      have hsp' := tight_single_restrict_spec q4_not_const hT hmin hge2 1 (!εs) hres' (by omega)

      have hp_surv : p ∈ survivingLeaves (singleAssign 1 (!εs)) T T' := by
        refine hsp'.2.2.2.2 p (List.mem_filter.mp hp).1 ?_
        intro hm; rcases List.mem_append.mp hm with h1 | h2
        · exact leavesOf_disj (by decide) hp h1
        · rcases List.mem_filterMap.mp h2 with ⟨s', hs', hss'⟩
          have hs'abs : T.absorbVal s' = some (!εs) := by simpa using (List.mem_filter.mp hs').2
          have h1 := sibPos_sym hss'; rw [hsps] at h1; cases h1
          rw [habss] at hs'abs; cases εs <;> cases hs'abs
      rcases (survivingLeaves_mem_iff (singleAssign 1 (!εs)) hres' p).mp hp_surv with ⟨qp, hqp, horp⟩
      rcases origPos_leaf (singleAssign 1 (!εs)) hres' hqp with ⟨p', v', pol', hor', _, hsubq', hsubp', _⟩
      rw [horp] at hor'; cases hor'
      rcases (mem_leavesOf_iff 0 T p).mp hp with ⟨polp, hsp0⟩
      rw [hsp0] at hsubp'; cases hsubp'
      have hpol_qp : T'.polAt qp = some true := by
        cases εs
        · exact single_leaf_pol_true_of_rising hT'c0_eq1 (fin4Env false false false false)
            (by rw [hT']; decide) (by rw [hT']; decide) qp ((mem_leavesOf_iff 0 T' qp).mpr ⟨pol', hsubq'⟩)
        · exact single_leaf_pol_true_of_rising hT'c0_eq1 (fin4Env false false true false)
            (by rw [hT']; decide) (by rw [hT']; decide) qp ((mem_leavesOf_iff 0 T' qp).mpr ⟨pol', hsubq'⟩)
      simp [polAt, hsubq'] at hpol_qp; subst hpol_qp
      exact hnot (by simp [polAt, hsp0])
  refine ⟨hc0, hc1, hc2, hc3, ?_, ?_, hpol0, ?_⟩
  · intro p hp; rcases h0_all p hp with rfl | rfl
    · exact ⟨s0, hs0_1, hs0⟩
    · exact ⟨s1, hs1_1, hs1⟩
  · intro s hs; rcases h1_all s hs with rfl | rfl
    · exact ⟨p0, hp0, sibPos_sym hs0⟩
    · exact ⟨p1, hp1, sibPos_sym hs1⟩
  · intro s hs; rcases h1_all s hs with rfl | rfl
    · exact hs0_pol
    · exact hs1_pol


theorem q4Pol_min_rigidity (flipB : Bool) (T : Formula (Fin 4)) (hT : T.eval = q4Pol flipB) (hsz : T.size = 8) :
    T.varCount 0 = 2 ∧ T.varCount 1 = 2 ∧ T.varCount 2 = 2 ∧ T.varCount 3 = 2 ∧
    (∀ p ∈ T.leavesOf 0, ∃ s ∈ T.leavesOf 1, sibPos p = some s) ∧
    (∀ p ∈ T.leavesOf 1, ∃ s ∈ T.leavesOf 0, sibPos p = some s) ∧
    (∀ p ∈ T.leavesOf 1, T.polAt p = some flipB) := by
  cases flipB
  · let T' := T.mapVars id (fun i => i == 1)
    have hT' : T'.eval = q4 := by
      funext env; simp only [T', eval_mapVars, hT, q4Pol, q4, evalLit, id,
        show ((0 : Fin 4) == 1) = false by decide, show ((1 : Fin 4) == 1) = true by decide,
        show ((2 : Fin 4) == 1) = false by decide, show ((3 : Fin 4) == 1) = false by decide,
        Bool.false_eq_true, ↓reduceIte]
      cases env 0 <;> cases env 1 <;> cases (env 2 != env 3) <;> rfl
    have hsub' : ∀ (S : Formula (Fin 4)) (p : Pos),
        (S.mapVars id (fun i => i == 1)).subAt p = (S.subAt p).map (Formula.mapVars id (fun i => i == 1)) := by
      intro S; induction S with
      | lit v pol => intro p; cases p <;> simp [mapVars, subAt]
      | node op l r ihl ihr => intro p; cases p with | nil => simp [mapVars, subAt] | cons b bs => cases b <;> simp [mapVars, subAt, ihl, ihr]
    have hvc' : ∀ v, T'.varCount v = T.varCount v := by
      intro v; have aux : ∀ S : Formula (Fin 4), (S.mapVars id (fun i => i == 1)).varCount v = S.varCount v := by
        intro S; induction S with
        | lit u pol => simp [mapVars, varCount]
        | node _ l r ihl ihr => simp [mapVars, varCount, ihl, ihr]
      exact aux T
    have hlv' : ∀ v p, p ∈ T'.leavesOf v ↔ p ∈ T.leavesOf v := by
      intro v p; rw [mem_leavesOf_iff, mem_leavesOf_iff]
      constructor
      · rintro ⟨pol, hs⟩; rw [hsub' T p] at hs
        cases hst : T.subAt p with
        | none => simp [hst] at hs
        | some S =>
          rw [hst] at hs; simp only [Option.map_some, Option.some.injEq] at hs
          cases S with
          | node _ _ _ => simp [mapVars] at hs
          | lit u polu => simp only [mapVars, id, Formula.lit.injEq] at hs; rw [← hs.1]; exact ⟨polu, rfl⟩
      · rintro ⟨pol, hs⟩; exact ⟨if (v == 1) then !pol else pol, by rw [hsub' T p, hs]; rfl⟩
    obtain ⟨hc0, hc1, hc2, hc3, h01, h10, _, hp1⟩ := q4_min_rigidity T' hT' (by simpa [T'] using hsz)
    rw [hvc'] at hc0 hc1 hc2 hc3
    refine ⟨hc0, hc1, hc2, hc3,
      fun p hp => by obtain ⟨s, hs, hsp⟩ := h01 p ((hlv' 0 p).mpr hp); exact ⟨s, (hlv' 1 s).mp hs, hsp⟩,
      fun p hp => by obtain ⟨s, hs, hsp⟩ := h10 p ((hlv' 1 p).mpr hp); exact ⟨s, (hlv' 0 s).mp hs, hsp⟩,
      fun p hp => by
        have hp' := hp1 p ((hlv' 1 p).mpr hp)
        rcases (mem_leavesOf_iff 1 T p).mp hp with ⟨pol, hsp⟩
        have hsp' : T'.subAt p = some (.lit 1 (!pol)) := by rw [hsub' T p, hsp]; rfl
        simp [polAt, hsp'] at hp'
        cases pol <;> simp [polAt, hsp] at hp' ⊢⟩
  · obtain ⟨hc0, hc1, hc2, hc3, h01, h10, _, hp1⟩ := q4_min_rigidity T (q4Pol_true_eq ▸ hT) hsz
    exact ⟨hc0, hc1, hc2, hc3, h01, h10, hp1⟩



theorem m5_not_const : ¬ IsConstant m5 := by
  rintro ⟨b, hb⟩
  have h0 := hb (fin5Env false false false false false)
  have h1 := hb (fin5Env true true false false false)
  simp [m5, maj3Val, fin5Env] at h0 h1; simp_all

def m5SwapBlocks (i : Fin 5) : Fin 5 :=
  match i.val with | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 1 | _ => 2

theorem m5SwapBlocks_invol (i : Fin 5) : m5SwapBlocks (m5SwapBlocks i) = i := by fin_cases i <;> rfl

theorem m5_mapVars_swapBlocks {T : Formula (Fin 5)} (hT : T.eval = m5) :
    (T.mapVars m5SwapBlocks (fun _ => false)).eval = m5 := by
  funext env
  simp only [eval_mapVars, hT, Bool.false_eq_true, ↓reduceIte, m5, m5SwapBlocks,
    fin_val_0, fin_val_1, fin_val_2, fin_val_3, fin_val_4]
  exact maj3Val_sym23 _ _ _


def m5RestrictProj (v : Fin 5) : Fin 5 → Fin 4 :=
  match v.val with
  | 1 => fun i => match i.val with | 0 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | _ => 0
  | 2 => fun i => match i.val with | 0 => 0 | 1 => 1 | 3 => 2 | 4 => 3 | _ => 0
  | 3 => fun i => match i.val with | 0 => 0 | 4 => 1 | 1 => 2 | 2 => 3 | _ => 0
  | _ => fun i => match i.val with | 0 => 0 | 3 => 1 | 1 => 2 | 2 => 3 | _ => 0

theorem m5RestrictProj_inj (v w₁ w₂ : Fin 5) (hv : v ≠ 0) (h₁ : w₁ ≠ v) (h₂ : w₂ ≠ v)
    (heq : m5RestrictProj v w₁ = m5RestrictProj v w₂) : w₁ = w₂ := by
  fin_cases v <;> (try exact absurd rfl hv) <;> fin_cases w₁ <;> fin_cases w₂ <;> simp_all [m5RestrictProj]

theorem m5_restrict_xor_to_q4 (T : Formula (Fin 5)) (hT : T.eval = m5)
    (v : Fin 5) (hv : v ≠ 0) (ε : Bool) :
    ∃ (T' : Formula (Fin 5)) (T4 : Formula (Fin 4)),
      T.restrict (singleAssign v ε) = .inr T' ∧
      T4 = T'.mapVars (m5RestrictProj v) (fun _ => false) ∧
      T4.eval = q4Pol (!ε) ∧
      T4.size = T'.size ∧
      (∀ w, w ≠ v → T4.varCount (m5RestrictProj v w) = T'.varCount w) ∧
      (∀ w p, w ≠ v → (p ∈ T4.leavesOf (m5RestrictProj v w) ↔ p ∈ T'.leavesOf w)) ∧
      (∀ p, T4.polAt p = T'.polAt p) := by
  have hnc : ¬ IsConstant (fnRestrict (singleAssign v ε) m5) := by
    rintro ⟨b, hb⟩
    have h0 := hb (fin5Env false false false false false)
    have h1 := hb (fin5Env true true false true false)
    have h2 := hb (fin5Env true false true false true)
    fin_cases v <;> (try exact absurd rfl hv) <;> cases ε <;>
      simp only [fnRestrict, applyAssign, singleAssign, m5, maj3Val, fin5Env, Fin.reduceEq, ↓reduceIte,
        Option.getD_some, Option.getD_none, Bool.bne_false, Bool.bne_true, Bool.false_bne, Bool.true_bne,
        Bool.or_false, Bool.false_and, Bool.true_and] at h0 h1 h2 <;>
      simp_all
  obtain ⟨T', hres, hT'⟩ := restrict_eq_inr_of_not_const (singleAssign v ε) T hT hnc
  have hv0 : T'.varCount v = 0 :=
    varCount_restrict_eq_zero_of_some (singleAssign v ε) v ε (by simp [singleAssign]) T T' hres
  refine ⟨T', T'.mapVars (m5RestrictProj v) (fun _ => false), hres, rfl, ?_, size_mapVars _ _ _, ?_, ?_, ?_⟩
  · funext env
    simp only [eval_mapVars, hT', fnRestrict, Bool.false_eq_true, ↓reduceIte, m5]
    fin_cases v <;> (try exact absurd rfl hv) <;> cases ε <;>
      simp only [applyAssign, singleAssign, m5RestrictProj, q4Pol, evalLit,
        Fin.reduceEq, ↓reduceIte, Option.getD_some, Option.getD_none,
        fin_val_0, fin_val_1, fin_val_2, fin_val_3, fin_val_4]
    all_goals
      cases env 0 <;> cases env 1 <;> cases (env 2 != env 3) <;> rfl
  · intro w hw
    have aux : ∀ S : Formula (Fin 5), S.varCount v = 0 →
        (S.mapVars (m5RestrictProj v) (fun _ => false)).varCount (m5RestrictProj v w) = S.varCount w := by
      intro S; induction S with
      | lit u pol =>
        intro h0; simp only [mapVars, varCount] at h0 ⊢
        have huv : u ≠ v := by intro heq; subst heq; simp at h0
        by_cases huw : u = w
        · subst huw; simp
        · have hne : m5RestrictProj v u ≠ m5RestrictProj v w := fun h => huw (m5RestrictProj_inj v u w hv huv hw h)
          simp [huw, hne]
      | node _ l r ihl ihr => intro h0; simp only [varCount] at h0; simp [mapVars, varCount, ihl (by omega), ihr (by omega)]
    exact aux T' hv0
  · intro w p hw
    rw [mem_leavesOf_iff, mem_leavesOf_iff]
    constructor
    · rintro ⟨pol, hs⟩; rw [subAt_mapVars_noflip] at hs
      cases hst : T'.subAt p with
      | none => simp [hst] at hs
      | some S =>
        rw [hst] at hs; simp only [Option.map_some, Option.some.injEq] at hs
        cases S with
        | node _ _ _ => simp [mapVars] at hs
        | lit u polu =>
          simp only [mapVars, Formula.lit.injEq] at hs
          have huv : u ≠ v := by
            intro heq; rw [heq] at hst
            have := List.length_pos_of_mem ((mem_leavesOf_iff v T' p).mpr ⟨polu, hst⟩)
            rw [leavesOf_length, hv0] at this; omega
          have huw : u = w := m5RestrictProj_inj v u w hv huv hw hs.1
          rw [← huw]; exact ⟨polu, rfl⟩
    · rintro ⟨pol, hs⟩; exact ⟨pol, by rw [subAt_mapVars_noflip, hs]; rfl⟩
  · intro p; exact polAt_mapVars_noflip _ _ _

theorem m5_single_a_lower (T : Formula (Fin 5)) (hT : T.eval = m5)
    (hc0 : T.varCount 0 = 1) : 17 ≤ T.size := by
  have h17 := corollary3_1_single_slot (0 : Fin 5) T hT hc0
    [1, 2] [3, 4] (by decide) (by decide) (by decide) (by decide)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> decide)
    4 4
    ⟨fin5Env false true false false false, by decide, by decide⟩
    (fun Tα hD hZ1 => by
      have h1 := (both_polarities_of_nonmono (1 : Fin 5) Tα rfl
        ⟨fin5Env false false false false false, hZ1 _ (by decide), hD _ (by decide) (by decide)⟩
        ⟨fin5Env false false true false false, hD _ (by decide) (by decide), hZ1 _ (by decide)⟩).2.2
      have h2 := (both_polarities_of_nonmono (2 : Fin 5) Tα rfl
        ⟨fin5Env false false false false false, hZ1 _ (by decide), hD _ (by decide) (by decide)⟩
        ⟨fin5Env false true false false false, hD _ (by decide) (by decide), hZ1 _ (by decide)⟩).2.2
      simp [varCountSum]; omega)
    (fun Tα hD hZ1 => by
      have h3 := (both_polarities_of_nonmono (3 : Fin 5) Tα rfl
        ⟨fin5Env false false false false false, hZ1 _ (by decide), hD _ (by decide) (by decide)⟩
        ⟨fin5Env false false false false true, hD _ (by decide) (by decide), hZ1 _ (by decide)⟩).2.2
      have h4 := (both_polarities_of_nonmono (4 : Fin 5) Tα rfl
        ⟨fin5Env false false false false false, hZ1 _ (by decide), hD _ (by decide) (by decide)⟩
        ⟨fin5Env false false false true false, hD _ (by decide) (by decide), hZ1 _ (by decide)⟩).2.2
      simp [varCountSum]; omega)
    (fun Tβ hD hO0 => by
      have h1 := (both_polarities_of_nonmono (1 : Fin 5) Tβ rfl
        ⟨fin5Env false false false true false, hD _ (by decide) (by decide), hO0 _ (by decide)⟩
        ⟨fin5Env false false true true false, hO0 _ (by decide), hD _ (by decide) (by decide)⟩).2.2
      have h2 := (both_polarities_of_nonmono (2 : Fin 5) Tβ rfl
        ⟨fin5Env false false false true false, hD _ (by decide) (by decide), hO0 _ (by decide)⟩
        ⟨fin5Env false true false true false, hO0 _ (by decide), hD _ (by decide) (by decide)⟩).2.2
      simp [varCountSum]; omega)
    (fun Tβ hD hO0 => by
      have h3 := (both_polarities_of_nonmono (3 : Fin 5) Tβ rfl
        ⟨fin5Env false true false false false, hD _ (by decide) (by decide), hO0 _ (by decide)⟩
        ⟨fin5Env false true false false true, hO0 _ (by decide), hD _ (by decide) (by decide)⟩).2.2
      have h4 := (both_polarities_of_nonmono (4 : Fin 5) Tβ rfl
        ⟨fin5Env false true false false false, hD _ (by decide) (by decide), hO0 _ (by decide)⟩
        ⟨fin5Env false true false true false, hO0 _ (by decide), hD _ (by decide) (by decide)⟩).2.2
      simp [varCountSum]; omega)
    ⟨fin5Env false true false false false, fin5Env false false false false false, ⟨by decide, by decide⟩, by decide⟩
    ⟨fin5Env false true false false false, fin5Env false true false true false, ⟨by decide, by decide⟩, by decide⟩
  omega



theorem m5_xor_both_pol (T : Formula (Fin 5)) (hT : T.eval = m5) (v : Fin 5) (hv : v ≠ 0) :
    (∃ p ∈ T.leavesOf v, T.polAt p = some true) ∧
    (∃ p ∈ T.leavesOf v, T.polAt p = some false) ∧
    2 ≤ T.varCount v := by
  fin_cases v
  · exact absurd rfl hv
  · exact both_polarities_of_nonmono (1 : Fin 5) T hT
      ⟨fin5Env false false false true false, by decide, by decide⟩
      ⟨fin5Env false false true true false, by decide, by decide⟩
  · exact both_polarities_of_nonmono (2 : Fin 5) T hT
      ⟨fin5Env false false false true false, by decide, by decide⟩
      ⟨fin5Env false true false true false, by decide, by decide⟩
  · exact both_polarities_of_nonmono (3 : Fin 5) T hT
      ⟨fin5Env false true false false false, by decide, by decide⟩
      ⟨fin5Env false true false false true, by decide, by decide⟩
  · exact both_polarities_of_nonmono (4 : Fin 5) T hT
      ⟨fin5Env false true false false false, by decide, by decide⟩
      ⟨fin5Env false true false true false, by decide, by decide⟩


private theorem m5_tight_var3_spec {T : Formula (Fin 5)} (hT : T.eval = m5)
    (hmin : T.size = formulaSize m5) (hsz : T.size = 13)
    {v m : Fin 5} (hvm : (v = 1 ∧ m = 2) ∨ (v = 2 ∧ m = 1))
    (hc0 : T.varCount 0 = 3) (hcv : T.varCount v = 3) (hcm : T.varCount m = 3)
    (hc3 : T.varCount 3 = 2) (hc4 : T.varCount 4 = 2) :
    ∃ (ε : Bool) (T' : Formula (Fin 5)) (p1 p2 pmin sa sm : Pos),
      T.restrict (singleAssign v ε) = .inr T' ∧ T'.size = 8 ∧
      p1 ∈ T.leavesOf v ∧ p2 ∈ T.leavesOf v ∧ pmin ∈ T.leavesOf v ∧
      p1 ≠ p2 ∧ p1 ≠ pmin ∧ p2 ≠ pmin ∧
      sibPos p1 = some sa ∧ sibPos p2 = some sm ∧
      sa ∈ T.leavesOf 0 ∧ sm ∈ T.leavesOf m ∧
      (∀ r ∈ T.leafPos, r ∉ T.leavesOf v → r ≠ sa → r ≠ sm → r ∈ survivingLeaves (singleAssign v ε) T T') ∧
      (∀ q ∈ T'.leavesOf 0, ∃ s ∈ T'.leavesOf m, sibPos q = some s) ∧
      (∀ q ∈ T'.leavesOf m, ∃ s ∈ T'.leavesOf 0, sibPos q = some s) := by
  have hge2 : 2 ≤ T.size := by omega
  have hv0 : v ≠ 0 := by rcases hvm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hmv : m ≠ v := by rcases hvm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  obtain ⟨ε, hge2_maj⟩ := exists_maj_absorb_of_count3 hge2 v hcv
  obtain ⟨T', T4, hres, _, hT4eval, hT4sz, hT4vc, hT4lv, _⟩ := m5_restrict_xor_to_q4 T hT v hv0 ε
  have hT'ge8 : 8 ≤ T'.size := by
    have := formulaSize_le T4 hT4eval; rw [q4Pol_formula_size, hT4sz] at this; exact this
  have hbound := lemma1_restrict_size_le_of_val m5_not_const hT hmin hge2 v ε hres
  have hle_sum := sibSum_ge_len hge2 ((T.leavesOf v).filter (fun p => T.absorbVal p == some ε))
    (fun p hp => (List.mem_filter.mp (List.mem_filter.mp hp).1).1)
  have hle_tot := Nat.le_trans (Nat.add_le_add_left hle_sum (T'.size + T.varCount v)) hbound
  have hT'8 : T'.size = 8 := by omega
  have hmaj2 : ((T.leavesOf v).filter (fun p => T.absorbVal p == some ε)).length = 2 := by omega
  have hsp := tight_single_restrict_spec m5_not_const hT hmin hge2 v ε hres (by omega)
  have hpart := absorbVal_partition_length hge2 v
  have hmin1 : ((T.leavesOf v).filter (fun p => T.absorbVal p == some (!ε))).length = 1 := by
    cases ε <;> simp at hpart hmaj2 ⊢ <;> omega
  obtain ⟨h4c0, h4c1, h4c2, h4c3, h4_01, h4_10, _⟩ := q4Pol_min_rigidity (!ε) T4 hT4eval (by omega)
  have hp0 : m5RestrictProj v 0 = 0 := by rcases hvm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hpm : m5RestrictProj v m = 1 := by rcases hvm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hp3 : m5RestrictProj v 3 = 2 := by rcases hvm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hp4 : m5RestrictProj v 4 = 3 := by rcases hvm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hT'c0 : T'.varCount 0 = 2 := by rw [← hT4vc 0 hv0.symm, hp0]; exact h4c0
  have hT'cm : T'.varCount m = 2 := by rw [← hT4vc m hmv, hpm]; exact h4c1
  have hT'c3 : T'.varCount 3 = 2 := by rw [← hT4vc 3 (by rcases hvm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide), hp3]; exact h4c2
  have hT'c4 : T'.varCount 4 = 2 := by rw [← hT4vc 4 (by rcases hvm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide), hp4]; exact h4c3
  have hnd_maj := list_nodup_filter (T.leavesOf_nodup v) (fun p => T.absorbVal p == some ε)
  cases hml : (T.leavesOf v).filter (fun p => T.absorbVal p == some ε) with
  | nil => simp [hml] at hmaj2
  | cons p1 rest =>
    cases rest with
    | nil => simp [hml] at hmaj2
    | cons p2 rest2 =>
      cases rest2 with
      | cons _ _ => simp [hml] at hmaj2
      | nil =>
        rw [hml] at hnd_maj
        have hp12 : p1 ≠ p2 := by rcases List.nodup_cons.mp hnd_maj with ⟨hn, _⟩; intro h; subst h; exact hn (by simp)
        have hp1f : p1 ∈ (T.leavesOf v).filter (fun p => T.absorbVal p == some ε) := by simp [hml]
        have hp2f : p2 ∈ (T.leavesOf v).filter (fun p => T.absorbVal p == some ε) := by simp [hml]
        have ha1 : T.absorbVal p1 = some ε := by simpa using (List.mem_filter.mp hp1f).2
        have ha2 : T.absorbVal p2 = some ε := by simpa using (List.mem_filter.mp hp2f).2
        cases hmn : (T.leavesOf v).filter (fun p => T.absorbVal p == some (!ε)) with
        | nil => simp [hmn] at hmin1
        | cons pmin restm =>
          cases restm with
          | cons _ _ => simp [hmn] at hmin1
          | nil =>
            have hpmf : pmin ∈ (T.leavesOf v).filter (fun p => T.absorbVal p == some (!ε)) := by simp [hmn]
            have ham : T.absorbVal pmin = some (!ε) := by simpa using (List.mem_filter.mp hpmf).2
            have hp1m : p1 ≠ pmin := fun h => by rw [h, ham] at ha1; cases ε <;> cases ha1
            have hp2m : p2 ≠ pmin := fun h => by rw [h, ham] at ha2; cases ε <;> cases ha2
            obtain ⟨pa1, d1, w1, pol1, hpd1, hsib1, hw1v⟩ := hsp.1 p1 hp1f
            obtain ⟨pa2, d2, w2, pol2, hpd2, hsib2, hw2v⟩ := hsp.1 p2 hp2f
            let s1 := pa1 ++ [!d1]; let s2 := pa2 ++ [!d2]
            have hs1_eq : sibPos p1 = some s1 := by rw [hpd1, sibPos_append]
            have hs2_eq : sibPos p2 = some s2 := by rw [hpd2, sibPos_append]
            have hs1_del : s1 ∉ survivingLeaves (singleAssign v ε) T T' :=
              hsp.2.2.2.1 s1 (List.mem_append_right _ (by rw [hml]; simp [hs1_eq]))
            have hs2_del : s2 ∉ survivingLeaves (singleAssign v ε) T T' :=
              hsp.2.2.2.1 s2 (List.mem_append_right _ (by rw [hml]; simp [hs2_eq]))

            have hw_in0m : ∀ (w : Fin 5) (pol : Bool) (s : Pos), T.subAt s = some (.lit w pol) →
                w ≠ v → s ∉ survivingLeaves (singleAssign v ε) T T' → w = 0 ∨ w = m := by
              intro w pol s hsub hwv hdel
              have h3 : w ≠ 3 := fun h => by
                have := varCount_drop_one_of_deleted hres ((mem_leavesOf_iff 3 T s).mpr ⟨pol, h ▸ hsub⟩) hdel; omega
              have h4 : w ≠ 4 := fun h => by
                have := varCount_drop_one_of_deleted hres ((mem_leavesOf_iff 4 T s).mpr ⟨pol, h ▸ hsub⟩) hdel; omega
              rcases hvm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases w <;> simp_all
            have hw1_0m := hw_in0m w1 pol1 s1 hsib1 hw1v hs1_del
            have hw2_0m := hw_in0m w2 pol2 s2 hsib2 hw2v hs2_del

            have hsurv_gen : ∀ r ∈ T.leafPos, r ∉ T.leavesOf v → r ≠ s1 → r ≠ s2 →
                r ∈ survivingLeaves (singleAssign v ε) T T' := by
              intro r hrl hrv hr1 hr2
              refine hsp.2.2.2.2 r hrl (fun hm => ?_)
              rcases List.mem_append.mp hm with h1 | h2
              · exact hrv h1
              · rw [hml] at h2; simp only [List.filterMap_cons, hs1_eq, hs2_eq, List.filterMap_nil,
                  List.mem_cons, List.not_mem_nil, or_false] at h2
                rcases h2 with rfl | rfl; exact hr1 rfl; exact hr2 rfl
            have hmem_one : ∀ u : Fin 5, u ≠ v → T.varCount u = 3 → T'.varCount u = 2 →
                s1 ∈ T.leavesOf u ∨ s2 ∈ T.leavesOf u := by
              intro u huv hcu hT'cu
              exact Classical.byContradiction fun hnot => by
                have h1 : s1 ∉ T.leavesOf u := fun h => hnot (Or.inl h)
                have h2 : s2 ∉ T.leavesOf u := fun h => hnot (Or.inr h)
                have hexq : ∀ r ∈ T.leavesOf u, ∃ q ∈ T'.leavesOf u, origPos (singleAssign v ε) T q = some r := by
                  intro r hr
                  have hrs := hsurv_gen r (List.mem_filter.mp hr).1 (fun h => leavesOf_disj huv hr h)
                    (fun h => h1 (h ▸ hr)) (fun h => h2 (h ▸ hr))
                  rcases (survivingLeaves_mem_iff (singleAssign v ε) hres r).mp hrs with ⟨q, hq, hor⟩
                  rcases origPos_leaf (singleAssign v ε) hres hq with ⟨r', v', pol', hor', _, hsubq', hsubp', _⟩
                  rw [hor] at hor'; cases hor'
                  rcases (mem_leavesOf_iff u T r).mp hr with ⟨_, hsu⟩; rw [hsu] at hsubp'; cases hsubp'
                  exact ⟨q, (mem_leavesOf_iff u T' q).mpr ⟨pol', hsubq'⟩, hor⟩
                open Classical in
                let f : Pos → Pos := fun r => if h : r ∈ T.leavesOf u then Classical.choose (hexq r h) else []
                have hle' := list_length_le_of_inj (T.leavesOf_nodup u) f
                  (fun a b ha hb heq => by
                    simp only [f, ha, hb, ↓reduceDIte] at heq
                    have ha' := (Classical.choose_spec (hexq a ha)).2
                    have hb' := (Classical.choose_spec (hexq b hb)).2
                    rw [heq] at ha'; rw [ha'] at hb'; cases hb'; rfl)
                  (fun a ha => by simp only [f, ha, ↓reduceDIte]; exact (Classical.choose_spec (hexq a ha)).1)
                rw [leavesOf_length, leavesOf_length, hcu, hT'cu] at hle'; omega
            have h0m_s := hmem_one 0 hv0.symm hc0 hT'c0
            have hmm_s := hmem_one m hmv hcm hT'cm
            have h01' : ∀ q ∈ T'.leavesOf 0, ∃ s ∈ T'.leavesOf m, sibPos q = some s := by
              intro q hq
              obtain ⟨s, hs, hsq⟩ := h4_01 q (hp0 ▸ (hT4lv 0 q hv0.symm).mpr hq)
              exact ⟨s, (hT4lv m s hmv).mp (hpm ▸ hs), hsq⟩
            have h10' : ∀ q ∈ T'.leavesOf m, ∃ s ∈ T'.leavesOf 0, sibPos q = some s := by
              intro q hq
              obtain ⟨s, hs, hsq⟩ := h4_10 q (hpm ▸ (hT4lv m q hmv).mpr hq)
              exact ⟨s, (hT4lv 0 s hv0.symm).mp (hp0 ▸ hs), hsq⟩
            have hm0 : m ≠ 0 := by rcases hvm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
            rcases h0m_s with h1_0 | h2_0
            · rcases hmm_s with h1_m | h2_m
              · exact absurd h1_m (fun h => leavesOf_disj hm0 h h1_0)
              · exact ⟨ε, T', p1, p2, pmin, s1, s2, hres, hT'8, (List.mem_filter.mp hp1f).1, (List.mem_filter.mp hp2f).1,
                  (List.mem_filter.mp hpmf).1, hp12, hp1m, hp2m, hs1_eq, hs2_eq, h1_0, h2_m, hsurv_gen, h01', h10'⟩
            · rcases hmm_s with h1_m | h2_m
              · exact ⟨ε, T', p2, p1, pmin, s2, s1, hres, hT'8, (List.mem_filter.mp hp2f).1, (List.mem_filter.mp hp1f).1,
                  (List.mem_filter.mp hpmf).1, hp12.symm, hp2m, hp1m, hs2_eq, hs1_eq, h2_0, h1_m,
                  fun r hrl hrv hr2 hr1 => hsurv_gen r hrl hrv hr1 hr2, h01', h10'⟩
              · exact absurd h2_m (fun h => leavesOf_disj hm0 h h2_0)


private theorem m5_no_33322 {T : Formula (Fin 5)} (hT : T.eval = m5)
    (hmin : T.size = formulaSize m5) (hsz : T.size = 13)
    (hc0 : T.varCount 0 = 3) (hc1 : T.varCount 1 = 3) (hc2 : T.varCount 2 = 3)
    (hc3 : T.varCount 3 = 2) (hc4 : T.varCount 4 = 2) : False := by
  have hge2 : 2 ≤ T.size := by omega
  obtain ⟨ε1, T1', p11, p12, p1m, s1a, s1v, hres1, _, hp11, hp12, hp1m, _, hp11m, hp12m,
      hs1a, hs1v, hs1a_0, hs1v_2, hsurv1, h1_02, h1_20⟩ :=
    m5_tight_var3_spec hT hmin hsz (Or.inl ⟨rfl, rfl⟩) hc0 hc1 hc2 hc3 hc4
  obtain ⟨ε2, T2', p21, p22, p2m, s2a, s2u, hres2, _, hp21, hp22, hp2m, _, hp21m, hp22m,
      hs2a, hs2u, hs2a_0, hs2u_1, hsurv2, h2_01, h2_10⟩ :=
    m5_tight_var3_spec hT hmin hsz (Or.inr ⟨rfl, rfl⟩) hc0 hc2 hc1 hc3 hc4

  let is34 : Fin 5 → Bool := fun v => v == 3 || v == 4
  have hno34 : ∀ (p pa : Pos) (d : Bool) (S : Formula (Fin 5)),
      p ∈ T.leafPos → p = pa ++ [d] →
      (∃ v, T.varAt p = some v ∧ is34 v = true) →
      T.subAt (pa ++ [!d]) = some S →
      ∀ r ∈ T.subtreeLeaves (pa ++ [!d]), ∀ w, T.varAt r = some w → is34 w = false := by
    intro p pa d S hpl hpd ⟨v, hvp, hv34⟩ hsib r hr w hwr
    cases hw34 : is34 w
    · rfl
    · exfalso
      rcases (mem_leafPos_iff T p).mp hpl with ⟨v', polp, hsubp⟩
      simp [varAt, hsubp] at hvp; rw [← hvp] at hv34
      rcases (mem_leafPos_iff T r).mp ((mem_subtreeLeaves_iff T _ r).mp hr).1 with ⟨w', polr, hsubr⟩
      simp [varAt, hsubr] at hwr; rw [← hwr] at hw34
      by_cases hvw : v' = w'
      · subst hvw
        have hv0 := lemma1_sib_varCount_zero m5_not_const hT hmin ((mem_leavesOf_iff v' T p).mpr ⟨polp, hsubp⟩) hpd hsib
        rcases (mem_subtreeLeaves_iff T _ r).mp hr with ⟨_, ⟨t, rfl⟩⟩
        rw [subAt_append, hsib] at hsubr
        have := List.length_pos_of_mem ((mem_leavesOf_iff v' S t).mpr ⟨polr, hsubr⟩)
        rw [leavesOf_length, hv0] at this; omega
      · obtain ⟨pa', d', _, _, ε, hpd', _, _, habs⟩ := absorbVal_isSome_of_size_ge_two hge2 hpl
        rw [hpd] at hpd'; have hsp := splitLast_append pa d; rw [hpd', splitLast_append] at hsp; cases hsp
        have hv0 : v' ≠ 0 := by fin_cases v' <;> simp [is34] at hv34 <;> decide
        obtain ⟨T', T4, hres, _, hT4eval, hT4sz, hT4vc, _, _⟩ := m5_restrict_xor_to_q4 T hT v' hv0 ε
        have hr_del := sib_not_surviving_of_assign_absorb hres hsubp hpd habs (by simp [singleAssign]) r hr
        have hdrop := varCount_drop_one_of_deleted hres ((mem_leavesOf_iff w' T r).mpr ⟨polr, hsubr⟩) hr_del
        have hdel := lemma1_restrict_size_le_of_val m5_not_const hT hmin hge2 v' ε hres
        have hp_in : p ∈ (T.leavesOf v').filter (fun q => T.absorbVal q == some ε) :=
          List.mem_filter.mpr ⟨(mem_leavesOf_iff v' T p).mpr ⟨polp, hsubp⟩, by simp [habs]⟩
        have h1le := sibSum_ge_one hge2 hp_in hpl
        have hcv2 : T.varCount v' = 2 := by fin_cases v' <;> simp [is34] at hv34 <;> assumption
        have hcw2 : T.varCount w' = 2 := by fin_cases w' <;> simp [is34] at hw34 <;> assumption
        have hT4_le10 : T4.size ≤ 10 := by
          have := Nat.le_trans (Nat.add_le_add_left h1le (T'.size + T.varCount v')) hdel; omega
        have hproj1 : m5RestrictProj v' w' = 1 := by
          fin_cases v' <;> fin_cases w' <;> simp [is34] at hv34 hw34 <;> (try exact absurd rfl hvw) <;> rfl
        have hT4c1_le1 : T4.varCount 1 ≤ 1 := by rw [← hproj1, hT4vc w' (Ne.symm hvw)]; omega
        have hT4c1_pos : 1 ≤ T4.varCount 1 := by
          cases ε
          · exact varCount_pos_of_dependsOn (i := 1) ⟨fin4Env true false false false, by decide⟩ T4 hT4eval
          · exact varCount_pos_of_dependsOn (i := 1) ⟨fin4Env true false false false, by decide⟩ T4 hT4eval
        have := q4Pol_single_b_lower (!ε) T4 hT4eval (by omega); omega

  let L34 : List Pos := T.leavesOf 3 ++ T.leavesOf 4
  have hL34_len : L34.length = 4 := by simp [L34, leavesOf_length, hc3, hc4]
  have hL34_nd : L34.Nodup := list_nodup_append (T.leavesOf_nodup 3) (T.leavesOf_nodup 4)
    (fun p h3 h4 => leavesOf_disj (by decide) h3 h4)
  have hL34_is34 : ∀ p ∈ L34, p ∈ T.leafPos ∧ ∃ v, T.varAt p = some v ∧ is34 v = true := by
    intro p hp; rcases List.mem_append.mp hp with h3 | h4
    · rcases (mem_leavesOf_iff 3 T p).mp h3 with ⟨_, hs⟩; exact ⟨(List.mem_filter.mp h3).1, 3, by simp [varAt, hs], rfl⟩
    · rcases (mem_leavesOf_iff 4 T p).mp h4 with ⟨_, hs⟩; exact ⟨(List.mem_filter.mp h4).1, 4, by simp [varAt, hs], rfl⟩
  have hL34_sib_eq2 : ∀ p ∈ L34, ∃ pa d S, p = pa ++ [d] ∧ T.subAt (pa ++ [!d]) = some S ∧ S.size = 2 := by
    intro p hp
    obtain ⟨hpl, ⟨v, hvp, hv34⟩⟩ := hL34_is34 p hp
    rcases (mem_leafPos_iff T p).mp hpl with ⟨v', polp, hsubp⟩
    simp [varAt, hsubp] at hvp; rw [← hvp] at hv34
    obtain ⟨pa, d, _, S, ε, hpd, _, hsib, habs⟩ := absorbVal_isSome_of_size_ge_two hge2 hpl

    have hle2 : S.size ≤ 2 := Classical.byContradiction fun hge3 => by
      have hv0 : v' ≠ 0 := by fin_cases v' <;> simp [is34] at hv34 <;> decide
      let m : Fin 5 := if v' = 3 then 4 else 3
      have hmv : m ≠ v' := by fin_cases v' <;> simp [is34] at hv34 <;> decide
      have hproj1 : m5RestrictProj v' m = 1 := by fin_cases v' <;> simp [is34] at hv34 <;> rfl
      have hcv2 : T.varCount v' = 2 := by fin_cases v' <;> simp [is34] at hv34 <;> assumption
      obtain ⟨T', T4, hres, _, hT4eval, hT4sz, hT4vc, hT4lv, hT4pol⟩ := m5_restrict_xor_to_q4 T hT v' hv0 ε
      have hT'ge8 : 8 ≤ T'.size := by have := formulaSize_le T4 hT4eval; rw [q4Pol_formula_size, hT4sz] at this; exact this

      let D := T.leavesOf v' ++ T.subtreeLeaves (pa ++ [!d])
      have hD_nd : D.Nodup := list_nodup_append (T.leavesOf_nodup v') (T.subtreeLeaves_nodup _) (fun r hrv hrS => by
        rcases (mem_leavesOf_iff v' T r).mp hrv with ⟨_, hsr⟩
        have hf := hno34 p pa d S hpl hpd ⟨v', by simp [varAt, hsubp], hv34⟩ hsib r hrS v' (by simp [varAt, hsr])
        rw [hv34] at hf; cases hf)
      have hD_sub : ∀ r ∈ D, r ∈ T.leafPos := fun r hr => by
        rcases List.mem_append.mp hr with h1 | h2; exact (List.mem_filter.mp h1).1; exact ((mem_subtreeLeaves_iff T _ r).mp h2).1
      have hD_del : ∀ r ∈ D, r ∉ survivingLeaves (singleAssign v' ε) T T' := fun r hr => by
        rcases List.mem_append.mp hr with h1 | h2
        · rcases (mem_leavesOf_iff v' T r).mp h1 with ⟨pol, hs⟩
          exact not_mem_surviving_of_assigned (singleAssign v' ε) hres hs (b := ε) (by simp [singleAssign])
        · exact sib_not_surviving_of_assign_absorb hres hsubp hpd habs (by simp [singleAssign]) r h2
      have hle13 := size_add_deleted_le (singleAssign v' ε) hres hD_nd hD_sub hD_del
      rw [List.length_append, leavesOf_length, hcv2, subtreeLeaves_length hsib, hsz] at hle13
      have hT'8 : T'.size = 8 := by omega
      have hS3 : S.size = 3 := by omega
      have hsurv := mem_surviving_of_tight_deleted (singleAssign v' ε) hres hD_nd hD_sub hD_del
        (by rw [List.length_append, leavesOf_length, hcv2, subtreeLeaves_length hsib, hsz, hT'8, hS3])

      have hm0 : m ≠ 0 := by fin_cases v' <;> simp [is34] at hv34 <;> decide
      have ⟨⟨rt, hrt, hrt_pol⟩, ⟨rf, hrf, hrf_pol⟩, _⟩ := m5_xor_both_pol T hT m hm0
      have hsurv_m : ∀ r ∈ T.leavesOf m, r ∈ survivingLeaves (singleAssign v' ε) T T' := fun r hr =>
        hsurv r (List.mem_filter.mp hr).1 (fun hm => by
          rcases List.mem_append.mp hm with h1 | h2
          · exact leavesOf_disj hmv hr h1
          · rcases (mem_leavesOf_iff m T r).mp hr with ⟨_, hsr⟩
            have hm34 : is34 m = true := by fin_cases v' <;> simp [is34] at hv34 <;> rfl
            have hf := hno34 p pa d S hpl hpd ⟨v', by simp [varAt, hsubp], hv34⟩ hsib r h2 m (by simp [varAt, hsr])
            rw [hm34] at hf; cases hf)
      rcases (survivingLeaves_mem_iff (singleAssign v' ε) hres rt).mp (hsurv_m rt hrt) with ⟨qt, hqt, hort⟩
      rcases (survivingLeaves_mem_iff (singleAssign v' ε) hres rf).mp (hsurv_m rf hrf) with ⟨qf, hqf, horf⟩
      have hqt_pol : T'.polAt qt = some true := by
        rcases origPos_leaf (singleAssign v' ε) hres hqt with ⟨_, _, pol', hor', _, hsubq', hsubp', _⟩
        rw [hort] at hor'; cases hor'; simp [polAt, hsubp'] at hrt_pol; subst hrt_pol; simp [polAt, hsubq']
      have hqf_pol : T'.polAt qf = some false := by
        rcases origPos_leaf (singleAssign v' ε) hres hqf with ⟨_, _, pol', hor', _, hsubq', hsubp', _⟩
        rw [horf] at hor'; cases hor'; simp [polAt, hsubp'] at hrf_pol; subst hrf_pol; simp [polAt, hsubq']
      have hqt_m : qt ∈ T'.leavesOf m := by
        rcases origPos_leaf (singleAssign v' ε) hres hqt with ⟨_, _, pol', hor', _, hsubq', hsubp', _⟩
        rw [hort] at hor'; cases hor'; rcases (mem_leavesOf_iff m T rt).mp hrt with ⟨_, hs⟩
        rw [hs] at hsubp'; cases hsubp'; exact (mem_leavesOf_iff m T' qt).mpr ⟨pol', hsubq'⟩
      have hqf_m : qf ∈ T'.leavesOf m := by
        rcases origPos_leaf (singleAssign v' ε) hres hqf with ⟨_, _, pol', hor', _, hsubq', hsubp', _⟩
        rw [horf] at hor'; cases hor'; rcases (mem_leavesOf_iff m T rf).mp hrf with ⟨_, hs⟩
        rw [hs] at hsubp'; cases hsubp'; exact (mem_leavesOf_iff m T' qf).mpr ⟨pol', hsubq'⟩
      obtain ⟨_, _, _, _, _, _, h4pol1⟩ := q4Pol_min_rigidity (!ε) T4 hT4eval (by omega)
      have h1 := h4pol1 qt (hproj1 ▸ (hT4lv m qt hmv).mpr hqt_m)
      have h2 := h4pol1 qf (hproj1 ▸ (hT4lv m qf hmv).mpr hqf_m)
      rw [hT4pol qt, hqt_pol] at h1; rw [hT4pol qf, hqf_pol] at h2
      rw [← h1] at h2; cases h2

    have hne1 : S.size ≠ 1 := by
      intro hS1
      cases S with
      | node _ l r => simp [size] at hS1; have := l.size_pos; have := r.size_pos; omega
      | lit wr polr =>
        let r := pa ++ [!d]
        have hr_leaf : r ∈ T.leafPos := (mem_leafPos_iff T r).mpr ⟨wr, polr, hsib⟩
        have hwr_not34 : is34 wr = false :=
          hno34 p pa d (.lit wr polr) hpl hpd ⟨v', by simp [varAt, hsubp], hv34⟩ hsib r
            ((mem_subtreeLeaves_iff T (pa ++ [!d]) r).mpr ⟨hr_leaf, List.prefix_refl _⟩) wr (by simp [varAt, r, hsib])
        have hspr : sibPos r = some p := by rw [hpd, sibPos_append]; simp

        have hr_in1 : r ∈ T.leavesOf 1 := Classical.byContradiction fun hr_n1 => by
          have hr_ns1a : r ≠ s1a := fun h => by
            have := sibPos_sym hs1a; rw [← h, hspr] at this; injection this with hpeq
            exact leavesOf_disj (by fin_cases v' <;> simp [is34] at hv34 <;> decide)
              ((mem_leavesOf_iff v' T p).mpr ⟨polp, hsubp⟩) (hpeq ▸ hp11)
          have hr_ns1v : r ≠ s1v := fun h => by
            have := sibPos_sym hs1v; rw [← h, hspr] at this; injection this with hpeq
            exact leavesOf_disj (by fin_cases v' <;> simp [is34] at hv34 <;> decide)
              ((mem_leavesOf_iff v' T p).mpr ⟨polp, hsubp⟩) (hpeq ▸ hp12)
          have hp_surv1 : p ∈ survivingLeaves (singleAssign 1 ε1) T T1' :=
            hsurv1 p hpl (fun h => leavesOf_disj (by fin_cases v' <;> simp [is34] at hv34 <;> decide)
                ((mem_leavesOf_iff v' T p).mpr ⟨polp, hsubp⟩) h)
              (fun h => leavesOf_disj (by fin_cases v' <;> simp [is34] at hv34 <;> decide)
                ((mem_leavesOf_iff v' T p).mpr ⟨polp, hsubp⟩) (h ▸ hs1a_0))
              (fun h => leavesOf_disj (by fin_cases v' <;> simp [is34] at hv34 <;> decide)
                ((mem_leavesOf_iff v' T p).mpr ⟨polp, hsubp⟩) (h ▸ hs1v_2))
          have hr_surv1 := hsurv1 r hr_leaf hr_n1 hr_ns1a hr_ns1v
          rcases (survivingLeaves_mem_iff (singleAssign 1 ε1) hres1 p).mp hp_surv1 with ⟨qp, hqp, horp⟩
          rcases (survivingLeaves_mem_iff (singleAssign 1 ε1) hres1 r).mp hr_surv1 with ⟨qr, hqr, horr⟩
          obtain ⟨qa, hqpeq, hqreq, _, _, _, _⟩ :=
            cherry_preserved_of_both_survive (singleAssign 1 ε1) hres1 hqp hqr (hpd ▸ horp) horr
          have hsq : sibPos qr = some qp := by rw [hqreq, hqpeq, sibPos_append]; simp
          have hqp_v : qp ∈ T1'.leavesOf v' := by
            rcases origPos_leaf (singleAssign 1 ε1) hres1 hqp with ⟨_, _, pol', hor', _, hsq', hsp', _⟩
            rw [horp] at hor'; cases hor'; rw [hsubp] at hsp'; cases hsp'
            exact (mem_leavesOf_iff v' T1' qp).mpr ⟨polp, hsq'⟩
          have hqr_w : qr ∈ T1'.leavesOf wr := by
            rcases origPos_leaf (singleAssign 1 ε1) hres1 hqr with ⟨_, _, pol', hor', _, hsq', hsp', _⟩
            rw [horr] at hor'; cases hor'; rw [hsib] at hsp'; cases hsp'
            exact (mem_leavesOf_iff wr T1' qr).mpr ⟨polr, hsq'⟩
          have hwr02 : wr = 0 ∨ wr = 2 := by
            have hwr1 : wr ≠ 1 := fun h => hr_n1 ((mem_leavesOf_iff 1 T r).mpr ⟨polr, h ▸ hsib⟩)
            fin_cases wr <;> simp [is34] at hwr_not34 <;> simp_all
          rcases hwr02 with rfl | rfl
          · obtain ⟨s', hs', hsq'⟩ := h1_02 qr hqr_w
            rw [hsq] at hsq'; cases hsq'
            exact leavesOf_disj (by fin_cases v' <;> simp [is34] at hv34 <;> decide) hqp_v hs'
          · obtain ⟨s', hs', hsq'⟩ := h1_20 qr hqr_w
            rw [hsq] at hsq'; cases hsq'
            exact leavesOf_disj (by fin_cases v' <;> simp [is34] at hv34 <;> decide) hqp_v hs'

        have hr_in2 : r ∈ T.leavesOf 2 := Classical.byContradiction fun hr_n2 => by
          have hr_ns2a : r ≠ s2a := fun h => by
            have := sibPos_sym hs2a; rw [← h, hspr] at this; injection this with hpeq
            exact leavesOf_disj (by fin_cases v' <;> simp [is34] at hv34 <;> decide)
              ((mem_leavesOf_iff v' T p).mpr ⟨polp, hsubp⟩) (hpeq ▸ hp21)
          have hr_ns2u : r ≠ s2u := fun h => by
            have := sibPos_sym hs2u; rw [← h, hspr] at this; injection this with hpeq
            exact leavesOf_disj (by fin_cases v' <;> simp [is34] at hv34 <;> decide)
              ((mem_leavesOf_iff v' T p).mpr ⟨polp, hsubp⟩) (hpeq ▸ hp22)
          have hp_surv2 : p ∈ survivingLeaves (singleAssign 2 ε2) T T2' :=
            hsurv2 p hpl (fun h => leavesOf_disj (by fin_cases v' <;> simp [is34] at hv34 <;> decide)
                ((mem_leavesOf_iff v' T p).mpr ⟨polp, hsubp⟩) h)
              (fun h => leavesOf_disj (by fin_cases v' <;> simp [is34] at hv34 <;> decide)
                ((mem_leavesOf_iff v' T p).mpr ⟨polp, hsubp⟩) (h ▸ hs2a_0))
              (fun h => leavesOf_disj (by fin_cases v' <;> simp [is34] at hv34 <;> decide)
                ((mem_leavesOf_iff v' T p).mpr ⟨polp, hsubp⟩) (h ▸ hs2u_1))
          have hr_surv2 := hsurv2 r hr_leaf hr_n2 hr_ns2a hr_ns2u
          rcases (survivingLeaves_mem_iff (singleAssign 2 ε2) hres2 p).mp hp_surv2 with ⟨qp, hqp, horp⟩
          rcases (survivingLeaves_mem_iff (singleAssign 2 ε2) hres2 r).mp hr_surv2 with ⟨qr, hqr, horr⟩
          obtain ⟨qa, hqpeq, hqreq, _, _, _, _⟩ :=
            cherry_preserved_of_both_survive (singleAssign 2 ε2) hres2 hqp hqr (hpd ▸ horp) horr
          have hsq : sibPos qr = some qp := by rw [hqreq, hqpeq, sibPos_append]; simp
          have hqp_v : qp ∈ T2'.leavesOf v' := by
            rcases origPos_leaf (singleAssign 2 ε2) hres2 hqp with ⟨_, _, pol', hor', _, hsq', hsp', _⟩
            rw [horp] at hor'; cases hor'; rw [hsubp] at hsp'; cases hsp'
            exact (mem_leavesOf_iff v' T2' qp).mpr ⟨polp, hsq'⟩
          have hqr_w : qr ∈ T2'.leavesOf wr := by
            rcases origPos_leaf (singleAssign 2 ε2) hres2 hqr with ⟨_, _, pol', hor', _, hsq', hsp', _⟩
            rw [horr] at hor'; cases hor'; rw [hsib] at hsp'; cases hsp'
            exact (mem_leavesOf_iff wr T2' qr).mpr ⟨polr, hsq'⟩
          have hwr01 : wr = 0 ∨ wr = 1 := by
            have hwr2 : wr ≠ 2 := fun h => hr_n2 ((mem_leavesOf_iff 2 T r).mpr ⟨polr, h ▸ hsib⟩)
            fin_cases wr <;> simp [is34] at hwr_not34 <;> simp_all
          rcases hwr01 with rfl | rfl
          · obtain ⟨s', hs', hsq'⟩ := h2_01 qr hqr_w
            rw [hsq] at hsq'; cases hsq'
            exact leavesOf_disj (by fin_cases v' <;> simp [is34] at hv34 <;> decide) hqp_v hs'
          · obtain ⟨s', hs', hsq'⟩ := h2_10 qr hqr_w
            rw [hsq] at hsq'; cases hsq'
            exact leavesOf_disj (by fin_cases v' <;> simp [is34] at hv34 <;> decide) hqp_v hs'
        exact leavesOf_disj (by decide) hr_in1 hr_in2
    have hpos := S.size_pos
    exact ⟨pa, d, S, hpd, hsib, by omega⟩

  have hno_pmin : ∀ (v m : Fin 5) (ε : Bool) (T' : Formula (Fin 5)) (pm p1 p2 sa sm : Pos),
      (v = 1 ∧ m = 2) ∨ (v = 2 ∧ m = 1) →
      T.restrict (singleAssign v ε) = .inr T' →
      pm ∈ T.leavesOf v → p1 ∈ T.leavesOf v → p2 ∈ T.leavesOf v →
      p1 ≠ pm → p2 ≠ pm →
      sibPos p1 = some sa → sibPos p2 = some sm →
      sa ∈ T.leavesOf 0 → sm ∈ T.leavesOf m →
      (∀ r ∈ T.leafPos, r ∉ T.leavesOf v → r ≠ sa → r ≠ sm → r ∈ survivingLeaves (singleAssign v ε) T T') →
      (∀ q ∈ T'.leavesOf 0, ∃ s ∈ T'.leavesOf m, sibPos q = some s) →
      (∀ q ∈ T'.leavesOf m, ∃ s ∈ T'.leavesOf 0, sibPos q = some s) →
      ∀ p ∈ L34, ∀ pa d S, p = pa ++ [d] → T.subAt (pa ++ [!d]) = some S → S.size = 2 →
      pm ∉ T.subtreeLeaves (pa ++ [!d]) := by
    intro v m ε T' pm p1 p2 sa sm hvm hres hpm hp1 hp2 hp1m hp2m hsa hsm hsa0 hsmm hsurv h0m hm0
      p hp pa d S hpd hsib hS2 hpm_in
    obtain ⟨hpl, ⟨vp, hvp, hvp34⟩⟩ := hL34_is34 p hp
    rcases (mem_leafPos_iff T p).mp hpl with ⟨vp', polp, hsubp⟩
    simp [varAt, hsubp] at hvp; rw [← hvp] at hvp34
    cases S with
    | lit _ _ => simp [size] at hS2
    | node op l r =>
      have hl1 : l.size = 1 := by simp [size] at hS2; have := l.size_pos; have := r.size_pos; omega
      have hr1 : r.size = 1 := by simp [size] at hS2; have := l.size_pos; have := r.size_pos; omega
      cases l with
      | node _ a b => simp [size] at hl1; have := a.size_pos; have := b.size_pos; omega
      | lit wl poll =>
        cases r with
        | node _ a b => simp [size] at hr1; have := a.size_pos; have := b.size_pos; omega
        | lit wr polr =>

          have hsub_other : ∃ r' wr' polr',
              r' ∈ T.subtreeLeaves (pa ++ [!d]) ∧ sibPos r' = some pm ∧ T.subAt r' = some (.lit wr' polr') := by
            rcases (mem_subtreeLeaves_iff T (pa ++ [!d]) pm).mp hpm_in with ⟨_, ⟨t, ht⟩⟩
            cases t with
            | nil =>
              rcases (mem_leavesOf_iff v T pm).mp hpm with ⟨_, hspm⟩
              rw [← ht, List.append_nil, hsib] at hspm; cases hspm
            | cons b bs =>
              cases bs with
              | cons c cs =>
                rcases (mem_leavesOf_iff v T pm).mp hpm with ⟨_, hspm⟩
                have h1 := subAt_append T (pa ++ [!d]) (b :: c :: cs)
                rw [ht, hspm, hsib] at h1; cases b <;> simp [subAt] at h1
              | nil =>
                cases b
                · refine ⟨(pa ++ [!d]) ++ [true], wr, polr, ?_, by rw [sibPos_append]; simp [ht],
                    by rw [subAt_append, hsib]; rfl⟩
                  exact (mem_subtreeLeaves_iff T _ _).mpr ⟨(mem_leafPos_iff T _).mpr ⟨wr, polr, by rw [subAt_append, hsib]; rfl⟩, ⟨[true], rfl⟩⟩
                · refine ⟨(pa ++ [!d]) ++ [false], wl, poll, ?_, by rw [sibPos_append]; simp [ht],
                    by rw [subAt_append, hsib]; rfl⟩
                  exact (mem_subtreeLeaves_iff T _ _).mpr ⟨(mem_leafPos_iff T _).mpr ⟨wl, poll, by rw [subAt_append, hsib]; rfl⟩, ⟨[false], rfl⟩⟩
          rcases hsub_other with ⟨r', wr', polr', hr'_in, hsr'_pm, hsubr'⟩

          have hwr'_nev : wr' ≠ v := by
            intro heq; subst heq
            obtain ⟨pa', d', _, S', _, hpm_pd, _, hsib', _⟩ := absorbVal_isSome_of_size_ge_two hge2 (List.mem_filter.mp hpm).1
            have h1 := sibPos_sym hsr'_pm; rw [hpm_pd, sibPos_append] at h1; cases h1
            have hv0 := lemma1_sib_varCount_zero m5_not_const hT hmin hpm hpm_pd hsib'
            rw [hsubr'] at hsib'; cases hsib'; simp [varCount] at hv0

          have hwr'_n34 : is34 wr' = false :=
            hno34 p pa d (.node op (.lit wl poll) (.lit wr polr)) hpl hpd ⟨vp', by simp [varAt, hsubp], hvp34⟩ hsib
              r' hr'_in wr' (by simp [varAt, hsubr'])
          have hwr'_0m : wr' = 0 ∨ wr' = m := by
            rcases hvm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases wr' <;> simp [is34] at hwr'_n34 <;> simp_all

          have hr'_surv : r' ∈ survivingLeaves (singleAssign v ε) T T' := by
            refine hsurv r' ((mem_leafPos_iff T r').mpr ⟨wr', polr', hsubr'⟩)
              (fun h => hwr'_nev (by rcases (mem_leavesOf_iff v T r').mp h with ⟨_, hs⟩; rw [hsubr'] at hs; cases hs; rfl))
              (fun h => hp1m (by have h1 := sibPos_sym hsa; rw [← h, hsr'_pm] at h1; cases h1; rfl))
              (fun h => hp2m (by have h1 := sibPos_sym hsm; rw [← h, hsr'_pm] at h1; cases h1; rfl))
          have hvp'_nev : vp' ≠ v := by rcases hvm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases vp' <;> simp [is34] at hvp34 <;> decide
          have hvp'_ne0 : vp' ≠ 0 := by fin_cases vp' <;> simp [is34] at hvp34 <;> decide
          have hvp'_nem : vp' ≠ m := by rcases hvm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases vp' <;> simp [is34] at hvp34 <;> decide
          have hp_surv : p ∈ survivingLeaves (singleAssign v ε) T T' :=
            hsurv p hpl (fun h => leavesOf_disj hvp'_nev ((mem_leavesOf_iff vp' T p).mpr ⟨polp, hsubp⟩) h)
              (fun h => leavesOf_disj hvp'_ne0 ((mem_leavesOf_iff vp' T p).mpr ⟨polp, hsubp⟩) (h ▸ hsa0))
              (fun h => leavesOf_disj hvp'_nem ((mem_leavesOf_iff vp' T p).mpr ⟨polp, hsubp⟩) (h ▸ hsmm))

          cases hSr : (Formula.node op (.lit wl poll) (.lit wr polr)).restrict (singleAssign v ε) with
          | inl b =>
            exact absurd hr'_surv (not_mem_surviving_of_const_ancestor (singleAssign v ε) hres hsib hSr
              ((mem_subtreeLeaves_iff T _ r').mp hr'_in).2)
          | inr S' =>

            have hS'_sz1 : S'.size = 1 := by
              have hS'le := size_restrict_le (singleAssign v ε) (.node op (.lit wl poll) (.lit wr polr)) S' hSr

              have hS_vpos : 1 ≤ (Formula.node op (.lit wl poll) (.lit wr polr)).varCount v := by
                rcases (mem_subtreeLeaves_iff T (pa ++ [!d]) pm).mp hpm_in with ⟨_, ⟨t, ht⟩⟩
                rcases (mem_leavesOf_iff v T pm).mp hpm with ⟨polm, hspm⟩
                rw [← ht, subAt_append, hsib] at hspm
                have := List.length_pos_of_mem ((mem_leavesOf_iff v _ t).mpr ⟨polm, hspm⟩)
                rw [leavesOf_length] at this; exact this
              have hlt := size_restrict_lt_of_varCount_pos hS_vpos hSr
              have hpos := S'.size_pos; simp [size] at hlt; omega
            cases S' with
            | node _ a b => simp [size] at hS'_sz1; have := a.size_pos; have := b.size_pos; omega
            | lit w' pol' =>
              rcases (survivingLeaves_mem_iff (singleAssign v ε) hres p).mp hp_surv with ⟨qp, hqp, horp⟩
              obtain ⟨qa, hqpeq, _, hsub_sib, hsub_orig, _, _⟩ :=
                unexposed_leaf_spec (singleAssign v ε) hres hqp horp hpd hsib hSr
              let qr := qa ++ [!d]
              have hqr_leaf : qr ∈ T'.leafPos := (mem_leafPos_iff T' qr).mpr ⟨w', pol', hsub_sib⟩
              have hqr_in : qr ∈ T'.subtreeLeaves (qa ++ [!d]) :=
                (mem_subtreeLeaves_iff T' qr qr).mpr ⟨hqr_leaf, List.prefix_refl qr⟩
              obtain ⟨r₀, horr₀, hr₀_in⟩ := hsub_orig qr hqr_in

              have hw'0m : w' = 0 ∨ w' = m := by
                rcases origPos_leaf (singleAssign v ε) hres hqr_leaf with ⟨p₀, v₀, _, hor₀', _, hsq₀, hsp₀, hav₀⟩
                rw [horr₀] at hor₀'; cases hor₀'; rw [hsub_sib] at hsq₀; cases hsq₀
                have hw'_nev : w' ≠ v := fun h => by subst h; simp [singleAssign] at hav₀
                have hw'_n34 : is34 w' = false :=
                  hno34 p pa d (.node op (.lit wl poll) (.lit wr polr)) hpl hpd ⟨vp', by simp [varAt, hsubp], hvp34⟩ hsib
                    r₀ hr₀_in w' (by simp [varAt, hsp₀])
                rcases hvm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases w' <;> simp [is34] at hw'_n34 <;> simp_all
              have hsq : sibPos qr = some qp := by rw [hqpeq, sibPos_append]; simp
              have hqp_vp : qp ∈ T'.leavesOf vp' := by
                rcases origPos_leaf (singleAssign v ε) hres hqp with ⟨_, _, pol', hor', _, hsq', hsp', _⟩
                rw [horp] at hor'; cases hor'; rw [hsubp] at hsp'; cases hsp'
                exact (mem_leavesOf_iff vp' T' qp).mpr ⟨polp, hsq'⟩
              have hqr_w' : qr ∈ T'.leavesOf w' := (mem_leavesOf_iff w' T' qr).mpr ⟨pol', hsub_sib⟩
              rcases hw'0m with rfl | rfl
              · obtain ⟨s', hs', hsq'⟩ := h0m qr hqr_w'
                rw [hsq] at hsq'; cases hsq'; exact leavesOf_disj hvp'_nem hqp_vp hs'
              · obtain ⟨s', hs', hsq'⟩ := hm0 qr hqr_w'
                rw [hsq] at hsq'; cases hsq'; exact leavesOf_disj hvp'_ne0 hqp_vp hs'

  let sibL : Pos → List Pos := fun p => match sibPos p with | some s => T.subtreeLeaves s | none => []
  have hflat_len : (L34.flatMap sibL).length = 8 := by
    rw [List.length_flatMap]
    have h2 : ∀ p ∈ L34, (sibL p).length = 2 := by
      intro p hp; obtain ⟨pa, d, S, hpd, hsib, hS2⟩ := hL34_sib_eq2 p hp
      simp [sibL, hpd, sibPos_append, subtreeLeaves_length hsib, hS2]
    have aux : ∀ ls : List Pos, (∀ p ∈ ls, (sibL p).length = 2) → (ls.map (fun p => (sibL p).length)).sum = 2 * ls.length := by
      intro ls; induction ls with | nil => intro _; simp | cons a as ih =>
        intro h; simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := h a (by simp); have := ih (fun q hq => h q (List.mem_cons_of_mem a hq)); omega
    rw [aux L34 h2, hL34_len]
  have hflat_nd : (L34.flatMap sibL).Nodup := by
    refine list_nodup_flatMap hL34_nd (fun p _ => by
      simp only [sibL]; cases sibPos p with | none => exact List.nodup_nil | some s => exact T.subtreeLeaves_nodup s) ?_
    intro p1 p2 hp1 hp2 hne r hr1 hr2
    obtain ⟨hpl1, hv1⟩ := hL34_is34 p1 hp1; obtain ⟨hpl2, hv2⟩ := hL34_is34 p2 hp2
    obtain ⟨pa1, d1, _, _, _, hpd1, _, _, _⟩ := absorbVal_isSome_of_size_ge_two hge2 hpl1
    obtain ⟨pa2, d2, _, _, _, hpd2, _, _, _⟩ := absorbVal_isSome_of_size_ge_two hge2 hpl2
    simp only [sibL, hpd1, hpd2, sibPos_append] at hr1 hr2
    have hin := (lemma5_block_parents_incomp is34 hno34 hpl1 hpl2 hne hpd1 hpd2 hv1 hv2).2
    exact subtreeLeaves_disjoint_of_incomp T hin r hr1 hr2
  have hp1m_ne_p2m : p1m ≠ p2m := fun h => leavesOf_disj (by decide) hp1m (h ▸ hp2m)
  have hnd_pm : [p1m, p2m].Nodup := by simp [hp1m_ne_p2m]
  have hnd_all : ((L34.flatMap sibL) ++ (L34 ++ [p1m, p2m])).Nodup := by
    refine list_nodup_append hflat_nd (list_nodup_append hL34_nd hnd_pm (fun r hr34 hrpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrpm
      rcases List.mem_append.mp hr34 with h3 | h4 <;> rcases hrpm with rfl | rfl
      · exact leavesOf_disj (by decide) h3 hp1m
      · exact leavesOf_disj (by decide) h3 hp2m
      · exact leavesOf_disj (by decide) h4 hp1m
      · exact leavesOf_disj (by decide) h4 hp2m)) ?_
    intro r hrS hrRest
    rcases List.mem_flatMap.mp hrS with ⟨p, hp, hrp⟩
    obtain ⟨pa, d, S, hpd, hsib, hS2⟩ := hL34_sib_eq2 p hp
    simp only [sibL, hpd, sibPos_append] at hrp
    rcases List.mem_append.mp hrRest with hr34 | hrpm
    · obtain ⟨hpl, hv⟩ := hL34_is34 p hp
      obtain ⟨_, w, hwr, hw34⟩ := hL34_is34 r hr34
      have hf := hno34 p pa d S hpl hpd hv hsib r hrp w hwr
      rw [hw34] at hf; cases hf
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrpm
      rcases hrpm with heq | heq
      · rw [heq] at hrp
        exact hno_pmin 1 2 ε1 T1' p1m p11 p12 s1a s1v (Or.inl ⟨rfl, rfl⟩) hres1 hp1m hp11 hp12 hp11m hp12m
          hs1a hs1v hs1a_0 hs1v_2 hsurv1 h1_02 h1_20 p hp pa d S hpd hsib hS2 hrp
      · rw [heq] at hrp
        exact hno_pmin 2 1 ε2 T2' p2m p21 p22 s2a s2u (Or.inr ⟨rfl, rfl⟩) hres2 hp2m hp21 hp22 hp21m hp22m
          hs2a hs2u hs2a_0 hs2u_1 hsurv2 h2_01 h2_10 p hp pa d S hpd hsib hS2 hrp
  have hle13 := list_length_le_of_subset_nodup hnd_all (fun r hr => by
    rcases List.mem_append.mp hr with h1 | h2
    · rcases List.mem_flatMap.mp h1 with ⟨p, _, hrp⟩
      simp only [sibL] at hrp
      cases hsp : sibPos p with | none => simp [hsp] at hrp | some s => simp only [hsp] at hrp; exact ((mem_subtreeLeaves_iff T s r).mp hrp).1
    · rcases List.mem_append.mp h2 with h3 | h4
      · exact (hL34_is34 r h3).1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
        rcases h4 with rfl | rfl
        · exact (List.mem_filter.mp hp1m).1
        · exact (List.mem_filter.mp hp2m).1)
  rw [List.length_append, List.length_append, hflat_len, hL34_len, leafPos_length, hsz] at hle13
  simp at hle13


theorem m5_formula_size : formulaSize m5 = 14 := by
  apply formulaSize_eq_of _ _ (hasFormula_fin (by omega) m5)
  · let x12 : Formula (Fin 5) :=
      .node .and (.node .or (.lit 1 true) (.lit 2 true)) (.node .or (.lit 1 false) (.lit 2 false))
    let x34 : Formula (Fin 5) :=
      .node .and (.node .or (.lit 3 true) (.lit 4 true)) (.node .or (.lit 3 false) (.lit 4 false))
    let T : Formula (Fin 5) :=
      .node .or (.node .and x12 (.node .or (.lit 0 true) x34))
                (.node .and (.lit 0 true) x34)
    exact formulaSize_le T (funext fun env => by
      simp only [T, x12, x34, Formula.eval, GateOp.eval, evalLit, m5]
      cases env 0 <;> cases env 1 <;> cases env 2 <;> cases env 3 <;> cases env 4 <;> rfl)
  · intro T0 hT0
    exact Classical.byContradiction fun hlt => by
      obtain ⟨T, hT, hmin⟩ := exists_min_formula (hasFormula_fin (by omega) m5)
      have hle0 := formulaSize_le T0 hT0
      have hle13 : T.size ≤ 13 := by omega
      have hge2 : 2 ≤ T.size := by have := (m5_xor_both_pol T hT 1 (by decide)).2.2; have := varCount_le_size 1 T; omega
      have hc0_ge2 : 2 ≤ T.varCount 0 := by
        have hpos := varCount_pos_of_dependsOn (i := 0) ⟨fin5Env false true false false false, by decide⟩ T hT
        by_cases h1 : T.varCount 0 = 1
        · have := m5_single_a_lower T hT h1; omega
        · omega
      have hc1_ge2 := (m5_xor_both_pol T hT 1 (by decide)).2.2
      have hc2_ge2 := (m5_xor_both_pol T hT 2 (by decide)).2.2
      have hc3_ge2 := (m5_xor_both_pol T hT 3 (by decide)).2.2
      have hc4_ge2 := (m5_xor_both_pol T hT 4 (by decide)).2.2
      have hsum := varCountSum_finRange T; simp [varCountSum, List.finRange] at hsum

      have hres0_ge8 : ∀ ε : Bool, ∃ T', T.restrict (singleAssign 0 ε) = .inr T' ∧ 8 ≤ T'.size := by
        intro ε
        have hnc : ¬ IsConstant (fnRestrict (singleAssign 0 ε) m5) := by
          rintro ⟨b, hb⟩
          have ha := hb (fin5Env false false false false false)
          have hb' := hb (fin5Env false true false true false)
          cases ε <;> simp [fnRestrict, applyAssign, singleAssign, m5, maj3Val, fin5Env] at ha hb' <;> simp_all
        obtain ⟨T', hres, hT'⟩ := restrict_eq_inr_of_not_const (singleAssign 0 ε) T hT hnc
        have h1 : 2 ≤ T'.varCount 1 := by
          cases ε
          · exact (both_polarities_of_nonmono (1 : Fin 5) T' hT'
              ⟨fin5Env false false false true false, by decide, by decide⟩
              ⟨fin5Env false false true true false, by decide, by decide⟩).2.2
          · exact (both_polarities_of_nonmono (1 : Fin 5) T' hT'
              ⟨fin5Env false false false false false, by decide, by decide⟩
              ⟨fin5Env false false true false false, by decide, by decide⟩).2.2
        have h2 : 2 ≤ T'.varCount 2 := by
          cases ε
          · exact (both_polarities_of_nonmono (2 : Fin 5) T' hT'
              ⟨fin5Env false false false true false, by decide, by decide⟩
              ⟨fin5Env false true false true false, by decide, by decide⟩).2.2
          · exact (both_polarities_of_nonmono (2 : Fin 5) T' hT'
              ⟨fin5Env false false false false false, by decide, by decide⟩
              ⟨fin5Env false true false false false, by decide, by decide⟩).2.2
        have h3 : 2 ≤ T'.varCount 3 := by
          cases ε
          · exact (both_polarities_of_nonmono (3 : Fin 5) T' hT'
              ⟨fin5Env false true false false false, by decide, by decide⟩
              ⟨fin5Env false true false false true, by decide, by decide⟩).2.2
          · exact (both_polarities_of_nonmono (3 : Fin 5) T' hT'
              ⟨fin5Env false false false false false, by decide, by decide⟩
              ⟨fin5Env false false false false true, by decide, by decide⟩).2.2
        have h4 : 2 ≤ T'.varCount 4 := by
          cases ε
          · exact (both_polarities_of_nonmono (4 : Fin 5) T' hT'
              ⟨fin5Env false true false false false, by decide, by decide⟩
              ⟨fin5Env false true false true false, by decide, by decide⟩).2.2
          · exact (both_polarities_of_nonmono (4 : Fin 5) T' hT'
              ⟨fin5Env false false false false false, by decide, by decide⟩
              ⟨fin5Env false false false true false, by decide, by decide⟩).2.2
        have hs := varCountSum_finRange T'; simp [varCountSum, List.finRange] at hs
        exact ⟨T', hres, by omega⟩

      have hxor_le3 : ∀ v : Fin 5, v ≠ 0 → T.varCount v ≤ 3 := by
        intro v hv
        exact Classical.byContradiction fun h4 => by
          have hpart := absorbVal_partition_length hge2 v
          have hex : ∃ ε : Bool, 2 ≤ ((T.leavesOf v).filter (fun p => T.absorbVal p == some ε)).length := by
            by_cases h0 : 2 ≤ ((T.leavesOf v).filter (fun p => T.absorbVal p == some false)).length
            · exact ⟨false, h0⟩
            · exact ⟨true, by omega⟩
          rcases hex with ⟨ε, hmaj2⟩
          obtain ⟨T', T4, hres, _, hT4eval, hT4sz, _, _, _⟩ := m5_restrict_xor_to_q4 T hT v hv ε
          have hT'ge8 : 8 ≤ T'.size := by have := formulaSize_le T4 hT4eval; rw [q4Pol_formula_size, hT4sz] at this; exact this
          have hb := lemma1_restrict_size_le_of_val m5_not_const hT hmin hge2 v ε hres
          have hs := sibSum_ge_len hge2 ((T.leavesOf v).filter (fun p => T.absorbVal p == some ε))
            (fun p hp => (List.mem_filter.mp (List.mem_filter.mp hp).1).1)
          have := Nat.le_trans (Nat.add_le_add_left hs (T'.size + T.varCount v)) hb; omega

      have hex_xor3 : T.varCount 1 = 3 ∨ T.varCount 2 = 3 ∨ T.varCount 3 = 3 ∨ T.varCount 4 = 3 := by
        exact Classical.byContradiction fun hnot => by
          have h12 : T.varCount 1 = 2 := by have := hxor_le3 1 (by decide); omega
          have h22 : T.varCount 2 = 2 := by have := hxor_le3 2 (by decide); omega
          have h32 : T.varCount 3 = 2 := by have := hxor_le3 3 (by decide); omega
          have h42 : T.varCount 4 = 2 := by have := hxor_le3 4 (by decide); omega
          have hpart0 := absorbVal_partition_length hge2 (0 : Fin 5)
          have hex0 : ∃ ε : Bool, 1 ≤ ((T.leavesOf 0).filter (fun p => T.absorbVal p == some ε)).length := by
            by_cases h0 : 1 ≤ ((T.leavesOf 0).filter (fun p => T.absorbVal p == some false)).length
            · exact ⟨false, h0⟩
            · exact ⟨true, by omega⟩
          rcases hex0 with ⟨ε, hge1⟩
          obtain ⟨T', hres, h8⟩ := hres0_ge8 ε
          have hb := lemma1_restrict_size_le_of_val m5_not_const hT hmin hge2 0 ε hres
          have hs := sibSum_ge_len hge2 ((T.leavesOf 0).filter (fun p => T.absorbVal p == some ε))
            (fun p hp => (List.mem_filter.mp (List.mem_filter.mp hp).1).1)
          have := Nat.le_trans (Nat.add_le_add_left hs (T'.size + T.varCount 0)) hb; omega

      have hmate3 : ∀ (v m : Fin 5), ((v = 1 ∧ m = 2) ∨ (v = 2 ∧ m = 1) ∨ (v = 3 ∧ m = 4) ∨ (v = 4 ∧ m = 3)) →
          T.varCount v = 3 → T.size = 13 ∧ T.varCount m = 3 := by
        intro v m hvm hcv
        have hv0 : v ≠ 0 := by rcases hvm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        have hm0 : m ≠ 0 := by rcases hvm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        have hmv : m ≠ v := by rcases hvm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        have hpm : m5RestrictProj v m = 1 := by rcases hvm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
        obtain ⟨ε, hge2_maj⟩ := exists_maj_absorb_of_count3 hge2 v hcv
        obtain ⟨T', T4, hres, _, hT4eval, hT4sz, hT4vc, hT4lv, hT4pol⟩ := m5_restrict_xor_to_q4 T hT v hv0 ε
        have hT'ge8 : 8 ≤ T'.size := by have := formulaSize_le T4 hT4eval; rw [q4Pol_formula_size, hT4sz] at this; exact this
        have hb := lemma1_restrict_size_le_of_val m5_not_const hT hmin hge2 v ε hres
        have hs := sibSum_ge_len hge2 ((T.leavesOf v).filter (fun p => T.absorbVal p == some ε))
          (fun p hp => (List.mem_filter.mp (List.mem_filter.mp hp).1).1)
        have htot := Nat.le_trans (Nat.add_le_add_left hs (T'.size + T.varCount v)) hb
        have hsz13 : T.size = 13 := by omega
        have hT'8 : T'.size = 8 := by omega
        obtain ⟨_, h4c1, _, _, _, _, h4pol1⟩ := q4Pol_min_rigidity (!ε) T4 hT4eval (by omega)
        have hT'cm : T'.varCount m = 2 := by rw [← hT4vc m hmv, hpm]; exact h4c1
        have hcm3 : T.varCount m = 3 := by
          have hcm_ge2 := (m5_xor_both_pol T hT m hm0).2.2
          have hcm_le3 := hxor_le3 m hm0
          by_cases hcm2 : T.varCount m = 2
          · exfalso

            have hsurv_all : ∀ r ∈ T.leavesOf m, r ∈ survivingLeaves (singleAssign v ε) T T' := fun r hr =>
              Classical.byContradiction fun hdel => by
                have := varCount_drop_one_of_deleted hres hr hdel; omega
            have ⟨⟨rt, hrt, hrt_pol⟩, ⟨rf, hrf, hrf_pol⟩, _⟩ := m5_xor_both_pol T hT m hm0
            rcases (survivingLeaves_mem_iff (singleAssign v ε) hres rt).mp (hsurv_all rt hrt) with ⟨qt, hqt, hort⟩
            rcases (survivingLeaves_mem_iff (singleAssign v ε) hres rf).mp (hsurv_all rf hrf) with ⟨qf, hqf, horf⟩
            have hqt_pol : T'.polAt qt = some true := by
              rcases origPos_leaf (singleAssign v ε) hres hqt with ⟨_, _, pol', hor', _, hsq', hsp', _⟩
              rw [hort] at hor'; cases hor'; simp [polAt, hsp'] at hrt_pol; subst hrt_pol; simp [polAt, hsq']
            have hqf_pol : T'.polAt qf = some false := by
              rcases origPos_leaf (singleAssign v ε) hres hqf with ⟨_, _, pol', hor', _, hsq', hsp', _⟩
              rw [horf] at hor'; cases hor'; simp [polAt, hsp'] at hrf_pol; subst hrf_pol; simp [polAt, hsq']
            have hqt_m : qt ∈ T'.leavesOf m := by
              rcases origPos_leaf (singleAssign v ε) hres hqt with ⟨_, _, pol', hor', _, hsq', hsp', _⟩
              rw [hort] at hor'; cases hor'; rcases (mem_leavesOf_iff m T rt).mp hrt with ⟨_, hs⟩
              rw [hs] at hsp'; cases hsp'; exact (mem_leavesOf_iff m T' qt).mpr ⟨pol', hsq'⟩
            have hqf_m : qf ∈ T'.leavesOf m := by
              rcases origPos_leaf (singleAssign v ε) hres hqf with ⟨_, _, pol', hor', _, hsq', hsp', _⟩
              rw [horf] at hor'; cases hor'; rcases (mem_leavesOf_iff m T rf).mp hrf with ⟨_, hs⟩
              rw [hs] at hsp'; cases hsp'; exact (mem_leavesOf_iff m T' qf).mpr ⟨pol', hsq'⟩
            have h1 := h4pol1 qt (hpm ▸ (hT4lv m qt hmv).mpr hqt_m)
            have h2 := h4pol1 qf (hpm ▸ (hT4lv m qf hmv).mpr hqf_m)
            rw [hT4pol qt, hqt_pol] at h1; rw [hT4pol qf, hqf_pol] at h2
            rw [← h1] at h2; cases h2
          · omega
        exact ⟨hsz13, hcm3⟩

      have h12_or_34 : (T.size = 13 ∧ T.varCount 1 = 3 ∧ T.varCount 2 = 3) ∨
                       (T.size = 13 ∧ T.varCount 3 = 3 ∧ T.varCount 4 = 3) := by
        rcases hex_xor3 with h1 | h2 | h3 | h4
        · have ⟨hs, hm⟩ := hmate3 1 2 (Or.inl ⟨rfl, rfl⟩) h1; exact Or.inl ⟨hs, h1, hm⟩
        · have ⟨hs, hm⟩ := hmate3 2 1 (Or.inr (Or.inl ⟨rfl, rfl⟩)) h2; exact Or.inl ⟨hs, hm, h2⟩
        · have ⟨hs, hm⟩ := hmate3 3 4 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) h3; exact Or.inr ⟨hs, h3, hm⟩
        · have ⟨hs, hm⟩ := hmate3 4 3 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) h4; exact Or.inr ⟨hs, hm, h4⟩
      rcases h12_or_34 with ⟨hsz13, hc1, hc2⟩ | ⟨hsz13, hc3, hc4⟩
      · have hnot3 : T.varCount 3 ≠ 3 := fun h => by have := (hmate3 3 4 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) h).2; omega
        have hnot4 : T.varCount 4 ≠ 3 := fun h => by have := (hmate3 4 3 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) h).2; omega
        have h3u := hxor_le3 3 (by decide); have h4u := hxor_le3 4 (by decide)
        exact m5_no_33322 hT hmin hsz13 (by omega) hc1 hc2 (by omega) (by omega)
      · have hnot1 : T.varCount 1 ≠ 3 := fun h => by have := (hmate3 1 2 (Or.inl ⟨rfl, rfl⟩) h).2; omega
        have hnot2 : T.varCount 2 ≠ 3 := fun h => by have := (hmate3 2 1 (Or.inr (Or.inl ⟨rfl, rfl⟩)) h).2; omega
        have h1u := hxor_le3 1 (by decide); have h2u := hxor_le3 2 (by decide)
        let Ts := T.mapVars m5SwapBlocks (fun _ => false)
        have hvc := fun w => varCount_mapVars_invol m5SwapBlocks m5SwapBlocks_invol T w
        exact m5_no_33322 (m5_mapVars_swapBlocks hT) (by simpa [Ts] using hmin) (by simpa [Ts] using hsz13)
          (by rw [hvc]; simp [m5SwapBlocks]; omega)
          (by rw [hvc]; simp [m5SwapBlocks]; exact hc3)
          (by rw [hvc]; simp [m5SwapBlocks]; exact hc4)
          (by rw [hvc]; simp [m5SwapBlocks]; omega)
          (by rw [hvc]; simp [m5SwapBlocks]; omega)



theorem maj3_comp_xor2_eval_eq (env : Fin 6 → Bool) :
    comp maj3 xor2 env = maj3Val (env 0 != env 1) (env 2 != env 3) (env 4 != env 5) := by
  rfl

theorem maj3_comp_xor2_not_const : ¬ IsConstant (comp maj3 xor2) := by
  rintro ⟨b, hb⟩
  have h0 := hb (fun _ => false)
  have h1 := hb (fun i => decide (i = 0 ∨ i = 2))
  simp [maj3_comp_xor2_eval_eq, maj3Val] at h0 h1; simp_all


theorem maj3_comp_xor2_restrict_ge14 (T : Formula (Fin 6)) (hT : T.eval = comp maj3 xor2)
    (v : Fin 6) (ε : Bool) :
    ∃ T', T.restrict (singleAssign v ε) = .inr T' ∧ 14 ≤ T'.size := by
  have hnc : ¬ IsConstant (fnRestrict (singleAssign v ε) (comp maj3 xor2)) := by
    rintro ⟨b, hb⟩
    have h0 := hb (fun _ => false)
    have h1 := hb (fun i => decide (i = 0 ∨ i = 2 ∨ i = 4))
    fin_cases v <;> cases ε <;>
      simp only [fnRestrict, applyAssign, singleAssign, maj3_comp_xor2_eval_eq, maj3Val, Fin.reduceEq, ↓reduceIte,
        Option.getD_some, Option.getD_none,
        Bool.bne_false, Bool.bne_true, Bool.false_bne, Bool.true_bne,
        Bool.and_false, Bool.and_true, Bool.or_false, Bool.or_true,
        Bool.false_and, Bool.false_or] at h0 h1 <;>
      simp_all
  obtain ⟨T', hres, hT'⟩ := restrict_eq_inr_of_not_const (singleAssign v ε) T hT hnc
  let proj : Fin 6 → Fin 5 := match v.val with
    | 0 => fun i => match i.val with | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | _ => 0
    | 1 => fun i => match i.val with | 0 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | _ => 0
    | 2 => fun i => match i.val with | 3 => 0 | 0 => 1 | 1 => 2 | 4 => 3 | 5 => 4 | _ => 0
    | 3 => fun i => match i.val with | 2 => 0 | 0 => 1 | 1 => 2 | 4 => 3 | 5 => 4 | _ => 0
    | 4 => fun i => match i.val with | 5 => 0 | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | _ => 0
    | _ => fun i => match i.val with | 4 => 0 | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | _ => 0
  let flip : Fin 6 → Bool := fun i => ε && (proj i == 0)
  let T5 : Formula (Fin 5) := T'.mapVars proj flip
  have hT5 : T5.eval = m5 := by
    funext env
    simp only [T5, eval_mapVars, hT', fnRestrict, maj3_comp_xor2_eval_eq, m5]
    fin_cases v <;> cases ε <;>
      simp only [applyAssign, singleAssign, proj, flip, Fin.reduceEq, ↓reduceIte,
        Option.getD_some, Option.getD_none, fin_val_0, fin_val_1, fin_val_2, fin_val_3, fin_val_4, fin_val_5,
        Bool.false_and, Bool.true_and, Bool.false_eq_true,
        show ((0 : Fin 5) == 0) = true by decide, show ((1 : Fin 5) == 0) = false by decide,
        show ((2 : Fin 5) == 0) = false by decide, show ((3 : Fin 5) == 0) = false by decide,
        show ((4 : Fin 5) == 0) = false by decide]
    all_goals
      cases env 0 <;> cases (env 1 != env 2) <;> cases (env 3 != env 4) <;> rfl
  have h14 := formulaSize_le T5 hT5
  rw [m5_formula_size, size_mapVars] at h14
  exact ⟨T', hres, h14⟩


theorem maj3_comp_xor2_formula_size : formulaSize (comp maj3 xor2) = 20 := by
  apply formulaSize_eq_of _ _ (hasFormula_fin (by omega) (comp maj3 xor2))
  · have hup := formulaSize_comp_le (hasFormula_fin (by omega) maj3) (hasFormula_fin (by omega) xor2)
    rw [maj3_formula_size, xor2_formula_size] at hup
    exact hup
  · intro T0 hT0
    exact Classical.byContradiction fun hlt => by
      obtain ⟨T, hT, hmin⟩ := exists_min_formula (hasFormula_fin (by omega) (comp maj3 xor2))
      have hle0 := formulaSize_le T0 hT0
      have hle19 : T.size ≤ 19 := by omega
      obtain ⟨T0', hres0, h14_0⟩ := maj3_comp_xor2_restrict_ge14 T hT 0 false
      have hge14 : 14 ≤ T.size := Nat.le_trans h14_0 (size_restrict_le _ T T0' hres0)
      have hge2 : 2 ≤ T.size := by omega
      have hsum := varCountSum_finRange T; simp [varCountSum, List.finRange] at hsum
      by_cases h18 : T.size ≤ 18
      ·
        have hex3 : ∃ v : Fin 6, 3 ≤ T.varCount v := Classical.byContradiction fun hnot => by
          have hall : ∀ v : Fin 6, T.varCount v ≤ 2 := fun v => Classical.byContradiction fun h => hnot ⟨v, by omega⟩
          have := hall 0; have := hall 1; have := hall 2; have := hall 3; have := hall 4; have := hall 5; omega
        rcases hex3 with ⟨v, hv3⟩
        have hpart := absorbVal_partition_length hge2 v
        have hex : ∃ ε : Bool, 2 ≤ ((T.leavesOf v).filter (fun p => T.absorbVal p == some ε)).length := by
          by_cases h0 : 2 ≤ ((T.leavesOf v).filter (fun p => T.absorbVal p == some false)).length
          · exact ⟨false, h0⟩
          · exact ⟨true, by omega⟩
        rcases hex with ⟨ε, hmaj2⟩
        obtain ⟨T', hres, h14⟩ := maj3_comp_xor2_restrict_ge14 T hT v ε
        have hb := lemma1_restrict_size_le_of_val maj3_comp_xor2_not_const hT hmin hge2 v ε hres
        have hs := sibSum_ge_len hge2 ((T.leavesOf v).filter (fun p => T.absorbVal p == some ε))
          (fun p hp => (List.mem_filter.mp (List.mem_filter.mp hp).1).1)
        have := Nat.le_trans (Nat.add_le_add_left hs (T'.size + T.varCount v)) hb; omega
      ·
        have hex4 : ∃ v : Fin 6, 4 ≤ T.varCount v := Classical.byContradiction fun hnot => by
          have hall : ∀ v : Fin 6, T.varCount v ≤ 3 := fun v => Classical.byContradiction fun h => hnot ⟨v, by omega⟩
          have := hall 0; have := hall 1; have := hall 2; have := hall 3; have := hall 4; have := hall 5; omega
        rcases hex4 with ⟨v, hv4⟩
        have hpart := absorbVal_partition_length hge2 v
        have hex : ∃ ε : Bool, 2 ≤ ((T.leavesOf v).filter (fun p => T.absorbVal p == some ε)).length := by
          by_cases h0 : 2 ≤ ((T.leavesOf v).filter (fun p => T.absorbVal p == some false)).length
          · exact ⟨false, h0⟩
          · exact ⟨true, by omega⟩
        rcases hex with ⟨ε, hmaj2⟩
        obtain ⟨T', hres, h14⟩ := maj3_comp_xor2_restrict_ge14 T hT v ε
        have hb := lemma1_restrict_size_le_of_val maj3_comp_xor2_not_const hT hmin hge2 v ε hres
        have hs := sibSum_ge_len hge2 ((T.leavesOf v).filter (fun p => T.absorbVal p == some ε))
          (fun p hp => (List.mem_filter.mp (List.mem_filter.mp hp).1).1)
        have := Nat.le_trans (Nat.add_le_add_left hs (T'.size + T.varCount v)) hb; omega




theorem H6m_exact_size {m : Nat} (hm : 0 < m)
    (h : (Fin m → Bool) → Bool) (hdep : DependsOnAll h) (hh : formulaSize h = m) :
    formulaSize (comp (comp maj3 xor2) h) = 20 * m := by
  have heq := comp_readOnce_formula_size (n := 6) (m := m) (by omega) hm
    (comp maj3 xor2) maj3_comp_xor2_not_const h hdep hh
  rw [heq, maj3_comp_xor2_formula_size]
  exact Nat.mul_comm m 20


theorem maj3_comp_ip4_formula_size : formulaSize (comp maj3 ip4) = 40 := by
  have hand_dep : DependsOnAll and2 := by
    intro i; fin_cases i
    · exact ⟨fun j => decide (j = 1), by decide⟩
    · exact ⟨fun j => decide (j = 0), by decide⟩
  have h40 := H6m_exact_size (m := 2) (by omega) and2 hand_dep and2_formula_size
  have heq : comp maj3 ip4 = comp (comp maj3 xor2) and2 := by
    funext env; rfl
  rw [heq, h40]



theorem maj3_comp_ip4_formula_depth : formulaDepth (comp maj3 ip4) = 6 := by
  apply Nat.le_antisymm
  · have hd_maj3 : formulaDepth maj3 ≤ 3 :=
      formulaDepth_le maj3Formula eval_maj3Formula
    let Txor : Formula (Fin 2) :=
      .node .and (.node .or (.lit 0 true) (.lit 1 true)) (.node .or (.lit 0 false) (.lit 1 false))
    have hd_xor2 : formulaDepth xor2 ≤ 2 :=
      formulaDepth_le Txor (funext fun env => by
        simp only [Txor, Formula.eval, GateOp.eval, evalLit, xor2]
        cases env 0 <;> cases env 1 <;> rfl)
    let Tand : Formula (Fin 2) := .node .and (.lit 0 true) (.lit 1 true)
    have hd_and2 : formulaDepth and2 ≤ 1 :=
      formulaDepth_le Tand (funext fun env => by
        simp only [Tand, Formula.eval, GateOp.eval, evalLit, and2]
        cases env 0 <;> cases env 1 <;> rfl)
    have hd_ip4 : formulaDepth ip4 ≤ 3 := by
      have h := formulaDepth_comp_le (hasFormula_fin (by omega) xor2) (hasFormula_fin (by omega) and2)
      exact Nat.le_trans h (by omega)
    have h := formulaDepth_comp_le (hasFormula_fin (by omega) maj3) (hasFormula_fin (by omega) ip4)
    exact Nat.le_trans h (by omega)
  · obtain ⟨T, hT, hdT⟩ := exists_min_depth_formula (hasFormula_fin (by omega) (comp maj3 ip4))
    have h40 : 40 ≤ T.size := by rw [← maj3_comp_ip4_formula_size]; exact formulaSize_le T hT
    have hpow := size_le_two_pow_depth T
    rw [hdT] at hpow
    have hge6 : 6 ≤ formulaDepth (comp maj3 ip4) := Classical.byContradiction fun hlt => by
      have hle5 : formulaDepth (comp maj3 ip4) ≤ 5 := by omega
      have h2le : 2 ^ formulaDepth (comp maj3 ip4) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by omega) hle5
      omega
    exact hge6

end Maj3FormulaSize
