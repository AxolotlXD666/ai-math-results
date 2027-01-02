module

public import Maj3FormulaSize.Ladder

@[expose] public section

namespace Maj3FormulaSize

open Formula



theorem list_nodup_filter {α : Type} {l : List α} (h : l.Nodup) (p : α → Bool) :
    (l.filter p).Nodup :=
  h.filter p


theorem sibSum_ge_len {α : Type} {T : Formula α} (hge2 : 2 ≤ T.size) (ls : List Pos)
    (hsub : ∀ p ∈ ls, p ∈ T.leafPos) :
    ls.length ≤ (ls.map (fun p => match sibPos p with | some s => (T.subtreeLeaves s).length | none => 0)).sum := by
  induction ls with
  | nil => simp
  | cons a as ih =>
    have ha := hsub a (List.mem_cons_self ..)
    obtain ⟨pa, d, _, S, _, hpd, _, hsib, _⟩ := absorbVal_isSome_of_size_ge_two hge2 ha
    have hpos := S.size_pos
    have hih := ih (fun b hb => hsub b (List.mem_cons_of_mem a hb))
    simp only [List.length_cons, List.map_cons, List.sum_cons, hpd, sibPos_append, subtreeLeaves_length hsib]
    omega


theorem sibSum_ge_one {α : Type} {T : Formula α} (hge2 : 2 ≤ T.size) {ls : List Pos} {p : Pos}
    (hp_mem : p ∈ ls) (hp_leaf : p ∈ T.leafPos) :
    1 ≤ (ls.map (fun q => match sibPos q with | some s => (T.subtreeLeaves s).length | none => 0)).sum := by
  induction ls with
  | nil => cases hp_mem
  | cons a as ih =>
    rcases List.mem_cons.mp hp_mem with rfl | hm'
    · obtain ⟨pa, d, _, S, _, hpd, _, hsib, _⟩ := absorbVal_isSome_of_size_ge_two hge2 hp_leaf
      have hpos := S.size_pos
      simp only [List.map_cons, List.sum_cons, hpd, sibPos_append, subtreeLeaves_length hsib]
      omega
    · have := ih hm'; simp only [List.map_cons, List.sum_cons]; omega



theorem sib_prefix_of_shared_leaf {α : Type} {T' : Formula α}
    {qa w r : Pos} {d : Bool}
    (hq_leaf : qa ++ [d] ∈ T'.leafPos)
    (hr_sib : r ∈ T'.subtreeLeaves (qa ++ [!d]))
    (hr_w : r ∈ T'.subtreeLeaves w)
    (hq_not_w : qa ++ [d] ∉ T'.subtreeLeaves w) :
    qa ++ [!d] <+: w := by
  rw [mem_subtreeLeaves_iff] at hr_sib hr_w
  rcases prefix_comparable_of_common_desc hr_sib.2 hr_w.2 with h1 | h2
  · exact h1
  · by_cases heq : w = qa ++ [!d]
    · rw [heq]; exact ⟨[], by simp⟩
    · exfalso
      have hpar : w <+: qa := prefix_parent_of_strict_prefix h2 heq
      exact hq_not_w ((mem_subtreeLeaves_iff T' w (qa ++ [d])).mpr ⟨hq_leaf, prefix_trans hpar ⟨[d], rfl⟩⟩)


theorem exists_cherry_in_size_three {α : Type} (τ : Formula α) (hsz : τ.size = 3) :
    ∃ pa d v₁ pol₁ v₂ pol₂,
      τ.subAt (pa ++ [d]) = some (.lit v₁ pol₁) ∧
      τ.subAt (pa ++ [!d]) = some (.lit v₂ pol₂) := by
  cases τ with
  | lit _ _ => simp [size] at hsz
  | node op l r =>
    simp only [size] at hsz
    have hl := l.size_pos; have hr := r.size_pos
    by_cases hl2 : l.size = 2
    · cases l with
      | lit _ _ => simp [size] at hl2
      | node _ ll lr =>
        simp only [size] at hl2
        have hll := ll.size_pos; have hlr := lr.size_pos
        cases ll with
        | node _ a b => simp [size] at hl2; have := a.size_pos; have := b.size_pos; omega
        | lit v₁ pol₁ =>
          cases lr with
          | node _ a b => simp [size] at hl2; have := a.size_pos; have := b.size_pos; omega
          | lit v₂ pol₂ =>
            exact ⟨[false], false, v₁, pol₁, v₂, pol₂, by simp [subAt], by simp [subAt]⟩
    · have hr2 : r.size = 2 := by omega
      cases r with
      | lit _ _ => simp [size] at hr2
      | node _ rl rr =>
        simp only [size] at hr2
        have hrl := rl.size_pos; have hrr := rr.size_pos
        cases rl with
        | node _ a b => simp [size] at hr2; have := a.size_pos; have := b.size_pos; omega
        | lit v₁ pol₁ =>
          cases rr with
          | node _ a b => simp [size] at hr2; have := a.size_pos; have := b.size_pos; omega
          | lit v₂ pol₂ =>
            exact ⟨[true], false, v₁, pol₁, v₂, pol₂, by simp [subAt], by simp [subAt]⟩



theorem sib_not_surviving_of_assign_absorb {α : Type} {assign : α → Option Bool}
    {T T' : Formula α} (hres : T.restrict assign = .inr T')
    {p pa : Pos} {d : Bool} {v : α} {pol ε : Bool}
    (hsub : T.subAt p = some (.lit v pol)) (hpd : p = pa ++ [d])
    (habs : T.absorbVal p = some ε) (hval : assign v = some ε) :
    ∀ r ∈ T.subtreeLeaves (pa ++ [!d]), r ∉ survivingLeaves assign T T' := by
  obtain ⟨op, l, r0, hpa, hchild, _⟩ :=
    subAt_parent_of_leaf ((mem_leafPos_iff T p).mpr ⟨v, pol, hsub⟩) hpd
  have hop : T.parentOp p = some op := by simp [parentOp, hpd, splitLast_append, hpa]
  have hev := evalLit_absorbVal hsub hop habs
  have hpa_const : (Formula.node op l r0).restrict assign = .inl op.absorb := by
    rw [hpd] at hsub
    cases d
    · simp only [Bool.false_eq_true, ↓reduceIte] at hchild
      rw [hchild] at hsub; cases hsub
      simp only [restrict, hval, hev]
      cases r0.restrict assign <;> simp
    · simp only [↓reduceIte] at hchild
      rw [hchild] at hsub; cases hsub
      simp only [restrict, hval, hev]
      cases l.restrict assign <;> simp
  intro r hr
  rw [mem_subtreeLeaves_iff] at hr
  exact not_mem_surviving_of_const_ancestor assign hres hpa hpa_const
    (prefix_trans ⟨[!d], rfl⟩ hr.2)



theorem varCountSum_drop_two_of_deleted {α : Type} [DecidableEq α]
    {assign : α → Option Bool} {T T' : Formula α}
    (hres : T.restrict assign = .inr T')
    (Y : List α) (hY : Y.Nodup)
    {r₁ r₂ : Pos} {y₁ y₂ : α} (hne : r₁ ≠ r₂)
    (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y)
    (hr₁ : r₁ ∈ T.leavesOf y₁) (hr₂ : r₂ ∈ T.leavesOf y₂)
    (hdel₁ : r₁ ∉ survivingLeaves assign T T') (hdel₂ : r₂ ∉ survivingLeaves assign T T') :
    T'.varCountSum Y + 2 ≤ T.varCountSum Y := by
  let LY := Y.flatMap (fun y => T.leavesOf y)
  let LY' := Y.flatMap (fun y => T'.leavesOf y)
  have hLY_len : LY.length = T.varCountSum Y := by
    simp only [LY, varCountSum, List.length_flatMap, leavesOf_length]
  have hLY'_len : LY'.length = T'.varCountSum Y := by
    simp only [LY', varCountSum, List.length_flatMap, leavesOf_length]
  have hLY'_nd : LY'.Nodup := by
    refine list_nodup_flatMap hY (fun y _ => T'.leavesOf_nodup y) ?_
    intro x y _ _ hxy p hx hy
    rcases (mem_leavesOf_iff x T' p).mp hx with ⟨_, hsx⟩
    rcases (mem_leavesOf_iff y T' p).mp hy with ⟨_, hsy⟩
    rw [hsx] at hsy; cases hsy; exact hxy rfl
  let survY := LY'.filterMap (origPos assign T)
  have hsurvY_len : survY.length = LY'.length := by
    have aux : ∀ qs : List Pos, (∀ q ∈ qs, (origPos assign T q).isSome) →
        (qs.filterMap (origPos assign T)).length = qs.length := by
      intro qs hall; induction qs with
      | nil => rfl
      | cons a as ih =>
        have hs := hall a (List.mem_cons_self ..)
        cases ho : origPos assign T a with
        | none => simp [ho] at hs
        | some _ => simp [ho, ih (fun b hb => hall b (List.mem_cons_of_mem a hb))]
    refine aux LY' (fun q hq => ?_)
    rcases List.mem_flatMap.mp hq with ⟨y, _, hqy⟩
    rcases origPos_leaf assign hres (List.mem_filter.mp hqy).1 with ⟨_, _, _, hor, _, _, _, _⟩
    simp [hor]
  have hsurvY_nd : survY.Nodup := by
    have aux : ∀ qs : List Pos, qs.Nodup → (qs.filterMap (origPos assign T)).Nodup := by
      intro qs hqnd; induction qs with
      | nil => exact List.nodup_nil
      | cons a as ih =>
        rcases List.nodup_cons.mp hqnd with ⟨ha, hqnd'⟩
        cases ho : origPos assign T a with
        | none => simp [ho, ih hqnd']
        | some u =>
          simp only [List.filterMap_cons, ho, List.nodup_cons]
          refine ⟨?_, ih hqnd'⟩
          intro hm; rcases List.mem_filterMap.mp hm with ⟨b, hb, hob⟩
          exact ha ((origPos_inj assign T ho hob) ▸ hb)
    exact aux LY' hLY'_nd
  have hnd_all : (r₁ :: r₂ :: survY).Nodup := by
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, hsurvY_nd⟩
    · intro hm
      rcases List.mem_cons.mp hm with h12 | hm'
      · exact hne h12
      · rcases List.mem_filterMap.mp hm' with ⟨q, hq, hor⟩
        rcases List.mem_flatMap.mp hq with ⟨y, _, hqy⟩
        exact hdel₁ ((survivingLeaves_mem_iff assign hres r₁).mpr ⟨q, (List.mem_filter.mp hqy).1, hor⟩)
    · intro hm'
      rcases List.mem_filterMap.mp hm' with ⟨q, hq, hor⟩
      rcases List.mem_flatMap.mp hq with ⟨y, _, hqy⟩
      exact hdel₂ ((survivingLeaves_mem_iff assign hres r₂).mpr ⟨q, (List.mem_filter.mp hqy).1, hor⟩)
  have hsub : ∀ p ∈ r₁ :: r₂ :: survY, p ∈ LY := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp1
    · exact List.mem_flatMap.mpr ⟨y₁, hy₁, hr₁⟩
    · rcases List.mem_cons.mp hp1 with rfl | hp2
      · exact List.mem_flatMap.mpr ⟨y₂, hy₂, hr₂⟩
      · rcases List.mem_filterMap.mp hp2 with ⟨q, hq, hor⟩
        rcases List.mem_flatMap.mp hq with ⟨y, hy, hqy⟩
        rcases (mem_leavesOf_iff y T' q).mp hqy with ⟨pol, hsubq⟩
        rcases origPos_leaf assign hres ((mem_leafPos_iff T' q).mpr ⟨y, pol, hsubq⟩) with
          ⟨p', v', pol', hor', _, hsubq', hsubp', _⟩
        rw [hor] at hor'; cases hor'
        rw [hsubq] at hsubq'; cases hsubq'
        exact List.mem_flatMap.mpr ⟨y, hy, (mem_leavesOf_iff y T p).mpr ⟨pol, hsubp'⟩⟩
  have hle := list_length_le_of_subset_nodup hnd_all hsub
  simp only [List.length_cons, hsurvY_len, hLY'_len, hLY_len] at hle
  omega


theorem varCount_drop_one_of_deleted {α : Type} [DecidableEq α]
    {assign : α → Option Bool} {T T' : Formula α}
    (hres : T.restrict assign = .inr T')
    {z : α} {r : Pos} (hr : r ∈ T.leavesOf z) (hdel : r ∉ survivingLeaves assign T T') :
    T'.varCount z + 1 ≤ T.varCount z := by
  let survZ := (T'.leavesOf z).filterMap (origPos assign T)
  have hsurvZ_len : survZ.length = T'.varCount z := by
    rw [← leavesOf_length z T']
    have aux : ∀ qs : List Pos, (∀ q ∈ qs, (origPos assign T q).isSome) →
        (qs.filterMap (origPos assign T)).length = qs.length := by
      intro qs hall; induction qs with
      | nil => rfl
      | cons a as ih =>
        have hs := hall a (List.mem_cons_self ..)
        cases ho : origPos assign T a with
        | none => simp [ho] at hs
        | some _ => simp [ho, ih (fun b hb => hall b (List.mem_cons_of_mem a hb))]
    refine aux _ (fun q hq => ?_)
    rcases origPos_leaf assign hres (List.mem_filter.mp hq).1 with ⟨_, _, _, hor, _, _, _, _⟩
    simp [hor]
  have hnd : (r :: survZ).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hm; rcases List.mem_filterMap.mp hm with ⟨q, hq, hor⟩
      exact hdel ((survivingLeaves_mem_iff assign hres r).mpr ⟨q, (List.mem_filter.mp hq).1, hor⟩)
    · have aux : ∀ qs : List Pos, qs.Nodup → (qs.filterMap (origPos assign T)).Nodup := by
        intro qs hqnd; induction qs with
        | nil => exact List.nodup_nil
        | cons a as ih =>
          rcases List.nodup_cons.mp hqnd with ⟨ha, hqnd'⟩
          cases ho : origPos assign T a with
          | none => simp [ho, ih hqnd']
          | some u =>
            simp only [List.filterMap_cons, ho, List.nodup_cons]
            refine ⟨?_, ih hqnd'⟩
            intro hm; rcases List.mem_filterMap.mp hm with ⟨b, hb, hob⟩
            exact ha ((origPos_inj assign T ho hob) ▸ hb)
      exact aux _ (T'.leavesOf_nodup z)
  have hsub : ∀ p ∈ r :: survZ, p ∈ T.leavesOf z := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hr
    · rcases List.mem_filterMap.mp hp' with ⟨q, hq, hor⟩
      rcases (mem_leavesOf_iff z T' q).mp hq with ⟨pol, hsubq⟩
      rcases origPos_leaf assign hres ((mem_leafPos_iff T' q).mpr ⟨z, pol, hsubq⟩) with
        ⟨p', v', pol', hor', _, hsubq', hsubp', _⟩
      rw [hor] at hor'; cases hor'; rw [hsubq] at hsubq'; cases hsubq'
      exact (mem_leavesOf_iff z T p).mpr ⟨pol, hsubp'⟩
  have hle := list_length_le_of_subset_nodup hnd hsub
  rw [List.length_cons, hsurvZ_len, leavesOf_length] at hle
  exact hle


theorem tight_single_restrict_spec {α : Type} [DecidableEq α] {f : (α → Bool) → Bool}
    {T T' : Formula α} (hnc : ¬ IsConstant f) (hT : T.eval = f) (hmin : T.size = formulaSize f)
    (hge2 : 2 ≤ T.size) (v : α) (ε : Bool)
    (hres : T.restrict (singleAssign v ε) = .inr T')
    (htight : T'.size + T.varCount v + ((T.leavesOf v).filter (fun p => T.absorbVal p == some ε)).length = T.size) :
    let absL := (T.leavesOf v).filter (fun p => T.absorbVal p == some ε)
    let delSibs := absL.filterMap sibPos
    (∀ p ∈ absL, ∃ pa d w polw, p = pa ++ [d] ∧ T.subAt (pa ++ [!d]) = some (.lit w polw) ∧ w ≠ v) ∧
    (delSibs.length = absL.length) ∧
    ((T.leavesOf v ++ delSibs).Nodup) ∧
    (∀ r ∈ T.leavesOf v ++ delSibs, r ∉ survivingLeaves (singleAssign v ε) T T') ∧
    (∀ r ∈ T.leafPos, r ∉ T.leavesOf v ++ delSibs → r ∈ survivingLeaves (singleAssign v ε) T T') := by
  intro absL delSibs
  have hbound := lemma1_restrict_size_le_of_val hnc hT hmin hge2 v ε hres
  have hEach_ge1 : ∀ p ∈ (T.leavesOf v).filter (fun p => T.absorbVal p == some ε),
      1 ≤ match sibPos p with | some s => (T.subtreeLeaves s).length | none => 0 := by
    intro p hp
    have hpv : p ∈ T.leavesOf v := (List.mem_filter.mp hp).1
    rcases (mem_leavesOf_iff v T p).mp hpv with ⟨polp, hsubp⟩
    obtain ⟨pa, d, _, S, _, hpd, _, hsib, _⟩ :=
      absorbVal_isSome_of_size_ge_two hge2 ((mem_leafPos_iff T p).mpr ⟨v, polp, hsubp⟩)
    simp only [hpd, sibPos_append, subtreeLeaves_length hsib]
    exact S.size_pos
  have hEach_eq1 : ∀ p ∈ (T.leavesOf v).filter (fun p => T.absorbVal p == some ε),
      (match sibPos p with | some s => (T.subtreeLeaves s).length | none => 0) = 1 := by
    have hsum_ge : ∀ (ls : List Pos) (w : Pos → Nat), (∀ x ∈ ls, 1 ≤ w x) →
        ls.length ≤ (ls.map w).sum ∧ ((∃ x ∈ ls, 2 ≤ w x) → ls.length + 1 ≤ (ls.map w).sum) := by
      intro ls w h1; induction ls with
      | nil => simp
      | cons a as ih =>
        have ha := h1 a (List.mem_cons_self ..)
        have hih := ih (fun x hx => h1 x (List.mem_cons_of_mem a hx))
        refine ⟨by simp; omega, ?_⟩
        rintro ⟨x, hx, hx2⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · simp; omega
        · have := hih.2 ⟨x, hx', hx2⟩; simp; omega
    intro p hp
    have h1 := hEach_ge1 p hp
    by_cases h2 : 2 ≤ (match sibPos p with | some s => (T.subtreeLeaves s).length | none => 0)
    · exfalso
      have hgt := (hsum_ge ((T.leavesOf v).filter (fun p => T.absorbVal p == some ε)) _ hEach_ge1).2 ⟨p, hp, h2⟩
      have hle' : T'.size + T.varCount v + (((T.leavesOf v).filter (fun p => T.absorbVal p == some ε)).length + 1) ≤ T.size :=
        Nat.le_trans (Nat.add_le_add_left hgt (T'.size + T.varCount v)) hbound
      omega
    · omega
  have hsingle : ∀ p ∈ absL, ∃ pa d w polw, p = pa ++ [d] ∧ T.subAt (pa ++ [!d]) = some (.lit w polw) ∧ w ≠ v := by
    intro p hp
    have hpv : p ∈ T.leavesOf v := (List.mem_filter.mp hp).1
    rcases (mem_leavesOf_iff v T p).mp hpv with ⟨polp, hsubp⟩
    obtain ⟨pa, d, _, S, _, hpd, _, hsib, _⟩ :=
      absorbVal_isSome_of_size_ge_two hge2 ((mem_leafPos_iff T p).mpr ⟨v, polp, hsubp⟩)
    have h1 := hEach_eq1 p hp
    rw [hpd, sibPos_append] at h1
    dsimp only at h1
    rw [subtreeLeaves_length hsib] at h1
    cases S with
    | node _ l r => simp only [size] at h1; have := l.size_pos; have := r.size_pos; omega
    | lit w polw =>
      have hwv : w ≠ v := by
        have hz := lemma1_sib_varCount_zero hnc hT hmin hpv hpd hsib
        intro h; subst h; simp [varCount] at hz
      exact ⟨pa, d, w, polw, hpd, hsib, hwv⟩
  have hdelSibs_len : delSibs.length = absL.length := by
    have aux : ∀ ls : List Pos, (∀ p ∈ ls, (sibPos p).isSome) → (ls.filterMap sibPos).length = ls.length := by
      intro ls hall; induction ls with
      | nil => rfl
      | cons a as ih =>
        have ha := hall a (List.mem_cons_self ..)
        cases hs : sibPos a with
        | none => simp [hs] at ha
        | some _ => simp [hs, ih (fun b hb => hall b (List.mem_cons_of_mem a hb))]
    refine aux absL (fun p hp => ?_)
    rcases hsingle p hp with ⟨pa, d, _, _, hpd, _, _⟩
    simp [hpd, sibPos_append]
  have habsL_nd : absL.Nodup := list_nodup_filter (T.leavesOf_nodup v) _
  have hdelSibs_nd : delSibs.Nodup := by
    have aux : ∀ ls : List Pos, ls.Nodup → (ls.filterMap sibPos).Nodup := by
      intro ls hnd; induction ls with
      | nil => exact List.nodup_nil
      | cons a as ih =>
        rcases List.nodup_cons.mp hnd with ⟨ha, hnd'⟩
        cases hs : sibPos a with
        | none => simp [hs, ih hnd']
        | some s =>
          simp only [List.filterMap_cons, hs, List.nodup_cons]
          refine ⟨?_, ih hnd'⟩
          intro hm; rcases List.mem_filterMap.mp hm with ⟨b, hb, hsb⟩
          exact ha ((sibPos_inj hs hsb) ▸ hb)
    exact aux absL habsL_nd
  have hnd_all : (T.leavesOf v ++ delSibs).Nodup := by
    refine list_nodup_append (T.leavesOf_nodup v) hdelSibs_nd ?_
    intro r hrv hrds
    rcases List.mem_filterMap.mp hrds with ⟨p, hp, hsp⟩
    rcases hsingle p hp with ⟨pa, d, w, polw, hpd, hsib, hwv⟩
    rw [hpd, sibPos_append] at hsp; cases hsp
    rcases (mem_leavesOf_iff v T _).mp hrv with ⟨_, hsubv⟩
    rw [hsib] at hsubv; cases hsubv; exact hwv rfl
  have hsub_leaf : ∀ r ∈ T.leavesOf v ++ delSibs, r ∈ T.leafPos := by
    intro r hr
    rcases List.mem_append.mp hr with hrv | hrds
    · exact (List.mem_filter.mp hrv).1
    · rcases List.mem_filterMap.mp hrds with ⟨p, hp, hsp⟩
      rcases hsingle p hp with ⟨pa, d, w, polw, hpd, hsib, _⟩
      rw [hpd, sibPos_append] at hsp; cases hsp
      exact (mem_leafPos_iff T _).mpr ⟨w, polw, hsib⟩
  have hnot_surv : ∀ r ∈ T.leavesOf v ++ delSibs, r ∉ survivingLeaves (singleAssign v ε) T T' := by
    intro r hr
    rcases List.mem_append.mp hr with hrv | hrds
    · rcases (mem_leavesOf_iff v T r).mp hrv with ⟨pol, hsub⟩
      exact not_mem_surviving_of_assigned (singleAssign v ε) hres hsub (b := ε) (by simp [singleAssign])
    · rcases List.mem_filterMap.mp hrds with ⟨p, hp, hsp⟩
      have hpv : p ∈ T.leavesOf v := (List.mem_filter.mp hp).1
      have habs : T.absorbVal p = some ε := by
        have hbeq := (List.mem_filter.mp hp).2; simp at hbeq; exact hbeq
      rcases (mem_leavesOf_iff v T p).mp hpv with ⟨polp, hsubp⟩
      rcases hsingle p hp with ⟨pa, d, w, polw, hpd, hsib, _⟩
      rw [hpd, sibPos_append] at hsp; cases hsp
      exact sib_not_surviving_of_assign_absorb hres hsubp hpd habs (by simp [singleAssign])
        (pa ++ [!d]) ((mem_subtreeLeaves_iff T _ _).mpr ⟨(mem_leafPos_iff T _).mpr ⟨w, polw, hsib⟩, ⟨[], by simp⟩⟩)
  have hlen_eq : T'.size + (T.leavesOf v ++ delSibs).length = T.size := by
    rw [List.length_append, leavesOf_length, hdelSibs_len]
    dsimp only [absL]; rw [← Nat.add_assoc]; exact htight
  have hsurv_rest := mem_surviving_of_tight_deleted (singleAssign v ε) hres hnd_all hsub_leaf hnot_surv hlen_eq
  exact ⟨hsingle, hdelSibs_len, hnd_all, hnot_surv, hsurv_rest⟩


theorem exists_two_same_absorb {α : Type} {T : Formula α} {L : List Pos}
    (hnd : L.Nodup) (hlen : 3 ≤ L.length)
    (hsome : ∀ p ∈ L, (T.absorbVal p).isSome) :
    ∃ ε : Bool, ∃ p₁ ∈ L, ∃ p₂ ∈ L, p₁ ≠ p₂ ∧
      T.absorbVal p₁ = some ε ∧ T.absorbVal p₂ = some ε := by
  let L0 := L.filter (fun p => T.absorbVal p == some false)
  let L1 := L.filter (fun p => T.absorbVal p == some true)
  have hpart : L0.length + L1.length = L.length := by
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
    exact aux L hsome
  have extractTwo : ∀ (ε : Bool) (M : List Pos), M = L.filter (fun p => T.absorbVal p == some ε) →
      2 ≤ M.length →
      ∃ p₁ ∈ L, ∃ p₂ ∈ L, p₁ ≠ p₂ ∧ T.absorbVal p₁ = some ε ∧ T.absorbVal p₂ = some ε := by
    intro ε M hM h2
    have hMnd : M.Nodup := hM ▸ list_nodup_filter hnd _
    cases hMc : M with
    | nil => simp [hMc] at h2
    | cons a rest =>
      cases rest with
      | nil => simp [hMc] at h2
      | cons b _ =>
        rw [hMc] at hMnd
        have hab : a ≠ b := by
          rcases List.nodup_cons.mp hMnd with ⟨hnot, _⟩
          intro h; exact hnot (by simp [h])
        have ha : a ∈ L.filter (fun p => T.absorbVal p == some ε) := by rw [← hM, hMc]; simp
        have hb : b ∈ L.filter (fun p => T.absorbVal p == some ε) := by rw [← hM, hMc]; simp
        exact ⟨a, (List.mem_filter.mp ha).1, b, (List.mem_filter.mp hb).1, hab,
          by have := (List.mem_filter.mp ha).2; simp at this; exact this,
          by have := (List.mem_filter.mp hb).2; simp at this; exact this⟩
  by_cases h0 : 2 ≤ L0.length
  · exact ⟨false, extractTwo false L0 rfl h0⟩
  · exact ⟨true, extractTwo true L1 rfl (by omega)⟩


theorem exists_maj_absorb_of_count3 {α : Type} [DecidableEq α] {T : Formula α}
    (hge2 : 2 ≤ T.size) (v : α) (hc3 : T.varCount v = 3) :
    ∃ ε : Bool, 2 ≤ ((T.leavesOf v).filter (fun p => T.absorbVal p == some ε)).length := by
  have hpart : ((T.leavesOf v).filter (fun p => T.absorbVal p == some false)).length +
               ((T.leavesOf v).filter (fun p => T.absorbVal p == some true)).length = 3 := by
    have aux : ∀ ls : List Pos, (∀ p ∈ ls, (T.absorbVal p).isSome) →
        (ls.filter (fun p => T.absorbVal p == some false)).length +
        (ls.filter (fun p => T.absorbVal p == some true)).length = ls.length := by
      intro ls hs; induction ls with
      | nil => simp
      | cons a as ih =>
        have ha := hs a (List.mem_cons_self ..); have hih := ih (fun b hb => hs b (List.mem_cons_of_mem a hb))
        cases hv : T.absorbVal a with | none => simp [hv] at ha | some b => cases b <;> simp [hv] <;> omega
    have := aux (T.leavesOf v) (fun p hp => by
      rcases (mem_leavesOf_iff v T p).mp hp with ⟨pol, hs⟩
      obtain ⟨_, _, _, _, ε, _, _, _, habs⟩ := absorbVal_isSome_of_size_ge_two hge2 ((mem_leafPos_iff T p).mpr ⟨v, pol, hs⟩)
      simp [habs])
    rw [leavesOf_length, hc3] at this; exact this
  by_cases h0 : 2 ≤ ((T.leavesOf v).filter (fun p => T.absorbVal p == some false)).length
  · exact ⟨false, h0⟩
  · exact ⟨true, by omega⟩



theorem k7_not_const : ¬ IsConstant k7 := by
  rintro ⟨b, hb⟩
  have h0 := hb (fin7Env false false false false false false false)
  have h1 := hb (fin7Env true true true true true true true)
  simp [k7, maj3Val, fin7Env] at h0 h1; simp_all

def k7SwapBlocks : Fin 7 → Fin 7 :=
  fun i => match i.val with | 0 => 0 | 1 => 4 | 2 => 5 | 3 => 6 | 4 => 1 | 5 => 2 | _ => 3

theorem k7_swap_blocks_eval (T : Formula (Fin 7)) (hT : T.eval = k7) :
    (T.mapVars k7SwapBlocks (fun _ => false)).eval = k7 := funext fun env => by
  simp only [eval_mapVars, hT, k7, Bool.false_eq_true, ↓reduceIte, k7SwapBlocks]
  simp only [fin_val_0, fin_val_1, fin_val_2, fin_val_3, fin_val_4, fin_val_5]
  exact maj3Val_sym23 (env 0) _ _

def swapFin7 (i j : Fin 7) : Fin 7 → Fin 7 :=
  fun k => if k = i then j else if k = j then i else k

theorem k7_swap_in_Y_eval {i j : Fin 7} (hi : i = 1 ∨ i = 2 ∨ i = 3) (hj : j = 1 ∨ j = 2 ∨ j = 3)
    (T : Formula (Fin 7)) (hT : T.eval = k7) :
    (T.mapVars (swapFin7 i j) (fun _ => false)).eval = k7 := funext fun env => by
  simp only [eval_mapVars, hT, k7, Bool.false_eq_true, ↓reduceIte, swapFin7]
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    simp [maj3Val] <;>
    (cases env 0 <;> cases env 1 <;> cases env 2 <;> cases env 3 <;>
     cases maj3Val (env 4) (env 5) (env 6) <;> rfl)

theorem k7_swap_in_Z_eval {i j : Fin 7} (hi : i = 4 ∨ i = 5 ∨ i = 6) (hj : j = 4 ∨ j = 5 ∨ j = 6)
    (T : Formula (Fin 7)) (hT : T.eval = k7) :
    (T.mapVars (swapFin7 i j) (fun _ => false)).eval = k7 := funext fun env => by
  simp only [eval_mapVars, hT, k7, Bool.false_eq_true, ↓reduceIte, swapFin7]
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    simp [maj3Val] <;>
    (cases env 0 <;> cases maj3Val (env 1) (env 2) (env 3) <;>
     cases env 4 <;> cases env 5 <;> cases env 6 <;> rfl)

theorem varCount_mapVars_swapFin7 (i j : Fin 7) (T : Formula (Fin 7)) :
    (T.mapVars (swapFin7 i j) (fun _ => false)).varCount j = T.varCount i := by
  induction T with
  | lit v pol =>
    simp only [mapVars, varCount, swapFin7]
    by_cases hvi : v = i
    · subst hvi; simp
    · by_cases hvj : v = j
      · subst hvj; simp [hvi, Ne.symm hvi]
      · simp [hvi, hvj]
  | node _ l r ihl ihr => simp [mapVars, varCount, ihl, ihr]


theorem k7_single_a_lower (T : Formula (Fin 7)) (hT : T.eval = k7) (hc0 : T.varCount 0 = 1) :
    21 ≤ T.size := by
  have h := corollary3_1_single_slot (w := (0 : Fin 7)) T hT hc0
    [1, 2, 3] [4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) 5 5
    ⟨fin7Env false true true false false false false, by decide, by decide⟩
    (fun Tα hαD hαZ => by
      have hge := maj3_varCountSum_ge Tα rfl 1 2 3 (by decide) (by decide) (by decide)
        (fun v => if v = 0 ∨ 4 ≤ v.val then some false else none)
        (fun v hv => by fin_cases v <;> simp_all)
        (fun env => by
          cases hm : maj3 env
          · exact hαZ _ (by simp only [k7, applyAssign, updateEnv]; simp [maj3Val]; simpa [maj3, maj3Val] using hm)
          · exact hαD _ (by simp only [k7, applyAssign, updateEnv]; simp [maj3Val])
                        (by simp only [k7, applyAssign, updateEnv]; simp [maj3Val]; simpa [maj3, maj3Val] using hm))
      simp [varCountSum]; omega)
    (fun Tα hαD hαZ => by
      have hge := maj3_varCountSum_ge Tα rfl 4 5 6 (by decide) (by decide) (by decide)
        (fun v => if v.val < 4 then some false else none)
        (fun v hv => by fin_cases v <;> simp_all)
        (fun env => by
          cases hm : maj3 env
          · exact hαZ _ (by simp only [k7, applyAssign, updateEnv]; simp [maj3Val]; simpa [maj3, maj3Val] using hm)
          · exact hαD _ (by simp only [k7, applyAssign, updateEnv]; simp [maj3Val])
                        (by simp only [k7, applyAssign, updateEnv]; simp [maj3Val]; simpa [maj3, maj3Val] using hm))
      simp [varCountSum]; omega)
    (fun Tβ hβD hβO => by
      have hge := maj3_varCountSum_ge Tβ rfl 1 2 3 (by decide) (by decide) (by decide)
        (fun v => if v = 0 ∨ 4 ≤ v.val then some true else none)
        (fun v hv => by fin_cases v <;> simp_all)
        (fun env => by
          cases hm : maj3 env
          · exact hβD _ (by simp only [k7, applyAssign, updateEnv]; simp [maj3Val]; simpa [maj3, maj3Val] using hm)
                        (by simp only [k7, applyAssign, updateEnv]; simp [maj3Val])
          · exact hβO _ (by simp only [k7, applyAssign, updateEnv]; simp [maj3Val]; simpa [maj3, maj3Val] using hm))
      simp [varCountSum]; omega)
    (fun Tβ hβD hβO => by
      have hge := maj3_varCountSum_ge Tβ rfl 4 5 6 (by decide) (by decide) (by decide)
        (fun v => if v.val < 4 then some true else none)
        (fun v hv => by fin_cases v <;> simp_all)
        (fun env => by
          cases hm : maj3 env
          · exact hβD _ (by simp only [k7, applyAssign, updateEnv]; simp [maj3Val]; simpa [maj3, maj3Val] using hm)
                        (by simp only [k7, applyAssign, updateEnv]; simp [maj3Val])
          · exact hβO _ (by simp only [k7, applyAssign, updateEnv]; simp [maj3Val]; simpa [maj3, maj3Val] using hm))
      simp [varCountSum]; omega)
    ⟨fin7Env false true true false false false false, fin7Env false false false false false false false,
      ⟨by decide, by decide⟩, by decide⟩
    ⟨fin7Env false true true false false false false, fin7Env false true true true true true true,
      ⟨by decide, by decide⟩, by decide⟩
  omega


theorem k7_single_y1_lower (T : Formula (Fin 7)) (hT : T.eval = k7) (hc1 : T.varCount 1 = 1) :
    17 ≤ T.size ∧ 10 ≤ T.varCount 4 + T.varCount 5 + T.varCount 6 := by
  have hinc : ∃ env0, T.eval (updateEnv env0 1 false) = false ∧ T.eval (updateEnv env0 1 true) = true := by
    rw [hT]; exact ⟨fin7Env false false true false true true false, by decide, by decide⟩
  obtain ⟨andLs, orLs, hsz, hvc, _, _, hD, hZ1, hO0⟩ := lemma3_single_leaf_decomp 1 T hc1 hinc
  have hα_nc : ¬ IsConstant (fun env => andLs.all (fun S => S.eval env)) := by
    rintro ⟨b, hb⟩
    have h1 := (hD (fin7Env false false true false true true false) (by rw [hT]; decide) (by rw [hT]; decide)).1
    have h2 := hZ1 (fin7Env false false true false false false false) (by rw [hT]; decide)
    rw [hb _] at h1; rw [hb _] at h2; simp_all
  have hβ_nc : ¬ IsConstant (fun env => orLs.any (fun S => S.eval env)) := by
    rintro ⟨b, hb⟩
    have h1 := (hD (fin7Env false false true false true true false) (by rw [hT]; decide) (by rw [hT]; decide)).2
    have h2 := hO0 (fin7Env true false true false true true false) (by rw [hT]; decide)
    rw [hb _] at h1; rw [hb _] at h2; simp_all
  obtain ⟨Tα, hTα, hszα, hvcα⟩ := exists_fold_of_not_const_all andLs hα_nc
  obtain ⟨Tβ, hTβ, hszβ, hvcβ⟩ := exists_fold_of_not_const_any orLs hβ_nc
  have hα0 : 1 ≤ Tα.varCount 0 := varCount_pos_of_dependsOn (i := 0) ⟨fin7Env false false true false false false false, by
    have h0 : Tα.eval (updateEnv (fin7Env false false true false false false false) 0 false) = false := by
      rw [hTα]; exact hZ1 _ (by rw [hT]; decide)
    have h1 : Tα.eval (updateEnv (fin7Env false false true false false false false) 0 true) = true := by
      rw [hTα]; exact (hD _ (by rw [hT]; decide) (by rw [hT]; decide)).1
    rw [h0, h1]; decide⟩ Tα rfl
  have hα2 : 1 ≤ Tα.varCount 2 := varCount_pos_of_dependsOn (i := 2) ⟨fin7Env true false false false false false false, by
    have h0 : Tα.eval (updateEnv (fin7Env true false false false false false false) 2 false) = false := by
      rw [hTα]; exact hZ1 _ (by rw [hT]; decide)
    have h1 : Tα.eval (updateEnv (fin7Env true false false false false false false) 2 true) = true := by
      rw [hTα]; exact (hD _ (by rw [hT]; decide) (by rw [hT]; decide)).1
    rw [h0, h1]; decide⟩ Tα rfl
  have hα3 : 1 ≤ Tα.varCount 3 := varCount_pos_of_dependsOn (i := 3) ⟨fin7Env true false false false false false false, by
    have h0 : Tα.eval (updateEnv (fin7Env true false false false false false false) 3 false) = false := by
      rw [hTα]; exact hZ1 _ (by rw [hT]; decide)
    have h1 : Tα.eval (updateEnv (fin7Env true false false false false false false) 3 true) = true := by
      rw [hTα]; exact (hD _ (by rw [hT]; decide) (by rw [hT]; decide)).1
    rw [h0, h1]; decide⟩ Tα rfl
  have hαZ : 5 ≤ Tα.varCount 4 + Tα.varCount 5 + Tα.varCount 6 := by
    refine maj3_varCountSum_ge Tα rfl 4 5 6 (by decide) (by decide) (by decide)
      (fun v => if v = 2 then some true else if v.val < 4 then some false else none)
      (fun v hv => by fin_cases v <;> simp_all)
      (fun env => by
        cases hm : maj3 env
        · rw [hTα]; exact hZ1 _ (by rw [hT]; simp only [k7, applyAssign, updateEnv]; simp [maj3Val]; simpa [maj3, maj3Val] using hm)
        · rw [hTα]; exact (hD _ (by rw [hT]; simp only [k7, applyAssign, updateEnv]; simp [maj3Val])
                                (by rw [hT]; simp only [k7, applyAssign, updateEnv]; simp [maj3Val]; simpa [maj3, maj3Val] using hm)).1)
  have hβ0 : 1 ≤ Tβ.varCount 0 := varCount_pos_of_dependsOn (i := 0) ⟨fin7Env false false true false true true true, by
    have h0 : Tβ.eval (updateEnv (fin7Env false false true false true true true) 0 false) = false := by
      rw [hTβ]; exact (hD _ (by rw [hT]; decide) (by rw [hT]; decide)).2
    have h1 : Tβ.eval (updateEnv (fin7Env false false true false true true true) 0 true) = true := by
      rw [hTβ]; exact hO0 _ (by rw [hT]; decide)
    rw [h0, h1]; decide⟩ Tβ rfl
  have hβ2 : 1 ≤ Tβ.varCount 2 := varCount_pos_of_dependsOn (i := 2) ⟨fin7Env false false false true true true true, by
    have h0 : Tβ.eval (updateEnv (fin7Env false false false true true true true) 2 false) = false := by
      rw [hTβ]; exact (hD _ (by rw [hT]; decide) (by rw [hT]; decide)).2
    have h1 : Tβ.eval (updateEnv (fin7Env false false false true true true true) 2 true) = true := by
      rw [hTβ]; exact hO0 _ (by rw [hT]; decide)
    rw [h0, h1]; decide⟩ Tβ rfl
  have hβ3 : 1 ≤ Tβ.varCount 3 := varCount_pos_of_dependsOn (i := 3) ⟨fin7Env false false true false true true true, by
    have h0 : Tβ.eval (updateEnv (fin7Env false false true false true true true) 3 false) = false := by
      rw [hTβ]; exact (hD _ (by rw [hT]; decide) (by rw [hT]; decide)).2
    have h1 : Tβ.eval (updateEnv (fin7Env false false true false true true true) 3 true) = true := by
      rw [hTβ]; exact hO0 _ (by rw [hT]; decide)
    rw [h0, h1]; decide⟩ Tβ rfl
  have hβZ : 5 ≤ Tβ.varCount 4 + Tβ.varCount 5 + Tβ.varCount 6 := by
    refine maj3_varCountSum_ge Tβ rfl 4 5 6 (by decide) (by decide) (by decide)
      (fun v => if v = 0 ∨ v = 2 then some true else if v.val < 4 then some false else none)
      (fun v hv => by fin_cases v <;> simp_all)
      (fun env => by
        cases hm : maj3 env
        · rw [hTβ]; exact (hD _ (by rw [hT]; simp only [k7, applyAssign, updateEnv]; simp [maj3Val]; simpa [maj3, maj3Val] using hm)
                                (by rw [hT]; simp only [k7, applyAssign, updateEnv]; simp [maj3Val])).2
        · rw [hTβ]; exact hO0 _ (by rw [hT]; simp only [k7, applyAssign, updateEnv]; simp [maj3Val]; simpa [maj3, maj3Val] using hm))
  have hsumα := varCountSum_finRange Tα; simp [varCountSum, List.finRange] at hsumα
  have hsumβ := varCountSum_finRange Tβ; simp [varCountSum, List.finRange] at hsumβ
  have h4 := hvc 4 (by decide); have h5 := hvc 5 (by decide); have h6 := hvc 6 (by decide)
  rw [← hvcα 4, ← hvcβ 4] at h4
  rw [← hvcα 5, ← hvcβ 5] at h5
  rw [← hvcα 6, ← hvcβ 6] at h6
  omega

theorem k7_single_block_lower_Y (T : Formula (Fin 7)) (hT : T.eval = k7)
    {v : Fin 7} (hv : v = 1 ∨ v = 2 ∨ v = 3) (hc : T.varCount v = 1) :
    17 ≤ T.size ∧ 10 ≤ T.varCount 4 + T.varCount 5 + T.varCount 6 := by
  let T' := T.mapVars (swapFin7 v 1) (fun _ => false)
  have hT' : T'.eval = k7 := k7_swap_in_Y_eval hv (Or.inl rfl) T hT
  have hc1 : T'.varCount 1 = 1 := by rw [varCount_mapVars_swapFin7]; exact hc
  have hres := k7_single_y1_lower T' hT' hc1
  have hvcZ : ∀ z : Fin 7, z = 4 ∨ z = 5 ∨ z = 6 → T'.varCount z = T.varCount z := by
    intro z hz
    have aux : ∀ S : Formula (Fin 7), (S.mapVars (swapFin7 v 1) (fun _ => false)).varCount z = S.varCount z := by
      intro S; induction S with
      | lit u pol => rcases hv with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;> fin_cases u <;> rfl
      | node _ l r ihl ihr => simp [mapVars, varCount, ihl, ihr]
    exact aux T
  rw [hvcZ 4 (Or.inl rfl), hvcZ 5 (Or.inr (Or.inl rfl)), hvcZ 6 (Or.inr (Or.inr rfl))] at hres
  simpa [T'] using hres

theorem k7_single_block_lower_Z (T : Formula (Fin 7)) (hT : T.eval = k7)
    {v : Fin 7} (hv : v = 4 ∨ v = 5 ∨ v = 6) (hc : T.varCount v = 1) :
    17 ≤ T.size ∧ 10 ≤ T.varCount 1 + T.varCount 2 + T.varCount 3 := by
  let Tsw := T.mapVars k7SwapBlocks (fun _ => false)
  have hTsw : Tsw.eval = k7 := k7_swap_blocks_eval T hT
  have hvc_sw : ∀ a b : Fin 7, k7SwapBlocks a = b → Tsw.varCount b = T.varCount a := by
    intro a b hab
    have aux : ∀ S : Formula (Fin 7), (S.mapVars k7SwapBlocks (fun _ => false)).varCount b = S.varCount a := by
      intro S; induction S with
      | lit u pol => fin_cases a <;> fin_cases b <;> simp [k7SwapBlocks] at hab <;> fin_cases u <;> rfl
      | node _ l r ihl ihr => simp [mapVars, varCount, ihl, ihr]
    exact aux T
  rcases hv with rfl | rfl | rfl
  · have := k7_single_block_lower_Y Tsw hTsw (v := 1) (Or.inl rfl) (by rw [hvc_sw 4 1 rfl]; exact hc)
    rw [hvc_sw 1 4 rfl, hvc_sw 2 5 rfl, hvc_sw 3 6 rfl] at this; simpa [Tsw] using this
  · have := k7_single_block_lower_Y Tsw hTsw (v := 2) (Or.inr (Or.inl rfl)) (by rw [hvc_sw 5 2 rfl]; exact hc)
    rw [hvc_sw 1 4 rfl, hvc_sw 2 5 rfl, hvc_sw 3 6 rfl] at this; simpa [Tsw] using this
  · have := k7_single_block_lower_Y Tsw hTsw (v := 3) (Or.inr (Or.inr rfl)) (by rw [hvc_sw 6 3 rfl]; exact hc)
    rw [hvc_sw 1 4 rfl, hvc_sw 2 5 rfl, hvc_sw 3 6 rfl] at this; simpa [Tsw] using this

def k7RestrictProj (v : Fin 7) : Fin 7 → Fin 6 :=
  match v.val with
  | 1 => fun i => match i.val with | 0 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | _ => 5
  | 2 => fun i => match i.val with | 0 => 0 | 1 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | _ => 5
  | 3 => fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 4 => 3 | 5 => 4 | _ => 5
  | 4 => fun i => match i.val with | 0 => 0 | 5 => 1 | 6 => 2 | 1 => 3 | 2 => 4 | _ => 5
  | 5 => fun i => match i.val with | 0 => 0 | 4 => 1 | 6 => 2 | 1 => 3 | 2 => 4 | _ => 5
  | _ => fun i => match i.val with | 0 => 0 | 4 => 1 | 5 => 2 | 1 => 3 | 2 => 4 | _ => 5

theorem k7_restrict_var_to_j6 (T : Formula (Fin 7)) (hT : T.eval = k7)
    (v : Fin 7) (hv : v ≠ 0) (ε : Bool) :
    ∃ (T' : Formula (Fin 7)) (T6 : Formula (Fin 6)),
      T.restrict (singleAssign v ε) = .inr T' ∧
      T6 = T'.mapVars (k7RestrictProj v) (fun _ => false) ∧
      T6.eval = (if ε then fnDual j6 else j6) ∧
      T6.size = T'.size ∧
      T6.varCount 0 = T'.varCount 0 ∧
      (∀ w : Fin 7, w ≠ v → T6.varCount (k7RestrictProj v w) = T'.varCount w) := by
  have hnc : ¬ IsConstant (fnRestrict (singleAssign v ε) k7) := by
    rintro ⟨b, hb⟩
    have h0 := hb (fun _ => false); have h1 := hb (fun _ => true)
    fin_cases v
    · exact absurd rfl hv
    all_goals (cases ε <;> simp [fnRestrict, applyAssign, singleAssign, k7, maj3Val] at h0 h1 <;> simp_all)
  obtain ⟨T', hres, hT'⟩ := restrict_eq_inr_of_not_const (singleAssign v ε) T hT hnc
  refine ⟨T', T'.mapVars (k7RestrictProj v) (fun _ => false), hres, rfl, ?_, size_mapVars _ _ _, ?_, ?_⟩
  · funext env
    simp only [eval_mapVars, hT', fnRestrict, k7, Bool.false_eq_true, ↓reduceIte]
    fin_cases v
    · exact absurd rfl hv
    all_goals (cases ε <;>
      simp [k7RestrictProj, applyAssign, singleAssign, fnDual, j6, maj3Val] <;>
      (cases env 0 <;> cases env 1 <;> cases env 2 <;> cases env 3 <;> cases env 4 <;> cases env 5 <;> rfl))
  · have hv0 : T'.varCount v = 0 :=
      varCount_restrict_eq_zero_of_some (singleAssign v ε) v ε (by simp [singleAssign]) T T' hres
    have aux : ∀ S : Formula (Fin 7), S.varCount v = 0 →
        (S.mapVars (k7RestrictProj v) (fun _ => false)).varCount 0 = S.varCount 0 := by
      intro S; induction S with
      | lit u pol =>
        intro h0; fin_cases v
        · exact absurd rfl hv
        all_goals (fin_cases u <;> simp [mapVars, varCount, k7RestrictProj] at h0 ⊢)
      | node _ l r ihl ihr => intro h0; simp only [varCount] at h0; simp [mapVars, varCount, ihl (by omega), ihr (by omega)]
    exact aux T' hv0
  · intro w hw
    have hv0 : T'.varCount v = 0 :=
      varCount_restrict_eq_zero_of_some (singleAssign v ε) v ε (by simp [singleAssign]) T T' hres
    have aux : ∀ S : Formula (Fin 7), S.varCount v = 0 →
        (S.mapVars (k7RestrictProj v) (fun _ => false)).varCount (k7RestrictProj v w) = S.varCount w := by
      intro S; induction S with
      | lit u pol =>
        intro h0; fin_cases v
        · exact absurd rfl hv
        all_goals (fin_cases w <;> (try exact absurd rfl hw) <;> fin_cases u <;>
          simp [mapVars, varCount, k7RestrictProj] at h0 ⊢)
      | node _ l r ihl ihr => intro h0; simp only [varCount] at h0; simp [mapVars, varCount, ihl (by omega), ihr (by omega)]
    exact aux T' hv0

theorem k7_restrict_block_ge11 (v : Fin 7) (hv : v ≠ 0) (ε : Bool) :
    11 ≤ formulaSizeStar (fnRestrict (singleAssign v ε) k7) := by
  have hnc : ¬ IsConstant (fnRestrict (singleAssign v ε) k7) := by
    rintro ⟨b, hb⟩
    have h0 := hb (fun _ => false); have h1 := hb (fun _ => true)
    fin_cases v
    · exact absurd rfl hv
    all_goals (cases ε <;> simp [fnRestrict, applyAssign, singleAssign, k7, maj3Val] at h0 h1 <;> simp_all)
  rw [formulaSizeStar_eq_of_not_const hnc]
  rcases exists_min_formula (hasFormula_fin (by omega) (fnRestrict (singleAssign v ε) k7)) with ⟨S, hS, hSsz⟩
  rw [← hSsz]
  let S6 := S.mapVars (k7RestrictProj v) (fun _ => false)
  have hS6 : S6.eval = (if ε then fnDual j6 else j6) := funext fun env => by
    simp only [S6, eval_mapVars, hS, fnRestrict, k7, Bool.false_eq_true, ↓reduceIte]
    fin_cases v
    · exact absurd rfl hv
    all_goals (cases ε <;>
      simp [k7RestrictProj, applyAssign, singleAssign, fnDual, j6, maj3Val] <;>
      (cases env 0 <;> cases env 1 <;> cases env 2 <;> cases env 3 <;> cases env 4 <;> cases env 5 <;> rfl))
  have hle := formulaSize_le S6 hS6
  simp only [S6, size_mapVars] at hle
  cases ε
  · simp [j6_formula_size] at hle; exact hle
  · simp [j6d_formula_size] at hle; exact hle

theorem k7_sib_no_mate_of_two {T : Formula (Fin 7)} (hT : T.eval = k7)
    (hmin : T.size = formulaSize k7) (hle16 : T.size ≤ 16)
    {z₁ z₂ : Fin 7} (hz_same : ((z₁ = 4 ∨ z₁ = 5 ∨ z₁ = 6) ∧ (z₂ = 4 ∨ z₂ = 5 ∨ z₂ = 6)) ∨
                                ((z₁ = 1 ∨ z₁ = 2 ∨ z₁ = 3) ∧ (z₂ = 1 ∨ z₂ = 2 ∨ z₂ = 3)))
    (hne : z₁ ≠ z₂) (hc1 : T.varCount z₁ = 2) (hc2 : T.varCount z₂ = 2)
    {p pa r : Pos} {d : Bool} {S : Formula (Fin 7)}
    (hp : p ∈ T.leavesOf z₁) (hpd : p = pa ++ [d]) (_hsib : T.subAt (pa ++ [!d]) = some S)
    (hr : r ∈ T.subtreeLeaves (pa ++ [!d])) :
    r ∉ T.leavesOf z₂ := by
  intro hrz₂
  have hz₁0 : z₁ ≠ 0 := by rcases hz_same with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases h with rfl | rfl | rfl <;> decide
  have hge2 : 2 ≤ T.size := by have := varCount_le_size z₁ T; omega
  rcases (mem_leavesOf_iff z₁ T p).mp hp with ⟨polp, hsubp⟩
  obtain ⟨pa', d', _, _, ε, hpd', _, _, habs⟩ :=
    absorbVal_isSome_of_size_ge_two hge2 ((mem_leafPos_iff T p).mpr ⟨z₁, polp, hsubp⟩)
  rw [hpd] at hpd'
  have hsp := splitLast_append pa d; rw [hpd', splitLast_append] at hsp; cases hsp
  obtain ⟨T', T6, hres, _, hT6eval, hT6sz, _, hT6vc⟩ := k7_restrict_var_to_j6 T hT z₁ hz₁0 ε
  have hbound := lemma1_restrict_size_le_of_val k7_not_const hT hmin hge2 z₁ ε hres
  have hp_in : p ∈ (T.leavesOf z₁).filter (fun q => T.absorbVal q == some ε) :=
    List.mem_filter.mpr ⟨hp, by simp [habs]⟩
  have h1le := sibSum_ge_one hge2 hp_in ((mem_leafPos_iff T p).mpr ⟨z₁, polp, hsubp⟩)
  have hT'le13 : T'.size ≤ 13 := by
    have := Nat.le_trans (Nat.add_le_add_left h1le (T'.size + T.varCount z₁)) hbound; omega
  have hr_del := sib_not_surviving_of_assign_absorb hres hsubp hpd habs (by simp [singleAssign]) r hr
  have hdrop := varCount_drop_one_of_deleted hres hrz₂ hr_del
  have hT6_le13 : T6.size ≤ 13 := by omega
  have hT6_mate : T6.varCount (k7RestrictProj z₁ z₂) ≤ 1 := by rw [hT6vc z₂ hne.symm]; omega
  have hpq : k7RestrictProj z₁ z₂ = 1 ∨ k7RestrictProj z₁ z₂ = 2 := by
    rcases hz_same with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
      (try exact absurd rfl hne) <;> decide
  cases ε
  · simp only [Bool.false_eq_true, ↓reduceIte] at hT6eval
    have ⟨h1, h2⟩ := j6_pq_ge_two T6 hT6eval hT6_le13
    rcases hpq with h | h <;> rw [h] at hT6_mate <;> omega
  · simp only [↓reduceIte] at hT6eval
    have ⟨h1, h2⟩ := j6d_pq_ge_two T6 hT6eval hT6_le13
    rcases hpq with h | h <;> rw [h] at hT6_mate <;> omega

theorem k7_sib_no_a_of_two {T : Formula (Fin 7)} (hT : T.eval = k7)
    (hmin : T.size = formulaSize k7) (hle16 : T.size ≤ 16)
    (hc0 : T.varCount 0 = 2) {v : Fin 7} (hv : v ≠ 0) (hcv : T.varCount v = 2)
    {p pa r : Pos} {d : Bool} {S : Formula (Fin 7)}
    (hp : p ∈ T.leavesOf v) (hpd : p = pa ++ [d]) (_hsib : T.subAt (pa ++ [!d]) = some S)
    (hr : r ∈ T.subtreeLeaves (pa ++ [!d])) :
    r ∉ T.leavesOf 0 := by
  intro hr0
  have hge2 : 2 ≤ T.size := by have := varCount_le_size v T; omega
  rcases (mem_leavesOf_iff v T p).mp hp with ⟨polp, hsubp⟩
  obtain ⟨pa', d', _, _, ε, hpd', _, _, habs⟩ :=
    absorbVal_isSome_of_size_ge_two hge2 ((mem_leafPos_iff T p).mpr ⟨v, polp, hsubp⟩)
  rw [hpd] at hpd'
  have hsp := splitLast_append pa d; rw [hpd', splitLast_append] at hsp; cases hsp
  obtain ⟨T', T6, hres, _, hT6eval, hT6sz, hT6c0, _⟩ := k7_restrict_var_to_j6 T hT v hv ε
  have hbound := lemma1_restrict_size_le_of_val k7_not_const hT hmin hge2 v ε hres
  have hp_in : p ∈ (T.leavesOf v).filter (fun q => T.absorbVal q == some ε) :=
    List.mem_filter.mpr ⟨hp, by simp [habs]⟩
  have h1le := sibSum_ge_one hge2 hp_in ((mem_leafPos_iff T p).mpr ⟨v, polp, hsubp⟩)
  have hT'le13 : T'.size ≤ 13 := by
    have := Nat.le_trans (Nat.add_le_add_left h1le (T'.size + T.varCount v)) hbound; omega
  have hr_del := sib_not_surviving_of_assign_absorb hres hsubp hpd habs (by simp [singleAssign]) r hr
  have hdrop := varCount_drop_one_of_deleted hres hr0 hr_del
  cases ε
  · simp only [Bool.false_eq_true, ↓reduceIte] at hT6eval
    have hdep0 : 1 ≤ T6.varCount 0 :=
      varCount_pos_of_dependsOn (i := 0) ⟨fin6Env false false false true true false, by decide⟩ T6 hT6eval
    have h15 := j6_single_a_lower T6 hT6eval (by omega)
    omega
  · simp only [↓reduceIte] at hT6eval
    have hdep0 : 1 ≤ T6.varCount 0 :=
      varCount_pos_of_dependsOn (i := 0) ⟨fin6Env false true true false false false, by
        simp [fnDual, j6, maj3Val, fin6Env, updateEnv]⟩ T6 hT6eval
    have h15 := j6d_single_a_lower T6 hT6eval (by omega)
    omega

theorem k7_Z_sibs_no_Z {T : Formula (Fin 7)} (hT : T.eval = k7)
    (hmin : T.size = formulaSize k7) (hle16 : T.size ≤ 16)
    (hc4 : T.varCount 4 = 2) (hc5 : T.varCount 5 = 2) (hc6 : T.varCount 6 = 2) :
    ∀ p pa d S, p ∈ T.leafPos → p = pa ++ [d] →
      (∃ v, T.varAt p = some v ∧ (v == 4 || v == 5 || v == 6) = true) →
      T.subAt (pa ++ [!d]) = some S →
      ∀ r ∈ T.subtreeLeaves (pa ++ [!d]), ∀ w, T.varAt r = some w →
        (w == 4 || w == 5 || w == 6) = false := by
  intro p pa d S hp hpd ⟨v, hv, hvZ⟩ hsib r hr w hw
  rcases (mem_leafPos_iff T p).mp hp with ⟨vp, polp, hsubp⟩
  simp [varAt, hsubp] at hv; subst hv
  have hvp : p ∈ T.leavesOf vp := (mem_leavesOf_iff vp T p).mpr ⟨polp, hsubp⟩
  rcases (mem_subtreeLeaves_iff T _ r).mp hr with ⟨hrleaf, _⟩
  rcases (mem_leafPos_iff T r).mp hrleaf with ⟨wr, polr, hsubr⟩
  simp [varAt, hsubr] at hw; subst hw
  have hwr : r ∈ T.leavesOf wr := (mem_leavesOf_iff wr T r).mpr ⟨polr, hsubr⟩
  have hvpZ : vp = 4 ∨ vp = 5 ∨ vp = 6 := by fin_cases vp <;> simp at hvZ ⊢
  by_cases hwrZ : wr = 4 ∨ wr = 5 ∨ wr = 6
  · exfalso
    by_cases heq : vp = wr
    · subst heq
      have hz := lemma1_sib_varCount_zero k7_not_const hT hmin hvp hpd hsib
      rcases (mem_subtreeLeaves_iff T _ r).mp hr with ⟨_, ⟨t, rfl⟩⟩
      rw [subAt_append, hsib] at hsubr
      have hm : t ∈ S.leavesOf vp := (mem_leavesOf_iff vp S t).mpr ⟨polr, hsubr⟩
      have hpos := List.length_pos_of_mem hm
      rw [leavesOf_length, hz] at hpos; omega
    · have hc_vp : T.varCount vp = 2 := by rcases hvpZ with rfl | rfl | rfl <;> assumption
      have hc_wr : T.varCount wr = 2 := by rcases hwrZ with rfl | rfl | rfl <;> assumption
      exact k7_sib_no_mate_of_two hT hmin hle16 (Or.inl ⟨hvpZ, hwrZ⟩) heq hc_vp hc_wr hvp hpd hsib hr hwr
  · fin_cases wr <;> simp_all

theorem k7_sync_Z_contradiction {T : Formula (Fin 7)} (hT : T.eval = k7)
    (hY6 : T.varCount 1 + T.varCount 2 + T.varCount 3 = 6)
    {ε : Bool} {p₁ p₂ pa₁ pa₂ : Pos} {d₁ d₂ : Bool} {z₁ z₂ : Fin 7} {pol₁ pol₂ : Bool}
    (hz₁ : z₁ = 4 ∨ z₁ = 5 ∨ z₁ = 6) (hz₂ : z₂ = 4 ∨ z₂ = 5 ∨ z₂ = 6)
    (hsub₁ : T.subAt p₁ = some (.lit z₁ pol₁)) (hsub₂ : T.subAt p₂ = some (.lit z₂ pol₂))
    (hpd₁ : p₁ = pa₁ ++ [d₁]) (hpd₂ : p₂ = pa₂ ++ [d₂])
    (habs₁ : T.absorbVal p₁ = some ε) (habs₂ : T.absorbVal p₂ = some ε)
    (hin : Incomp (pa₁ ++ [!d₁]) (pa₂ ++ [!d₂]))
    {r₁ r₂ : Pos} {y₁ y₂ : Fin 7}
    (hy₁ : y₁ ∈ [(1 : Fin 7), 2, 3]) (hy₂ : y₂ ∈ [(1 : Fin 7), 2, 3])
    (hr₁sub : r₁ ∈ T.subtreeLeaves (pa₁ ++ [!d₁])) (hr₂sub : r₂ ∈ T.subtreeLeaves (pa₂ ++ [!d₂]))
    (hr₁ : r₁ ∈ T.leavesOf y₁) (hr₂ : r₂ ∈ T.leavesOf y₂) :
    False := by
  let assign : Fin 7 → Option Bool :=
    fun v => if v = 0 then some (!ε) else if 4 ≤ v.val then some ε else none
  have hnc : ¬ IsConstant (fnRestrict assign k7) := by
    rintro ⟨b, hb⟩
    have h0 := hb (fun _ => false); have h1 := hb (fun _ => true)
    cases ε <;> simp [fnRestrict, assign, applyAssign, k7, maj3Val] at h0 h1 <;> simp_all
  obtain ⟨T', hres, hT'⟩ := restrict_eq_inr_of_not_const assign T hT hnc
  have hY'5 : 5 ≤ T'.varCount 1 + T'.varCount 2 + T'.varCount 3 := by
    refine maj3_varCountSum_ge T' hT' 1 2 3 (by decide) (by decide) (by decide)
      assign (fun v hv => by fin_cases v <;> simp_all [assign])
      (fun env => by cases ε <;> simp [fnRestrict, assign, applyAssign, k7, maj3, maj3Val])
  have hdel₁ := sib_not_surviving_of_assign_absorb hres hsub₁ hpd₁ habs₁
    (by rcases hz₁ with rfl | rfl | rfl <;> simp [assign]) r₁ hr₁sub
  have hdel₂ := sib_not_surviving_of_assign_absorb hres hsub₂ hpd₂ habs₂
    (by rcases hz₂ with rfl | rfl | rfl <;> simp [assign]) r₂ hr₂sub
  have hrne : r₁ ≠ r₂ := fun h => subtreeLeaves_disjoint_of_incomp T hin r₂ (h ▸ hr₁sub) hr₂sub
  have hdrop := varCountSum_drop_two_of_deleted hres [(1 : Fin 7), 2, 3] (by decide)
    hrne hy₁ hy₂ hr₁ hr₂ hdel₁ hdel₂
  simp [varCountSum] at hdrop
  omega


theorem k7_no_le15 {T : Formula (Fin 7)} (hT : T.eval = k7)
    (hmin : T.size = formulaSize k7) (hle15 : T.size ≤ 15)
    (hc0_le3 : T.varCount 0 ≤ 3)
    (hc1 : T.varCount 1 = 2) (hc2 : T.varCount 2 = 2) (hc3 : T.varCount 3 = 2)
    (hc4 : T.varCount 4 = 2) (hc5 : T.varCount 5 = 2) (hc6 : T.varCount 6 = 2) :
    False := by
  have hge2 : 2 ≤ T.size := by have := varCount_le_size 1 T; omega
  have hY6 : T.varCount 1 + T.varCount 2 + T.varCount 3 = 6 := by omega
  have hnoZ := k7_Z_sibs_no_Z hT hmin (by omega) hc4 hc5 hc6
  let LZ := T.leavesOf 4 ++ T.leavesOf 5 ++ T.leavesOf 6
  have hLZ_nd : LZ.Nodup := by
    have h45 : (T.leavesOf 4 ++ T.leavesOf 5).Nodup :=
      list_nodup_append (T.leavesOf_nodup 4) (T.leavesOf_nodup 5) (fun p h4m h5m => by
        rcases (mem_leavesOf_iff 4 T p).mp h4m with ⟨_, hs4⟩; rcases (mem_leavesOf_iff 5 T p).mp h5m with ⟨_, hs5⟩; rw [hs4] at hs5; cases hs5)
    refine list_nodup_append h45 (T.leavesOf_nodup 6) (fun p h45m h6m => by
      rcases (mem_leavesOf_iff 6 T p).mp h6m with ⟨_, hs6⟩
      rcases List.mem_append.mp h45m with h4m | h5m
      · rcases (mem_leavesOf_iff 4 T p).mp h4m with ⟨_, hs4⟩; rw [hs4] at hs6; cases hs6
      · rcases (mem_leavesOf_iff 5 T p).mp h5m with ⟨_, hs5⟩; rw [hs5] at hs6; cases hs6)
  have hLZ_len : LZ.length = 6 := by simp [LZ, leavesOf_length, hc4, hc5, hc6]
  have hLZ_memZ : ∀ p ∈ LZ, ∃ v pol, (v = 4 ∨ v = 5 ∨ v = 6) ∧ T.subAt p = some (.lit v pol) := by
    intro p hp
    rcases List.mem_append.mp hp with h45 | h6m
    · rcases List.mem_append.mp h45 with h4m | h5m
      · rcases (mem_leavesOf_iff 4 T p).mp h4m with ⟨pol, hs⟩; exact ⟨4, pol, Or.inl rfl, hs⟩
      · rcases (mem_leavesOf_iff 5 T p).mp h5m with ⟨pol, hs⟩; exact ⟨5, pol, Or.inr (Or.inl rfl), hs⟩
    · rcases (mem_leavesOf_iff 6 T p).mp h6m with ⟨pol, hs⟩; exact ⟨6, pol, Or.inr (Or.inr rfl), hs⟩
  have hLZ_incomp : ∀ p₁ ∈ LZ, ∀ p₂ ∈ LZ, p₁ ≠ p₂ → ∀ pa₁ d₁ pa₂ d₂,
      p₁ = pa₁ ++ [d₁] → p₂ = pa₂ ++ [d₂] → Incomp (pa₁ ++ [!d₁]) (pa₂ ++ [!d₂]) := by
    intro p₁ hp₁ p₂ hp₂ hne pa₁ d₁ pa₂ d₂ hpd₁ hpd₂
    rcases hLZ_memZ p₁ hp₁ with ⟨v₁, pol₁, hv₁, hs₁⟩
    rcases hLZ_memZ p₂ hp₂ with ⟨v₂, pol₂, hv₂, hs₂⟩
    exact (lemma5_block_parents_incomp (fun v => v == 4 || v == 5 || v == 6) hnoZ
      ((mem_leafPos_iff T p₁).mpr ⟨v₁, pol₁, hs₁⟩) ((mem_leafPos_iff T p₂).mpr ⟨v₂, pol₂, hs₂⟩)
      hne hpd₁ hpd₂
      ⟨v₁, by simp [varAt, hs₁], by rcases hv₁ with rfl | rfl | rfl <;> rfl⟩
      ⟨v₂, by simp [varAt, hs₂], by rcases hv₂ with rfl | rfl | rfl <;> rfl⟩).2
  let has0 : Pos → Bool := fun p =>
    match sibPos p with | some s => (T.subtreeLeaves s).any (fun r => T.varAt r == some 0) | none => false
  let L_has0 := LZ.filter has0
  let L_no0 := LZ.filter (fun p => !has0 p)
  have hhas0_le : L_has0.length ≤ T.varCount 0 := by
    rw [← leavesOf_length 0 T]
    have hch : ∀ p, ∃ r : Pos, p ∈ L_has0 → ∃ s, sibPos p = some s ∧ r ∈ T.subtreeLeaves s ∧ r ∈ T.leavesOf 0 := by
      intro p; by_cases hp : p ∈ L_has0
      · have h1 := (List.mem_filter.mp hp).2; simp only [has0] at h1
        cases hs : sibPos p with
        | none => simp [hs] at h1
        | some s =>
          simp only [hs, List.any_eq_true] at h1
          rcases h1 with ⟨r, hr, hr0⟩; simp only [beq_iff_eq] at hr0
          rcases (mem_subtreeLeaves_iff T s r).mp hr with ⟨hrl, _⟩
          rcases (mem_leafPos_iff T r).mp hrl with ⟨vr, polr, hsubr⟩
          simp [varAt, hsubr] at hr0; subst hr0
          exact ⟨r, fun _ => ⟨s, rfl, hr, (mem_leavesOf_iff 0 T r).mpr ⟨polr, hsubr⟩⟩⟩
      · exact ⟨[], fun h => absurd h hp⟩
    let f : Pos → Pos := fun p => Classical.choose (hch p)
    refine list_length_le_of_inj (list_nodup_filter hLZ_nd _) f ?_
      (fun p hp => by rcases Classical.choose_spec (hch p) hp with ⟨_, _, _, h0⟩; exact h0)
    intro p₁ p₂ hp₁ hp₂ hfeq
    exact Classical.byContradiction fun hne => by
      rcases Classical.choose_spec (hch p₁) hp₁ with ⟨s₁, hs₁, hr₁, _⟩
      rcases Classical.choose_spec (hch p₂) hp₂ with ⟨s₂, hs₂, hr₂, _⟩
      simp only [sibPos, Option.map_eq_some_iff] at hs₁ hs₂
      rcases hs₁ with ⟨⟨pa₁, d₁⟩, hsp₁, rfl⟩; rcases hs₂ with ⟨⟨pa₂, d₂⟩, hsp₂, rfl⟩
      rw [splitLast_eq_some_iff] at hsp₁ hsp₂
      have hin := hLZ_incomp p₁ (List.mem_filter.mp hp₁).1 p₂ (List.mem_filter.mp hp₂).1 hne pa₁ d₁ pa₂ d₂ hsp₁ hsp₂
      dsimp only [f] at hfeq; rw [hfeq] at hr₁; exact subtreeLeaves_disjoint_of_incomp T hin (f p₂) hr₁ hr₂
  have hpart : L_has0.length + L_no0.length = LZ.length := by
    have aux : ∀ ls : List Pos, (ls.filter has0).length + (ls.filter (fun p => !has0 p)).length = ls.length := by
      intro ls; induction ls with | nil => simp | cons a as ih => cases h : has0 a <;> simp [h] <;> omega
    exact aux LZ
  have hno0_ge3 : 3 ≤ L_no0.length := by omega
  obtain ⟨ε, p₁, hp₁, p₂, hp₂, hne12, habs₁, habs₂⟩ :=
    exists_two_same_absorb (list_nodup_filter hLZ_nd _) hno0_ge3 (fun p hp => by
      rcases hLZ_memZ p (List.mem_filter.mp hp).1 with ⟨v, pol, _, hsub⟩
      obtain ⟨_, _, _, _, ε, _, _, _, habs⟩ := absorbVal_isSome_of_size_ge_two hge2 ((mem_leafPos_iff T p).mpr ⟨v, pol, hsub⟩)
      rw [habs]; rfl)
  have getY : ∀ p ∈ L_no0, ∃ pa d z pol r y,
      (z = 4 ∨ z = 5 ∨ z = 6) ∧ T.subAt p = some (.lit z pol) ∧ p = pa ++ [d] ∧
      y ∈ [(1 : Fin 7), 2, 3] ∧ r ∈ T.subtreeLeaves (pa ++ [!d]) ∧ r ∈ T.leavesOf y := by
    intro p hp
    have hpLZ := (List.mem_filter.mp hp).1; have hpno0 := (List.mem_filter.mp hp).2
    rcases hLZ_memZ p hpLZ with ⟨z, pol, hz, hsub⟩
    obtain ⟨pa, d, _, S, _, hpd, _, hsib, _⟩ := absorbVal_isSome_of_size_ge_two hge2 ((mem_leafPos_iff T p).mpr ⟨z, pol, hsub⟩)
    have hne_sl : 1 ≤ (T.subtreeLeaves (pa ++ [!d])).length := by rw [subtreeLeaves_length hsib]; exact S.size_pos
    cases hsl : T.subtreeLeaves (pa ++ [!d]) with
    | nil => simp [hsl] at hne_sl
    | cons r _ =>
      have hr : r ∈ T.subtreeLeaves (pa ++ [!d]) := by simp [hsl]
      rcases (mem_subtreeLeaves_iff T _ r).mp hr with ⟨hrl, _⟩
      rcases (mem_leafPos_iff T r).mp hrl with ⟨y, poly, hsubr⟩
      have hyNotZ := hnoZ p pa d S ((mem_leafPos_iff T p).mpr ⟨z, pol, hsub⟩) hpd
        ⟨z, by simp [varAt, hsub], by rcases hz with rfl | rfl | rfl <;> rfl⟩ hsib r hr y (by simp [varAt, hsubr])
      have hyNot0 : y ≠ 0 := by
        intro h0; subst h0
        simp only [has0, hpd, sibPos_append, Bool.not_eq_true', List.any_eq_false] at hpno0
        have := hpno0 r hr; simp [varAt, hsubr] at this
      have hyY : y ∈ [(1 : Fin 7), 2, 3] := by fin_cases y <;> simp_all
      exact ⟨pa, d, z, pol, r, y, hz, hsub, hpd, hyY, hr, (mem_leavesOf_iff y T r).mpr ⟨poly, hsubr⟩⟩
  obtain ⟨pa₁, d₁, z₁, pol₁, r₁, y₁, hz₁, hsub₁, hpd₁, hy₁, hr₁sub, hr₁⟩ := getY p₁ hp₁
  obtain ⟨pa₂, d₂, z₂, pol₂, r₂, y₂, hz₂, hsub₂, hpd₂, hy₂, hr₂sub, hr₂⟩ := getY p₂ hp₂
  have hin := hLZ_incomp p₁ (List.mem_filter.mp hp₁).1 p₂ (List.mem_filter.mp hp₂).1 hne12 pa₁ d₁ pa₂ d₂ hpd₁ hpd₂
  exact k7_sync_Z_contradiction hT hY6 hz₁ hz₂ hsub₁ hsub₂ hpd₁ hpd₂ habs₁ habs₂ hin hy₁ hy₂ hr₁sub hr₂sub hr₁ hr₂


theorem k7_no_shape1 {T : Formula (Fin 7)} (hT : T.eval = k7)
    (hmin : T.size = formulaSize k7) (hsz : T.size = 16)
    (hc0 : T.varCount 0 = 4)
    (hc1 : T.varCount 1 = 2) (hc2 : T.varCount 2 = 2) (hc3 : T.varCount 3 = 2)
    (hc4 : T.varCount 4 = 2) (hc5 : T.varCount 5 = 2) (hc6 : T.varCount 6 = 2) :
    False := by
  have hge2 : 2 ≤ T.size := by omega
  have hres0 : ∀ ε : Bool, ∃ T', T.restrict (singleAssign 0 ε) = .inr T' ∧
      10 ≤ T'.size ∧ 5 ≤ T'.varCount 1 + T'.varCount 2 + T'.varCount 3 ∧
      5 ≤ T'.varCount 4 + T'.varCount 5 + T'.varCount 6 := by
    intro ε
    have hnc0 : ¬ IsConstant (fnRestrict (singleAssign 0 ε) k7) := by
      rintro ⟨b, hb⟩; have h0 := hb (fun _ => false); have h1 := hb (fun _ => true)
      cases ε <;> simp [fnRestrict, applyAssign, singleAssign, k7, maj3Val] at h0 h1 <;> simp_all
    obtain ⟨T', hres, hT'⟩ := restrict_eq_inr_of_not_const (singleAssign 0 ε) T hT hnc0
    let π : Fin 7 → Fin 6 := fun i => match i.val with | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | _ => 5
    let T6 := T'.mapVars π (fun _ => false)
    have hT6 : T6.eval = if ε then maj3OrMaj3 else maj3AndMaj3 := funext fun env => by
      simp only [T6, eval_mapVars, hT', fnRestrict, k7, Bool.false_eq_true, ↓reduceIte]
      cases ε <;> simp [π, applyAssign, singleAssign, maj3AndMaj3, maj3OrMaj3] <;>
        (cases maj3Val (env 0) (env 1) (env 2) <;> cases maj3Val (env 3) (env 4) (env 5) <;> rfl)
    have h10 : 10 ≤ T'.size := by
      have := formulaSize_le T6 hT6; simp [T6] at this
      cases ε <;> simp [maj3AndMaj3_formula_size, maj3OrMaj3_formula_size] at this <;> exact this
    have hY5 : 5 ≤ T'.varCount 1 + T'.varCount 2 + T'.varCount 3 := by
      refine maj3_varCountSum_ge T' hT' 1 2 3 (by decide) (by decide) (by decide)
        (fun v => if v = 0 then some ε else if 4 ≤ v.val then some (!ε) else none)
        (fun v hv => by fin_cases v <;> simp_all)
        (fun env => by cases ε <;> simp [fnRestrict, k7, maj3, maj3Val, applyAssign, singleAssign])
    have hZ5 : 5 ≤ T'.varCount 4 + T'.varCount 5 + T'.varCount 6 := by
      refine maj3_varCountSum_ge T' hT' 4 5 6 (by decide) (by decide) (by decide)
        (fun v => if v = 0 then some ε else if v.val < 4 then some (!ε) else none)
        (fun v hv => by fin_cases v <;> simp_all)
        (fun env => by cases ε <;> simp [fnRestrict, k7, maj3, maj3Val, applyAssign, singleAssign])
    exact ⟨T', hres, h10, hY5, hZ5⟩
  have hpart0 : ((T.leavesOf 0).filter (fun p => T.absorbVal p == some false)).length +
                ((T.leavesOf 0).filter (fun p => T.absorbVal p == some true)).length = 4 := by
    have aux : ∀ ls : List Pos, (∀ p ∈ ls, (T.absorbVal p).isSome) →
        (ls.filter (fun p => T.absorbVal p == some false)).length +
        (ls.filter (fun p => T.absorbVal p == some true)).length = ls.length := by
      intro ls hs; induction ls with | nil => simp | cons a as ih =>
        have ha := hs a (List.mem_cons_self ..); have hih := ih (fun b hb => hs b (List.mem_cons_of_mem a hb))
        cases hv : T.absorbVal a with | none => simp [hv] at ha | some b => cases b <;> simp [hv] <;> omega
    have := aux (T.leavesOf 0) (fun p hp => by
      rcases (mem_leavesOf_iff 0 T p).mp hp with ⟨pol, hs⟩
      obtain ⟨_, _, _, _, ε, _, _, _, habs⟩ := absorbVal_isSome_of_size_ge_two hge2 ((mem_leafPos_iff T p).mpr ⟨0, pol, hs⟩)
      simp [habs])
    rw [leavesOf_length, hc0] at this; exact this
  have hlen_le2 : ∀ ε, ((T.leavesOf 0).filter (fun p => T.absorbVal p == some ε)).length ≤ 2 := by
    intro ε; obtain ⟨T', hres, h10, _, _⟩ := hres0 ε
    have hbound := lemma1_restrict_size_le_of_val k7_not_const hT hmin hge2 0 ε hres
    have hsum_ge := sibSum_ge_len hge2 ((T.leavesOf 0).filter (fun p => T.absorbVal p == some ε))
      (fun p hp => (List.mem_filter.mp (List.mem_filter.mp hp).1).1)
    have := Nat.le_trans (Nat.add_le_add_left hsum_ge (T'.size + T.varCount 0)) hbound; omega
  have hlen0_eq2 : ∀ ε, ((T.leavesOf 0).filter (fun p => T.absorbVal p == some ε)).length = 2 := by
    have := hlen_le2 false; have := hlen_le2 true; intro ε; cases ε <;> omega
  have htight_each : ∀ ε, ∃ a1 a2 s1 s2,
      (T.leavesOf 0).filter (fun p => T.absorbVal p == some ε) = [a1, a2] ∧ a1 ≠ a2 ∧
      sibPos a1 = some s1 ∧ sibPos a2 = some s2 ∧
      ((∃ z ∈ [(4 : Fin 7), 5, 6], s1 ∈ T.leavesOf z) ∧ (∃ y ∈ [(1 : Fin 7), 2, 3], s2 ∈ T.leavesOf y) ∨
       (∃ y ∈ [(1 : Fin 7), 2, 3], s1 ∈ T.leavesOf y) ∧ (∃ z ∈ [(4 : Fin 7), 5, 6], s2 ∈ T.leavesOf z)) := by
    intro ε; obtain ⟨T', hres, h10, hY5, hZ5⟩ := hres0 ε
    have hbound := lemma1_restrict_size_le_of_val k7_not_const hT hmin hge2 0 ε hres
    have hsum_ge := sibSum_ge_len hge2 ((T.leavesOf 0).filter (fun p => T.absorbVal p == some ε))
      (fun p hp => (List.mem_filter.mp (List.mem_filter.mp hp).1).1)
    have hlen2 := hlen0_eq2 ε
    have hT'10 : T'.size = 10 := by
      have := Nat.le_trans (Nat.add_le_add_left hsum_ge (T'.size + T.varCount 0)) hbound; omega
    obtain ⟨hsingle, _, _, hnot_surv, _⟩ :=
      tight_single_restrict_spec k7_not_const hT hmin hge2 0 ε hres (by omega)
    have hnd0 : ((T.leavesOf 0).filter (fun p => T.absorbVal p == some ε)).Nodup :=
      list_nodup_filter (T.leavesOf_nodup 0) _
    cases hl : (T.leavesOf 0).filter (fun p => T.absorbVal p == some ε) with
    | nil => simp [hl] at hlen2
    | cons a1 rest =>
      cases rest with
      | nil => simp [hl] at hlen2
      | cons a2 rest' =>
        cases rest' with
        | cons _ _ => simp [hl] at hlen2
        | nil =>
          rw [hl] at hnd0
          have ha12 : a1 ≠ a2 := by simp at hnd0; exact hnd0
          have ha1m : a1 ∈ (T.leavesOf 0).filter (fun p => T.absorbVal p == some ε) := by rw [hl]; simp
          have ha2m : a2 ∈ (T.leavesOf 0).filter (fun p => T.absorbVal p == some ε) := by rw [hl]; simp
          rcases hsingle a1 ha1m with ⟨pa1, d1, w1, pol1, hpd1, hsib1, hw1⟩
          rcases hsingle a2 ha2m with ⟨pa2, d2, w2, pol2, hpd2, hsib2, hw2⟩
          have hs1 : sibPos a1 = some (pa1 ++ [!d1]) := by rw [hpd1, sibPos_append]
          have hs2 : sibPos a2 = some (pa2 ++ [!d2]) := by rw [hpd2, sibPos_append]
          have hsne : pa1 ++ [!d1] ≠ pa2 ++ [!d2] := fun h => ha12 (sibPos_inj hs1 (h ▸ hs2))
          have hdel1 := hnot_surv _ (List.mem_append.mpr (Or.inr (List.mem_filterMap.mpr ⟨a1, ha1m, hs1⟩)))
          have hdel2 := hnot_surv _ (List.mem_append.mpr (Or.inr (List.mem_filterMap.mpr ⟨a2, ha2m, hs2⟩)))
          have hw1m := (mem_leavesOf_iff w1 T _).mpr ⟨pol1, hsib1⟩
          have hw2m := (mem_leavesOf_iff w2 T _).mpr ⟨pol2, hsib2⟩
          have hcls : ∀ w : Fin 7, w ≠ 0 → w ∈ [(1 : Fin 7), 2, 3] ∨ w ∈ [(4 : Fin 7), 5, 6] := fun w hw => by fin_cases w <;> simp_all
          refine ⟨a1, a2, pa1 ++ [!d1], pa2 ++ [!d2], rfl, ha12, hs1, hs2, ?_⟩
          rcases hcls w1 hw1 with hw1Y | hw1Z <;> rcases hcls w2 hw2 with hw2Y | hw2Z
          · exfalso; have := varCountSum_drop_two_of_deleted hres [(1 : Fin 7), 2, 3] (by decide) hsne hw1Y hw2Y hw1m hw2m hdel1 hdel2
            simp [varCountSum] at this; omega
          · exact Or.inr ⟨⟨w1, hw1Y, hw1m⟩, ⟨w2, hw2Z, hw2m⟩⟩
          · exact Or.inl ⟨⟨w1, hw1Z, hw1m⟩, ⟨w2, hw2Y, hw2m⟩⟩
          · exfalso; have := varCountSum_drop_two_of_deleted hres [(4 : Fin 7), 5, 6] (by decide) hsne hw1Z hw2Z hw1m hw2m hdel1 hdel2
            simp [varCountSum] at this; omega
  obtain ⟨a01, a02, s01, s02, hlist0, _, hs01, hs02, hty0⟩ := htight_each false
  obtain ⟨a11, a12, s11, s12, hlist1, _, hs11, hs12, hty1⟩ := htight_each true
  have hex_pair : ∃ zA0 zA1 : Pos,
      (∃ z ∈ [(4 : Fin 7), 5, 6], zA0 ∈ T.leavesOf z) ∧
      (∃ z ∈ [(4 : Fin 7), 5, 6], zA1 ∈ T.leavesOf z) ∧
      (∀ a_leaf ∈ T.leavesOf 0, ∀ s, sibPos a_leaf = some s →
        s = zA0 ∨ s = zA1 ∨ ∃ y ∈ [(1 : Fin 7), 2, 3], s ∈ T.leavesOf y) := by
    have ex0 : ∃ zA0, (∃ z ∈ [(4 : Fin 7), 5, 6], zA0 ∈ T.leavesOf z) ∧
        ((s01 = zA0 ∧ ∃ y ∈ [(1 : Fin 7), 2, 3], s02 ∈ T.leavesOf y) ∨
         (s02 = zA0 ∧ ∃ y ∈ [(1 : Fin 7), 2, 3], s01 ∈ T.leavesOf y)) := by
      rcases hty0 with ⟨hz, hy⟩ | ⟨hy, hz⟩
      · exact ⟨s01, hz, Or.inl ⟨rfl, hy⟩⟩
      · exact ⟨s02, hz, Or.inr ⟨rfl, hy⟩⟩
    have ex1 : ∃ zA1, (∃ z ∈ [(4 : Fin 7), 5, 6], zA1 ∈ T.leavesOf z) ∧
        ((s11 = zA1 ∧ ∃ y ∈ [(1 : Fin 7), 2, 3], s12 ∈ T.leavesOf y) ∨
         (s12 = zA1 ∧ ∃ y ∈ [(1 : Fin 7), 2, 3], s11 ∈ T.leavesOf y)) := by
      rcases hty1 with ⟨hz, hy⟩ | ⟨hy, hz⟩
      · exact ⟨s11, hz, Or.inl ⟨rfl, hy⟩⟩
      · exact ⟨s12, hz, Or.inr ⟨rfl, hy⟩⟩
    rcases ex0 with ⟨zA0, hzA0_Z, hzA0⟩; rcases ex1 with ⟨zA1, hzA1_Z, hzA1⟩
    refine ⟨zA0, zA1, hzA0_Z, hzA1_Z, fun a_leaf ha_m s hs => ?_⟩
    rcases (mem_leavesOf_iff 0 T a_leaf).mp ha_m with ⟨pol, hsub⟩
    obtain ⟨_, _, _, _, ε, _, _, _, habs⟩ := absorbVal_isSome_of_size_ge_two hge2 ((mem_leafPos_iff T a_leaf).mpr ⟨0, pol, hsub⟩)
    have hmem : a_leaf ∈ (T.leavesOf 0).filter (fun p => T.absorbVal p == some ε) := List.mem_filter.mpr ⟨ha_m, by simp [habs]⟩
    cases ε
    · rw [hlist0] at hmem; simp at hmem
      rcases hmem with rfl | rfl
      · rw [hs01] at hs; cases hs; rcases hzA0 with ⟨rfl, _⟩ | ⟨_, hy⟩; exact Or.inl rfl; exact Or.inr (Or.inr hy)
      · rw [hs02] at hs; cases hs; rcases hzA0 with ⟨_, hy⟩ | ⟨rfl, _⟩; exact Or.inr (Or.inr hy); exact Or.inl rfl
    · rw [hlist1] at hmem; simp at hmem
      rcases hmem with rfl | rfl
      · rw [hs11] at hs; cases hs; rcases hzA1 with ⟨rfl, _⟩ | ⟨_, hy⟩; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr hy)
      · rw [hs12] at hs; cases hs; rcases hzA1 with ⟨_, hy⟩ | ⟨rfl, _⟩; exact Or.inr (Or.inr hy); exact Or.inr (Or.inl rfl)
  rcases hex_pair with ⟨zA0, zA1, hzA0_Z, hzA1_Z, hpair_a⟩
  let LZ := T.leavesOf 4 ++ T.leavesOf 5 ++ T.leavesOf 6
  have hLZ_nd : LZ.Nodup := by
    have h45 : (T.leavesOf 4 ++ T.leavesOf 5).Nodup :=
      list_nodup_append (T.leavesOf_nodup 4) (T.leavesOf_nodup 5) (fun p h4m h5m => by
        rcases (mem_leavesOf_iff 4 T p).mp h4m with ⟨_, hs4⟩; rcases (mem_leavesOf_iff 5 T p).mp h5m with ⟨_, hs5⟩; rw [hs4] at hs5; cases hs5)
    refine list_nodup_append h45 (T.leavesOf_nodup 6) (fun p h45m h6m => by
      rcases (mem_leavesOf_iff 6 T p).mp h6m with ⟨_, hs6⟩
      rcases List.mem_append.mp h45m with h4m | h5m
      · rcases (mem_leavesOf_iff 4 T p).mp h4m with ⟨_, hs4⟩; rw [hs4] at hs6; cases hs6
      · rcases (mem_leavesOf_iff 5 T p).mp h5m with ⟨_, hs5⟩; rw [hs5] at hs6; cases hs6)
  have hLZ_len : LZ.length = 6 := by simp [LZ, leavesOf_length, hc4, hc5, hc6]
  let LZ_rem := LZ.filter (fun p => p != zA0 && p != zA1)
  have hrem_ge4 : 4 ≤ LZ_rem.length := by
    have hbad_le2 : (LZ.filter (fun p => !(p != zA0 && p != zA1))).length ≤ 2 := by
      have hsub : ∀ p ∈ LZ.filter (fun p => !(p != zA0 && p != zA1)), p ∈ [zA0, zA1] := by
        intro p hp; have h2 := (List.mem_filter.mp hp).2; simp at h2; rcases h2 with rfl | rfl <;> simp
      exact list_length_le_of_subset_nodup (list_nodup_filter hLZ_nd _) hsub
    have hpart : LZ_rem.length + (LZ.filter (fun p => !(p != zA0 && p != zA1))).length = LZ.length := by
      have aux : ∀ (q : Pos → Bool) (ls : List Pos), (ls.filter q).length +
          (ls.filter (fun p => !(q p))).length = ls.length := by
        intro q ls; induction ls with
        | nil => simp
        | cons a as ih =>
          cases h : q a
          · simp [h]; omega
          · simp [h]; omega
      exact aux (fun p => p != zA0 && p != zA1) LZ
    omega
  have hnoZ := k7_Z_sibs_no_Z hT hmin (by omega) hc4 hc5 hc6
  have hLZ_memZ : ∀ p ∈ LZ, ∃ v pol, (v = 4 ∨ v = 5 ∨ v = 6) ∧ T.subAt p = some (.lit v pol) := by
    intro p hp
    rcases List.mem_append.mp hp with h45 | h6m
    · rcases List.mem_append.mp h45 with h4m | h5m
      · rcases (mem_leavesOf_iff 4 T p).mp h4m with ⟨pol, hs⟩; exact ⟨4, pol, Or.inl rfl, hs⟩
      · rcases (mem_leavesOf_iff 5 T p).mp h5m with ⟨pol, hs⟩; exact ⟨5, pol, Or.inr (Or.inl rfl), hs⟩
    · rcases (mem_leavesOf_iff 6 T p).mp h6m with ⟨pol, hs⟩; exact ⟨6, pol, Or.inr (Or.inr rfl), hs⟩
  have hrem_hasY : ∀ p ∈ LZ_rem, ∃ pa d z pol r y,
      (z = 4 ∨ z = 5 ∨ z = 6) ∧ T.subAt p = some (.lit z pol) ∧ p = pa ++ [d] ∧
      y ∈ [(1 : Fin 7), 2, 3] ∧ r ∈ T.subtreeLeaves (pa ++ [!d]) ∧ r ∈ T.leavesOf y := by
    intro p hp
    have hpLZ := (List.mem_filter.mp hp).1; have hpne := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, bne_iff_ne] at hpne
    rcases hLZ_memZ p hpLZ with ⟨z, pol, hz, hsub⟩
    obtain ⟨pa, d, _, S, _, hpd, _, hsib, _⟩ := absorbVal_isSome_of_size_ge_two hge2 ((mem_leafPos_iff T p).mpr ⟨z, pol, hsub⟩)
    have hne_sl : 1 ≤ (T.subtreeLeaves (pa ++ [!d])).length := by rw [subtreeLeaves_length hsib]; exact S.size_pos
    cases hsl : T.subtreeLeaves (pa ++ [!d]) with
    | nil => simp [hsl] at hne_sl
    | cons r _ =>
      have hr : r ∈ T.subtreeLeaves (pa ++ [!d]) := by simp [hsl]
      rcases (mem_subtreeLeaves_iff T _ r).mp hr with ⟨hrl, hrpref⟩
      rcases (mem_leafPos_iff T r).mp hrl with ⟨vr, polr, hsubr⟩
      have hvNotZ := hnoZ p pa d S ((mem_leafPos_iff T p).mpr ⟨z, pol, hsub⟩) hpd
        ⟨z, by simp [varAt, hsub], by rcases hz with rfl | rfl | rfl <;> rfl⟩ hsib r hr vr (by simp [varAt, hsubr])
      by_cases hvr0 : vr = 0
      · subst hvr0
        obtain ⟨par, dr, _, _, _, hrpd, _, _, _⟩ := absorbVal_isSome_of_size_ge_two hge2 hrl
        have hsr_eq : sibPos r = some (par ++ [!dr]) := by rw [hrpd, sibPos_append]
        have hr_ne_sib : r ≠ pa ++ [!d] := by
          intro heq
          have hsp : sibPos r = some p := by rw [heq, hpd, sibPos_append]; simp
          rcases hpair_a r ((mem_leavesOf_iff 0 T r).mpr ⟨polr, hsubr⟩) p hsp with h1 | h2 | ⟨y, hyY, hpy⟩
          · exact hpne.1 h1
          · exact hpne.2 h2
          · rcases (mem_leavesOf_iff y T p).mp hpy with ⟨_, hspy⟩
            rw [hsub] at hspy; cases hspy; fin_cases z <;> simp_all
        have hpar_pref : pa ++ [!d] <+: par :=
          prefix_parent_of_strict_prefix (hrpd ▸ hrpref) (by intro h; exact hr_ne_sib (hrpd.trans h.symm))
        rcases hpair_a r ((mem_leavesOf_iff 0 T r).mpr ⟨polr, hsubr⟩) (par ++ [!dr]) hsr_eq with h1 | h2 | ⟨y, hyY, hsy⟩
        · exfalso
          rcases hzA0_Z with ⟨z0, hz0, hz0m⟩
          rcases (mem_leavesOf_iff z0 T zA0).mp hz0m with ⟨pol0, hsub0⟩
          have hsr_in : zA0 ∈ T.subtreeLeaves (pa ++ [!d]) :=
            (mem_subtreeLeaves_iff T _ _).mpr ⟨(mem_leafPos_iff T _).mpr ⟨z0, pol0, hsub0⟩, h1 ▸ prefix_trans hpar_pref ⟨[!dr], rfl⟩⟩
          have hf := hnoZ p pa d S ((mem_leafPos_iff T p).mpr ⟨z, pol, hsub⟩) hpd
            ⟨z, by simp [varAt, hsub], by rcases hz with rfl | rfl | rfl <;> rfl⟩ hsib zA0 hsr_in z0 (by simp [varAt, hsub0])
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz0
          rcases hz0 with rfl | rfl | rfl <;> cases hf
        · exfalso
          rcases hzA1_Z with ⟨z1, hz1, hz1m⟩
          rcases (mem_leavesOf_iff z1 T zA1).mp hz1m with ⟨pol1, hsub1⟩
          have hsr_in : zA1 ∈ T.subtreeLeaves (pa ++ [!d]) :=
            (mem_subtreeLeaves_iff T _ _).mpr ⟨(mem_leafPos_iff T _).mpr ⟨z1, pol1, hsub1⟩, h2 ▸ prefix_trans hpar_pref ⟨[!dr], rfl⟩⟩
          have hf := hnoZ p pa d S ((mem_leafPos_iff T p).mpr ⟨z, pol, hsub⟩) hpd
            ⟨z, by simp [varAt, hsub], by rcases hz with rfl | rfl | rfl <;> rfl⟩ hsib zA1 hsr_in z1 (by simp [varAt, hsub1])
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1
          rcases hz1 with rfl | rfl | rfl <;> cases hf
        · have hsr_in : par ++ [!dr] ∈ T.subtreeLeaves (pa ++ [!d]) :=
            (mem_subtreeLeaves_iff T _ _).mpr ⟨(List.mem_filter.mp hsy).1, prefix_trans hpar_pref ⟨[!dr], rfl⟩⟩
          exact ⟨pa, d, z, pol, par ++ [!dr], y, hz, hsub, hpd, hyY, hsr_in, hsy⟩
      · have hvY : vr ∈ [(1 : Fin 7), 2, 3] := by fin_cases vr <;> simp_all
        exact ⟨pa, d, z, pol, r, vr, hz, hsub, hpd, hvY, hr, (mem_leavesOf_iff vr T r).mpr ⟨polr, hsubr⟩⟩
  obtain ⟨ε, p₁, hp₁, p₂, hp₂, hne12, habs₁, habs₂⟩ :=
    exists_two_same_absorb (list_nodup_filter hLZ_nd _) (Nat.le_trans (by decide) hrem_ge4) (fun p hp => by
      rcases hLZ_memZ p (List.mem_filter.mp hp).1 with ⟨v, pol, _, hsub⟩
      obtain ⟨_, _, _, _, ε, _, _, _, habs⟩ := absorbVal_isSome_of_size_ge_two hge2 ((mem_leafPos_iff T p).mpr ⟨v, pol, hsub⟩)
      rw [habs]; rfl)
  obtain ⟨pa₁, d₁, z₁, pol₁, r₁, y₁, hz₁, hsub₁, hpd₁, hy₁, hr₁sub, hr₁⟩ := hrem_hasY p₁ hp₁
  obtain ⟨pa₂, d₂, z₂, pol₂, r₂, y₂, hz₂, hsub₂, hpd₂, hy₂, hr₂sub, hr₂⟩ := hrem_hasY p₂ hp₂
  have hin := (lemma5_block_parents_incomp (fun v => v == 4 || v == 5 || v == 6) hnoZ
    ((mem_leafPos_iff T p₁).mpr ⟨z₁, pol₁, hsub₁⟩) ((mem_leafPos_iff T p₂).mpr ⟨z₂, pol₂, hsub₂⟩)
    hne12 hpd₁ hpd₂
    ⟨z₁, by simp [varAt, hsub₁], by rcases hz₁ with rfl | rfl | rfl <;> rfl⟩
    ⟨z₂, by simp [varAt, hsub₂], by rcases hz₂ with rfl | rfl | rfl <;> rfl⟩).2
  exact k7_sync_Z_contradiction hT (by omega) hz₁ hz₂ hsub₁ hsub₂ hpd₁ hpd₂ habs₁ habs₂ hin hy₁ hy₂ hr₁sub hr₂sub hr₁ hr₂



theorem k7_no_shape23 {T : Formula (Fin 7)} (hT : T.eval = k7)
    (hmin : T.size = formulaSize k7) (hsz : T.size = 16)
    (hc4 : T.varCount 4 = 2) (hc5 : T.varCount 5 = 2) (hc6 : T.varCount 6 = 2)
    (v : Fin 7) (hvY : v = 1 ∨ v = 2 ∨ v = 3) (hcv : T.varCount v = 3) :
    False := by
  have hge2 : 2 ≤ T.size := by omega
  have hv0 : v ≠ 0 := by rcases hvY with rfl | rfl | rfl <;> decide
  have hnoZ := k7_Z_sibs_no_Z hT hmin (by omega) hc4 hc5 hc6
  obtain ⟨ε, habs_ge2⟩ := exists_maj_absorb_of_count3 hge2 v hcv
  obtain ⟨T', T6, hres, hT6eq, hT6eval, hT6sz, _, hT6vc⟩ := k7_restrict_var_to_j6 T hT v hv0 ε
  have h11 : 11 ≤ T'.size := by
    have := formulaSize_le T6 hT6eval
    cases ε <;> simp [j6_formula_size, j6d_formula_size] at this <;> omega
  have hbound := lemma1_restrict_size_le_of_val k7_not_const hT hmin hge2 v ε hres
  have hsum_ge := sibSum_ge_len hge2 ((T.leavesOf v).filter (fun p => T.absorbVal p == some ε))
    (fun p hp => (List.mem_filter.mp (List.mem_filter.mp hp).1).1)
  have habs_eq2 : ((T.leavesOf v).filter (fun p => T.absorbVal p == some ε)).length = 2 := by
    have := Nat.le_trans (Nat.add_le_add_left hsum_ge (T'.size + T.varCount v)) hbound; omega
  have hT'11 : T'.size = 11 := by
    have := Nat.le_trans (Nat.add_le_add_left hsum_ge (T'.size + T.varCount v)) hbound; omega
  obtain ⟨hsingle, _, _, hnot_surv, hsurv_rest⟩ :=
    tight_single_restrict_spec k7_not_const hT hmin hge2 v ε hres (by omega)
  have hZ5_and_triples :
      (T'.varCount 4 + T'.varCount 5 + T'.varCount 6 = 5) ∧
      (∃ u₁ u₂ : Pos, ∃ τ₁ τ₂ : Formula (Fin 7),
        Incomp u₁ u₂ ∧ T'.subAt u₁ = some τ₁ ∧ T'.subAt u₂ = some τ₂ ∧
        τ₁.size = 3 ∧ τ₂.size = 3 ∧
        (∀ z : Fin 7, z = 4 ∨ z = 5 ∨ z = 6 → τ₁.varCount z = 0 ∧ τ₂.varCount z = 0) ∧
        (∀ q ∈ T'.leafPos, (∀ z : Fin 7, z = 4 ∨ z = 5 ∨ z = 6 → q ∉ T'.leavesOf z) →
          q ∈ T'.subtreeLeaves u₁ ∨ q ∈ T'.subtreeLeaves u₂)) := by
    have hZ_eq : T6.varCount 3 + T6.varCount 4 + T6.varCount 5 =
                 T'.varCount 4 + T'.varCount 5 + T'.varCount 6 := by
      have h4 := hT6vc 4 (by rcases hvY with rfl | rfl | rfl <;> decide)
      have h5 := hT6vc 5 (by rcases hvY with rfl | rfl | rfl <;> decide)
      have h6 := hT6vc 6 (by rcases hvY with rfl | rfl | rfl <;> decide)
      have hk4 : k7RestrictProj v 4 = 3 := by rcases hvY with rfl | rfl | rfl <;> rfl
      have hk5 : k7RestrictProj v 5 = 4 := by rcases hvY with rfl | rfl | rfl <;> rfl
      have hk6 : k7RestrictProj v 6 = 5 := by rcases hvY with rfl | rfl | rfl <;> rfl
      rw [hk4] at h4; rw [hk5] at h5; rw [hk6] at h6; omega
    have hsubAt_mv : ∀ (S : Formula (Fin 7)) (q : Pos),
        (S.mapVars (k7RestrictProj v) (fun _ => false)).subAt q =
          (S.subAt q).map (fun F => F.mapVars (k7RestrictProj v) (fun _ => false)) := by
      intro S q; induction S generalizing q with
      | lit _ _ => cases q <;> simp [mapVars, subAt]
      | node _ l r ihl ihr => cases q with | nil => simp [mapVars, subAt] | cons d q' => cases d <;> simp [mapVars, subAt, ihl, ihr]
    have hT6_info : (T6.varCount 3 + T6.varCount 4 + T6.varCount 5 = 5) ∧
        (∃ u₁ u₂ τ₁' τ₂', Incomp u₁ u₂ ∧ T6.subAt u₁ = some τ₁' ∧ T6.subAt u₂ = some τ₂' ∧
          τ₁'.size = 3 ∧ τ₂'.size = 3 ∧
          (∀ z : Fin 6, 3 ≤ z.val → τ₁'.varCount z = 0 ∧ τ₂'.varCount z = 0)) := by
      cases ε
      · simp only [Bool.false_eq_true, ↓reduceIte] at hT6eval
        obtain ⟨_, _, _, hZ⟩ := j6_min_counts T6 hT6eval (by omega)
        obtain ⟨u₁, u₂, τ₁', τ₂', hin, hs1, hs2, h1, h2, _, _, _, _, _, _, hnoZ'⟩ :=
          lemma6_j6_triples T6 hT6eval (by omega)
        exact ⟨hZ, ⟨u₁, u₂, τ₁', τ₂', hin, hs1, hs2, h1, h2, hnoZ'⟩⟩
      · simp only [↓reduceIte] at hT6eval
        have hTd : T6.dual.eval = j6 := funext fun env => by simp [eval_dual, hT6eval, fnDual]
        obtain ⟨_, _, _, hZ⟩ := j6_min_counts T6.dual hTd (by simp; omega)
        simp only [varCount_dual] at hZ
        obtain ⟨u₁, u₂, τ₁', τ₂', hin, hs1, hs2, h1, h2, _, _, _, _, _, _, hnoZ'⟩ :=
          lemma6_j6d_triples T6 hT6eval (by omega)
        exact ⟨hZ, ⟨u₁, u₂, τ₁', τ₂', hin, hs1, hs2, h1, h2, hnoZ'⟩⟩
    rcases hT6_info with ⟨hZ5', u₁, u₂, τ₁', τ₂', hin, hs1, hs2, hsz1, hsz2, hnoZ'⟩
    rw [hT6eq, hsubAt_mv] at hs1 hs2
    rcases Option.map_eq_some_iff.mp hs1 with ⟨τ₁, hsu₁, rfl⟩
    rcases Option.map_eq_some_iff.mp hs2 with ⟨τ₂, hsu₂, rfl⟩
    simp only [size_mapVars] at hsz1 hsz2
    have hnoZ_sub : ∀ (τ : Formula (Fin 7)),
        (∀ z : Fin 6, 3 ≤ z.val → (τ.mapVars (k7RestrictProj v) (fun _ => false)).varCount z = 0) →
        ∀ z : Fin 7, z = 4 ∨ z = 5 ∨ z = 6 → τ.varCount z = 0 := by
      intro τ h0 z hz
      have hmap_ge : ∀ S : Formula (Fin 7), S.varCount z ≤ (S.mapVars (k7RestrictProj v) (fun _ => false)).varCount (k7RestrictProj v z) := by
        intro S; induction S with
        | lit u pol =>
          simp only [mapVars, varCount]
          by_cases huz : u = z
          · subst huz; simp
          · split <;> omega
        | node _ l r ihl ihr => simp [mapVars, varCount]; omega
      have hge3 : 3 ≤ (k7RestrictProj v z).val := by rcases hvY with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;> decide
      have := h0 (k7RestrictProj v z) hge3
      have := hmap_ge τ; omega
    have hτ_noZ : ∀ z : Fin 7, z = 4 ∨ z = 5 ∨ z = 6 → τ₁.varCount z = 0 ∧ τ₂.varCount z = 0 :=
      fun z hz => ⟨hnoZ_sub τ₁ (fun w hw => (hnoZ' w hw).1) z hz, hnoZ_sub τ₂ (fun w hw => (hnoZ' w hw).2) z hz⟩
    have hall_nonZ : ∀ q ∈ T'.leafPos, (∀ z : Fin 7, z = 4 ∨ z = 5 ∨ z = 6 → q ∉ T'.leavesOf z) →
        q ∈ T'.subtreeLeaves u₁ ∨ q ∈ T'.subtreeLeaves u₂ := by
      intro q hq hqnotZ
      exact Classical.byContradiction fun hnot => by
        have hnot1 : q ∉ T'.subtreeLeaves u₁ := fun h => hnot (Or.inl h)
        have hnot2 : q ∉ T'.subtreeLeaves u₂ := fun h => hnot (Or.inr h)
        let LZ' := T'.leavesOf 4 ++ T'.leavesOf 5 ++ T'.leavesOf 6
        have hLZ'_nd : LZ'.Nodup := by
          have h45 : (T'.leavesOf 4 ++ T'.leavesOf 5).Nodup :=
            list_nodup_append (T'.leavesOf_nodup 4) (T'.leavesOf_nodup 5) (fun p h4m h5m => by
              rcases (mem_leavesOf_iff 4 T' p).mp h4m with ⟨_, hs4⟩
              rcases (mem_leavesOf_iff 5 T' p).mp h5m with ⟨_, hs5⟩; rw [hs4] at hs5; cases hs5)
          refine list_nodup_append h45 (T'.leavesOf_nodup 6) (fun p h45m h6m => by
            rcases (mem_leavesOf_iff 6 T' p).mp h6m with ⟨_, hs6⟩
            rcases List.mem_append.mp h45m with h4m | h5m
            · rcases (mem_leavesOf_iff 4 T' p).mp h4m with ⟨_, hs4⟩; rw [hs4] at hs6; cases hs6
            · rcases (mem_leavesOf_iff 5 T' p).mp h5m with ⟨_, hs5⟩; rw [hs5] at hs6; cases hs6)
        let B := T'.subtreeLeaves u₁ ++ T'.subtreeLeaves u₂ ++ LZ'
        have h12_nd : (T'.subtreeLeaves u₁ ++ T'.subtreeLeaves u₂).Nodup :=
          list_nodup_append (list_nodup_filter T'.leafPos_nodup _) (list_nodup_filter T'.leafPos_nodup _)
            (fun r hr1 hr2 => subtreeLeaves_disjoint_of_incomp T' hin r hr1 hr2)
        have hB_nd : B.Nodup := list_nodup_append h12_nd hLZ'_nd (fun r hr12 hrZ => by
          have hz_mem : ∃ z, (z = 4 ∨ z = 5 ∨ z = 6) ∧ r ∈ T'.leavesOf z := by
            rcases List.mem_append.mp hrZ with h45 | h6m
            · rcases List.mem_append.mp h45 with h4m | h5m
              · exact ⟨4, Or.inl rfl, h4m⟩
              · exact ⟨5, Or.inr (Or.inl rfl), h5m⟩
            · exact ⟨6, Or.inr (Or.inr rfl), h6m⟩
          rcases hz_mem with ⟨z, hz, hrz⟩
          rcases (mem_leavesOf_iff z T' r).mp hrz with ⟨pol, hsubr⟩
          rcases List.mem_append.mp hr12 with hr1 | hr2
          · rcases (mem_subtreeLeaves_iff T' u₁ r).mp hr1 with ⟨_, ⟨t, rfl⟩⟩
            rw [subAt_append, hsu₁] at hsubr
            have hpos := List.length_pos_of_mem ((mem_leavesOf_iff z τ₁ t).mpr ⟨pol, hsubr⟩)
            rw [leavesOf_length, (hτ_noZ z hz).1] at hpos; omega
          · rcases (mem_subtreeLeaves_iff T' u₂ r).mp hr2 with ⟨_, ⟨t, rfl⟩⟩
            rw [subAt_append, hsu₂] at hsubr
            have hpos := List.length_pos_of_mem ((mem_leavesOf_iff z τ₂ t).mpr ⟨pol, hsubr⟩)
            rw [leavesOf_length, (hτ_noZ z hz).2] at hpos; omega)
        have hq_notB : q ∉ B := by
          intro hqB
          rcases List.mem_append.mp hqB with hq12 | hqZ
          · rcases List.mem_append.mp hq12 with h1 | h2
            · exact hnot1 h1
            · exact hnot2 h2
          · rcases List.mem_append.mp hqZ with h45 | h6m
            · rcases List.mem_append.mp h45 with h4m | h5m
              · exact hqnotZ 4 (Or.inl rfl) h4m
              · exact hqnotZ 5 (Or.inr (Or.inl rfl)) h5m
            · exact hqnotZ 6 (Or.inr (Or.inr rfl)) h6m
        have hnd_qB : (q :: B).Nodup := List.nodup_cons.mpr ⟨hq_notB, hB_nd⟩
        have hsub_qB : ∀ r ∈ q :: B, r ∈ T'.leafPos := by
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hrB
          · exact hq
          · rcases List.mem_append.mp hrB with hr12 | hrZ
            · rcases List.mem_append.mp hr12 with h1 | h2
              · exact ((mem_subtreeLeaves_iff T' u₁ r).mp h1).1
              · exact ((mem_subtreeLeaves_iff T' u₂ r).mp h2).1
            · rcases List.mem_append.mp hrZ with h45 | h6m
              · rcases List.mem_append.mp h45 with h4m | h5m
                · exact (List.mem_filter.mp h4m).1
                · exact (List.mem_filter.mp h5m).1
              · exact (List.mem_filter.mp h6m).1
        have hle := list_length_le_of_subset_nodup hnd_qB hsub_qB
        simp only [B, LZ', List.length_cons, List.length_append, subtreeLeaves_length hsu₁,
          subtreeLeaves_length hsu₂, leavesOf_length, leafPos_length] at hle
        omega
    exact ⟨by omega, u₁, u₂, τ₁, τ₂, hin, hsu₁, hsu₂, hsz1, hsz2, hτ_noZ, hall_nonZ⟩
  rcases hZ5_and_triples with ⟨hZ5', u₁, u₂, τ₁, τ₂, hin12, hsu₁, hsu₂, hsz1, hsz2, hτ_noZ, hall_nonZ⟩
  let LZ := T.leavesOf 4 ++ T.leavesOf 5 ++ T.leavesOf 6
  have hLZ_nd : LZ.Nodup := by
    have h45 : (T.leavesOf 4 ++ T.leavesOf 5).Nodup :=
      list_nodup_append (T.leavesOf_nodup 4) (T.leavesOf_nodup 5) (fun p h4m h5m => by
        rcases (mem_leavesOf_iff 4 T p).mp h4m with ⟨_, hs4⟩
        rcases (mem_leavesOf_iff 5 T p).mp h5m with ⟨_, hs5⟩; rw [hs4] at hs5; cases hs5)
    refine list_nodup_append h45 (T.leavesOf_nodup 6) (fun p h45m h6m => by
      rcases (mem_leavesOf_iff 6 T p).mp h6m with ⟨_, hs6⟩
      rcases List.mem_append.mp h45m with h4m | h5m
      · rcases (mem_leavesOf_iff 4 T p).mp h4m with ⟨_, hs4⟩; rw [hs4] at hs6; cases hs6
      · rcases (mem_leavesOf_iff 5 T p).mp h5m with ⟨_, hs5⟩; rw [hs5] at hs6; cases hs6)
  have hLZ_memZ : ∀ p ∈ LZ, ∃ z pol, (z = 4 ∨ z = 5 ∨ z = 6) ∧ T.subAt p = some (.lit z pol) := by
    intro p hp
    rcases List.mem_append.mp hp with h45 | h6m
    · rcases List.mem_append.mp h45 with h4m | h5m
      · rcases (mem_leavesOf_iff 4 T p).mp h4m with ⟨pol, hs⟩; exact ⟨4, pol, Or.inl rfl, hs⟩
      · rcases (mem_leavesOf_iff 5 T p).mp h5m with ⟨pol, hs⟩; exact ⟨5, pol, Or.inr (Or.inl rfl), hs⟩
    · rcases (mem_leavesOf_iff 6 T p).mp h6m with ⟨pol, hs⟩; exact ⟨6, pol, Or.inr (Or.inr rfl), hs⟩
  have hex_delZ : ∃ sz sv, sz ∈ LZ ∧ sv ∈ (T.leavesOf v).filter (fun p => T.absorbVal p == some ε) ∧ sibPos sv = some sz := by
    by_cases hall : ∀ p ∈ LZ, p ∈ survivingLeaves (singleAssign v ε) T T'
    · exfalso
      have hch : ∀ p, ∃ q : Pos, p ∈ LZ → q ∈ T'.leavesOf 4 ++ T'.leavesOf 5 ++ T'.leavesOf 6 ∧ origPos (singleAssign v ε) T q = some p := by
        intro p; by_cases hp : p ∈ LZ
        · rcases hLZ_memZ p hp with ⟨z, pol, hz, hsubp⟩
          rcases (survivingLeaves_mem_iff (singleAssign v ε) hres p).mp (hall p hp) with ⟨q, hq, hor⟩
          rcases origPos_leaf (singleAssign v ε) hres hq with ⟨p', v', pol', hor', _, hsubq', hsubp', _⟩
          rw [hor] at hor'; cases hor'; rw [hsubp] at hsubp'; cases hsubp'
          refine ⟨q, fun _ => ⟨?_, hor⟩⟩
          rcases hz with rfl | rfl | rfl
          · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl ((mem_leavesOf_iff 4 T' q).mpr ⟨pol, hsubq'⟩))))
          · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr ((mem_leavesOf_iff 5 T' q).mpr ⟨pol, hsubq'⟩))))
          · exact List.mem_append.mpr (Or.inr ((mem_leavesOf_iff 6 T' q).mpr ⟨pol, hsubq'⟩))
        · exact ⟨[], fun h => absurd h hp⟩
      let g : Pos → Pos := fun p => Classical.choose (hch p)
      have hle := list_length_le_of_inj hLZ_nd g (fun p₁ p₂ hp₁ hp₂ heq => by
        have h1 := (Classical.choose_spec (hch p₁) hp₁).2
        have h2 := (Classical.choose_spec (hch p₂) hp₂).2
        dsimp only [g] at heq; rw [heq] at h1; rw [h1] at h2; cases h2; rfl) (fun p hp => (Classical.choose_spec (hch p) hp).1)
      simp only [LZ, List.length_append, leavesOf_length] at hle; omega
    · have hex : ∃ sz ∈ LZ, sz ∉ survivingLeaves (singleAssign v ε) T T' :=
        Classical.byContradiction fun hno => hall fun p hp => Classical.byContradiction fun hns => hno ⟨p, hp, hns⟩
      rcases hex with ⟨sz, hsz_mem, hsz_del⟩
      rcases hLZ_memZ sz hsz_mem with ⟨z, polz, hz, hsubz⟩
      have hsz_in_del : sz ∈ T.leavesOf v ++ ((T.leavesOf v).filter (fun p => T.absorbVal p == some ε)).filterMap sibPos :=
        Classical.byContradiction fun hnot => hsz_del (hsurv_rest sz ((mem_leafPos_iff T sz).mpr ⟨z, polz, hsubz⟩) hnot)
      rcases List.mem_append.mp hsz_in_del with hzv | hzsib
      · rcases (mem_leavesOf_iff v T sz).mp hzv with ⟨_, hsubv⟩
        rw [hsubz] at hsubv; cases hsubv; rcases hvY with rfl | rfl | rfl <;> rcases hz with h | h | h <;> cases h
      · rcases List.mem_filterMap.mp hzsib with ⟨sv, hsv_in, hsib_sv⟩
        exact ⟨sz, sv, hsz_mem, hsv_in, hsib_sv⟩
  rcases hex_delZ with ⟨sz, sv, hsz_LZ, hsv_abs, hsib_sv⟩
  let LZ_surv := LZ.filter (fun p => p ∈ survivingLeaves (singleAssign v ε) T T')
  have hLZ_surv_ge5 : 5 ≤ LZ_surv.length := by
    let LZ' := T'.leavesOf 4 ++ T'.leavesOf 5 ++ T'.leavesOf 6
    have hLZ'_nd : LZ'.Nodup := by
      have h45 : (T'.leavesOf 4 ++ T'.leavesOf 5).Nodup :=
        list_nodup_append (T'.leavesOf_nodup 4) (T'.leavesOf_nodup 5) (fun p h4m h5m => by
          rcases (mem_leavesOf_iff 4 T' p).mp h4m with ⟨_, hs4⟩
          rcases (mem_leavesOf_iff 5 T' p).mp h5m with ⟨_, hs5⟩; rw [hs4] at hs5; cases hs5)
      refine list_nodup_append h45 (T'.leavesOf_nodup 6) (fun p h45m h6m => by
        rcases (mem_leavesOf_iff 6 T' p).mp h6m with ⟨_, hs6⟩
        rcases List.mem_append.mp h45m with h4m | h5m
        · rcases (mem_leavesOf_iff 4 T' p).mp h4m with ⟨_, hs4⟩; rw [hs4] at hs6; cases hs6
        · rcases (mem_leavesOf_iff 5 T' p).mp h5m with ⟨_, hs5⟩; rw [hs5] at hs6; cases hs6)
    have hch : ∀ q, ∃ p : Pos, q ∈ LZ' → p ∈ LZ_surv ∧ origPos (singleAssign v ε) T q = some p := by
      intro q; by_cases hq : q ∈ LZ'
      · have hqZ : ∃ z pol, (z = 4 ∨ z = 5 ∨ z = 6) ∧ T'.subAt q = some (.lit z pol) := by
          rcases List.mem_append.mp hq with h45 | h6m
          · rcases List.mem_append.mp h45 with h4m | h5m
            · rcases (mem_leavesOf_iff 4 T' q).mp h4m with ⟨pol, hs⟩; exact ⟨4, pol, Or.inl rfl, hs⟩
            · rcases (mem_leavesOf_iff 5 T' q).mp h5m with ⟨pol, hs⟩; exact ⟨5, pol, Or.inr (Or.inl rfl), hs⟩
          · rcases (mem_leavesOf_iff 6 T' q).mp h6m with ⟨pol, hs⟩; exact ⟨6, pol, Or.inr (Or.inr rfl), hs⟩
        rcases hqZ with ⟨z, pol, hz, hsubq⟩
        have hql : q ∈ T'.leafPos := (mem_leafPos_iff T' q).mpr ⟨z, pol, hsubq⟩
        rcases origPos_leaf (singleAssign v ε) hres hql with ⟨p, v', pol', hor, _, hsubq', hsubp, _⟩
        rw [hsubq] at hsubq'; cases hsubq'
        have hpLZ : p ∈ LZ := by
          rcases hz with rfl | rfl | rfl
          · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl ((mem_leavesOf_iff 4 T p).mpr ⟨pol, hsubp⟩))))
          · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr ((mem_leavesOf_iff 5 T p).mpr ⟨pol, hsubp⟩))))
          · exact List.mem_append.mpr (Or.inr ((mem_leavesOf_iff 6 T p).mpr ⟨pol, hsubp⟩))
        have hpsurv : p ∈ survivingLeaves (singleAssign v ε) T T' :=
          (survivingLeaves_mem_iff (singleAssign v ε) hres p).mpr ⟨q, hql, hor⟩
        exact ⟨p, fun _ => ⟨List.mem_filter.mpr ⟨hpLZ, by simpa using hpsurv⟩, hor⟩⟩
      · exact ⟨[], fun h => absurd h hq⟩
    let f : Pos → Pos := fun q => Classical.choose (hch q)
    have hle := list_length_le_of_inj hLZ'_nd f (fun q₁ q₂ hq₁ hq₂ hfeq => by
      have h1 := (Classical.choose_spec (hch q₁) hq₁).2
      have h2 := (Classical.choose_spec (hch q₂) hq₂).2
      dsimp only [f] at hfeq; rw [hfeq] at h1; exact origPos_inj _ _ h1 h2) (fun q hq => (Classical.choose_spec (hch q) hq).1)
    simp only [LZ', List.length_append, leavesOf_length] at hle; omega
  open Classical in
  let LZ_exp := LZ_surv.filter (fun p => decide (IsExposed (singleAssign v ε) T p))
  open Classical in
  let LZ_unexp := LZ_surv.filter (fun p => !decide (IsExposed (singleAssign v ε) T p))
  have hpart_eu : LZ_exp.length + LZ_unexp.length = LZ_surv.length := by
    have aux : ∀ ls : List Pos, (ls.filter (fun p => decide (IsExposed (singleAssign v ε) T p))).length +
        (ls.filter (fun p => !decide (IsExposed (singleAssign v ε) T p))).length = ls.length := by
      intro ls; induction ls with | nil => simp | cons a as ih => cases h : decide (IsExposed (singleAssign v ε) T a) <;> simp [h] <;> omega
    exact aux LZ_surv
  have hunexp_le2 : LZ_unexp.length ≤ 2 := by
    have htag : ∀ p, ∃ b : Bool, p ∈ LZ_unexp → ∃ pa d q qa,
        p = pa ++ [d] ∧ q ∈ T'.leafPos ∧ origPos (singleAssign v ε) T q = some p ∧
        q = qa ++ [d] ∧
        (∀ r' ∈ T'.subtreeLeaves (qa ++ [!d]), ∃ r, origPos (singleAssign v ε) T r' = some r ∧ r ∈ T.subtreeLeaves (pa ++ [!d])) ∧
        (qa ++ [!d] <+: if b then u₂ else u₁) := by
      intro p; by_cases hp : p ∈ LZ_unexp
      · have hp_surv_mem := (List.mem_filter.mp hp).1
        have hp_not_exp : ¬ IsExposed (singleAssign v ε) T p := by
          have h2 := (List.mem_filter.mp hp).2; simp at h2; exact h2
        have hpLZ : p ∈ LZ := (List.mem_filter.mp hp_surv_mem).1
        have hp_surv : p ∈ survivingLeaves (singleAssign v ε) T T' := by
          have := (List.mem_filter.mp hp_surv_mem).2; simpa using this
        rcases (survivingLeaves_mem_iff (singleAssign v ε) hres p).mp hp_surv with ⟨q, hq, horq⟩
        rcases exposed_or_unexposed (singleAssign v ε) hres hge2 hq horq with hexp | ⟨pa, d, S, S', hpd, hsib, hSr⟩
        · exact absurd hexp hp_not_exp
        · obtain ⟨qa, hqeq, _, hsub_sib', hsub_orig, _, _⟩ :=
            unexposed_leaf_spec (singleAssign v ε) hres hq horq hpd hsib hSr
          have hne_sl : 1 ≤ (T'.subtreeLeaves (qa ++ [!d])).length := by
            rw [subtreeLeaves_length hsub_sib']; exact S'.size_pos
          cases hsl : T'.subtreeLeaves (qa ++ [!d]) with
          | nil => simp [hsl] at hne_sl
          | cons r' _ =>
            have hr' : r' ∈ T'.subtreeLeaves (qa ++ [!d]) := by simp [hsl]
            obtain ⟨r, horr', hr_in_Bp⟩ := hsub_orig r' hr'
            have hr'leaf : r' ∈ T'.leafPos := ((mem_subtreeLeaves_iff T' _ r').mp hr').1
            rcases hLZ_memZ p hpLZ with ⟨zp, polp, hzp, hsubp⟩
            have hr'notZ : ∀ z : Fin 7, z = 4 ∨ z = 5 ∨ z = 6 → r' ∉ T'.leavesOf z := by
              intro z hz hr'z
              rcases (mem_leavesOf_iff z T' r').mp hr'z with ⟨polr, hsubr'⟩
              rcases origPos_leaf (singleAssign v ε) hres hr'leaf with ⟨r₂, v₂, pol₂, hor₂, _, hsubq₂, hsubr₂, _⟩
              rw [horr'] at hor₂; cases hor₂; rw [hsubr'] at hsubq₂; cases hsubq₂
              have hf := hnoZ p pa d S ((mem_leafPos_iff T p).mpr ⟨zp, polp, hsubp⟩) hpd
                ⟨zp, by simp [varAt, hsubp], by rcases hzp with rfl | rfl | rfl <;> rfl⟩ hsib r hr_in_Bp z (by simp [varAt, hsubr₂])
              rcases hz with rfl | rfl | rfl <;> cases hf
            have hq_not_u : ∀ (u : Pos) (τ : Formula (Fin 7)), T'.subAt u = some τ →
                (∀ z, z = 4 ∨ z = 5 ∨ z = 6 → τ.varCount z = 0) → q ∉ T'.subtreeLeaves u := by
              intro u τ hsu hno hqu
              rcases (mem_subtreeLeaves_iff T' u q).mp hqu with ⟨_, ⟨t, ht⟩⟩
              rcases origPos_leaf (singleAssign v ε) hres hq with ⟨p', v', pol', hor', _, hsubq', hsubp', _⟩
              rw [horq] at hor'; cases hor'; rw [hsubp] at hsubp'; cases hsubp'
              rw [← ht, subAt_append, hsu] at hsubq'
              have hpos := List.length_pos_of_mem ((mem_leavesOf_iff zp τ t).mpr ⟨polp, hsubq'⟩)
              rw [leavesOf_length, hno zp hzp] at hpos; omega
            rcases hall_nonZ r' hr'leaf hr'notZ with hr'u1 | hr'u2
            · have hpref := sib_prefix_of_shared_leaf (hqeq ▸ hq) hr' hr'u1
                (hqeq ▸ hq_not_u u₁ τ₁ hsu₁ (fun z hz => (hτ_noZ z hz).1))
              exact ⟨false, fun _ => ⟨pa, d, q, qa, hpd, hq, horq, hqeq, hsub_orig, hpref⟩⟩
            · have hpref := sib_prefix_of_shared_leaf (hqeq ▸ hq) hr' hr'u2
                (hqeq ▸ hq_not_u u₂ τ₂ hsu₂ (fun z hz => (hτ_noZ z hz).2))
              exact ⟨true, fun _ => ⟨pa, d, q, qa, hpd, hq, horq, hqeq, hsub_orig, hpref⟩⟩
      · exact ⟨false, fun h => absurd h hp⟩
    let tag : Pos → Bool := fun p => Classical.choose (htag p)
    have hinj : ∀ p₁ ∈ LZ_unexp, ∀ p₂ ∈ LZ_unexp, tag p₁ = tag p₂ → p₁ = p₂ := by
      intro p₁ hp₁ p₂ hp₂ hteq
      exact Classical.byContradiction fun hne => by
        rcases Classical.choose_spec (htag p₁) hp₁ with ⟨pa₁, d₁, q₁, qa₁, hpd₁, _, _, _, hsub₁, hpref₁⟩
        rcases Classical.choose_spec (htag p₂) hp₂ with ⟨pa₂, d₂, q₂, qa₂, hpd₂, _, _, _, hsub₂, hpref₂⟩
        dsimp only [tag] at hteq; rw [hteq] at hpref₁
        have hex_leaf : ∃ r', r' ∈ T'.subtreeLeaves (if tag p₂ then u₂ else u₁) := by
          cases tag p₂
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hpos : 1 ≤ (T'.subtreeLeaves u₁).length := by rw [subtreeLeaves_length hsu₁]; omega
            cases hl : T'.subtreeLeaves u₁ with | nil => simp [hl] at hpos | cons r' _ => exact ⟨r', by simp⟩
          · simp only [↓reduceIte]
            have hpos : 1 ≤ (T'.subtreeLeaves u₂).length := by rw [subtreeLeaves_length hsu₂]; omega
            cases hl : T'.subtreeLeaves u₂ with | nil => simp [hl] at hpos | cons r' _ => exact ⟨r', by simp⟩
        rcases hex_leaf with ⟨r', hr'⟩
        have hr'1 : r' ∈ T'.subtreeLeaves (qa₁ ++ [!d₁]) := by
          rw [mem_subtreeLeaves_iff] at hr' ⊢; exact ⟨hr'.1, prefix_trans hpref₁ hr'.2⟩
        have hr'2 : r' ∈ T'.subtreeLeaves (qa₂ ++ [!d₂]) := by
          rw [mem_subtreeLeaves_iff] at hr' ⊢; exact ⟨hr'.1, prefix_trans hpref₂ hr'.2⟩
        obtain ⟨r₁, hor₁, hr₁Bp⟩ := hsub₁ r' hr'1
        obtain ⟨r₂, hor₂, hr₂Bp⟩ := hsub₂ r' hr'2
        rw [hor₁] at hor₂; cases hor₂
        rcases hLZ_memZ p₁ (List.mem_filter.mp (List.mem_filter.mp hp₁).1).1 with ⟨z₁, pol₁, hz₁, hs₁⟩
        rcases hLZ_memZ p₂ (List.mem_filter.mp (List.mem_filter.mp hp₂).1).1 with ⟨z₂, pol₂, hz₂, hs₂⟩
        have hin := (lemma5_block_parents_incomp (fun w => w == 4 || w == 5 || w == 6) hnoZ
          ((mem_leafPos_iff T p₁).mpr ⟨z₁, pol₁, hs₁⟩) ((mem_leafPos_iff T p₂).mpr ⟨z₂, pol₂, hs₂⟩)
          hne hpd₁ hpd₂
          ⟨z₁, by simp [varAt, hs₁], by rcases hz₁ with rfl | rfl | rfl <;> rfl⟩
          ⟨z₂, by simp [varAt, hs₂], by rcases hz₂ with rfl | rfl | rfl <;> rfl⟩).2
        exact subtreeLeaves_disjoint_of_incomp T hin r₁ hr₁Bp hr₂Bp
    have hLZ_unexp_nd : LZ_unexp.Nodup := list_nodup_filter (list_nodup_filter hLZ_nd _) _
    have hle := list_length_le_of_inj hLZ_unexp_nd tag (fun a b ha hb h => hinj a ha b hb h)
      (fun p _ => by cases tag p <;> simp : ∀ p ∈ LZ_unexp, tag p ∈ [false, true])
    simpa using hle
  have hexp_le2 : LZ_exp.length ≤ 2 := by
    let allowed := (T.leavesOf v).filter (· != sv)
    have hallow_len : allowed.length = 2 := by
      have hsv_in_v : sv ∈ T.leavesOf v := (List.mem_filter.mp hsv_abs).1
      have aux : ∀ ls : List Pos, ls.Nodup → sv ∈ ls → (ls.filter (· != sv)).length + 1 = ls.length := by
        intro ls hnd hm; induction ls with
        | nil => cases hm
        | cons a as ih =>
          rcases List.nodup_cons.mp hnd with ⟨ha, hnd'⟩
          rcases List.mem_cons.mp hm with rfl | hm'
          · have hnot : ∀ b ∈ as, (b != sv) = true := fun b hb => by
              simp only [bne_iff_ne]; intro h; subst h; exact ha hb
            have hf : as.filter (· != sv) = as := List.filter_eq_self.mpr hnot
            simp [hf]
          · have hne : a ≠ sv := fun h => ha (h ▸ hm')
            have := ih hnd' hm'
            simp [hne]; omega
      have := aux (T.leavesOf v) (T.leavesOf_nodup v) hsv_in_v
      rw [leavesOf_length, hcv] at this
      change ((T.leavesOf v).filter (· != sv)).length = 2; omega
    have hle := lemma7_exposed_le_filtered hres LZ_exp
      (list_nodup_filter (list_nodup_filter hLZ_nd _) _)
      (fun p hp => by have := (List.mem_filter.mp (List.mem_filter.mp hp).1).2; simpa using this)
      (fun p hp => by have := (List.mem_filter.mp hp).2; simp at this; exact this)
      allowed (fun p hp pa d S b hpd hsib hconst => by
        obtain ⟨r₀, hr₀⟩ := exists_var_leaf_of_restrict_inl hconst
        rcases (mem_leavesOf_iff v S r₀).mp hr₀ with ⟨pol, hSr₀⟩
        let r := (pa ++ [!d]) ++ r₀
        have hr_in_sib : r ∈ T.subtreeLeaves (pa ++ [!d]) := by
          rw [mem_subtreeLeaves_iff]
          exact ⟨(mem_leafPos_iff T r).mpr ⟨v, pol, by rw [subAt_append, hsib]; exact hSr₀⟩, ⟨r₀, rfl⟩⟩
        have hr_in_v : r ∈ T.leavesOf v :=
          (mem_leavesOf_iff v T r).mpr ⟨pol, by rw [subAt_append, hsib]; exact hSr₀⟩
        have hr_ne_sv : r ≠ sv := by
          rcases hsingle sv hsv_abs with ⟨pav, dv, wz, polz, hpdv, hsibv, _⟩
          intro hreq
          rw [hpdv, sibPos_append] at hsib_sv; cases hsib_sv
          by_cases heq : pa ++ [!d] = pav ++ [dv]
          · have hpsz : p = pav ++ [!dv] := by
              have h1 : sibPos p = some (pa ++ [!d]) := by rw [hpd, sibPos_append]
              have h2 : sibPos (pav ++ [!dv]) = some (pav ++ [dv]) := by rw [sibPos_append]; simp
              exact sibPos_inj h1 (heq ▸ h2)
            have hpsurv : p ∈ survivingLeaves (singleAssign v ε) T T' := by
              have := (List.mem_filter.mp (List.mem_filter.mp hp).1).2; simpa using this
            have hdel_sz : pav ++ [!dv] ∉ survivingLeaves (singleAssign v ε) T T' :=
              hnot_surv _ (List.mem_append.mpr (Or.inr (List.mem_filterMap.mpr ⟨pav ++ [dv], hpdv ▸ hsv_abs, by rw [sibPos_append]⟩)))
            exact hdel_sz (hpsz ▸ hpsurv)
          · have hpref_r : pa ++ [!d] <+: pav ++ [dv] := by rw [← hpdv, ← hreq]; exact ⟨r₀, rfl⟩
            have hpar : pa ++ [!d] <+: pav := prefix_parent_of_strict_prefix hpref_r heq
            have hsz_in : pav ++ [!dv] ∈ T.subtreeLeaves (pa ++ [!d]) :=
              (mem_subtreeLeaves_iff T _ _).mpr ⟨(mem_leafPos_iff T _).mpr ⟨wz, polz, hsibv⟩, prefix_trans hpar ⟨[!dv], rfl⟩⟩
            rcases hLZ_memZ p (List.mem_filter.mp (List.mem_filter.mp hp).1).1 with ⟨zp, polp, hzp, hsubp⟩
            rcases hLZ_memZ (pav ++ [!dv]) hsz_LZ with ⟨zz, _, hzz, hsubzz⟩
            have hf := hnoZ p pa d S ((mem_leafPos_iff T p).mpr ⟨zp, polp, hsubp⟩) hpd
              ⟨zp, by simp [varAt, hsubp], by rcases hzp with rfl | rfl | rfl <;> rfl⟩ hsib
              (pav ++ [!dv]) hsz_in zz (by simp [varAt, hsubzz])
            rcases hzz with rfl | rfl | rfl <;> cases hf
        exact ⟨r, hr_in_sib, List.mem_filter.mpr ⟨hr_in_v, by simp [hr_ne_sv]⟩⟩)
    omega
  omega



theorem k7_shape4_tight_blk {T : Formula (Fin 7)} (hT : T.eval = k7)
    (hmin : T.size = formulaSize k7) (hsz : T.size = 16)
    (hc0 : T.varCount 0 = 2)
    (hc1 : T.varCount 1 = 2) (hc2 : T.varCount 2 = 2) (hc3 : T.varCount 3 = 3)
    (hc4 : T.varCount 4 = 2) (hc5 : T.varCount 5 = 2) (hc6 : T.varCount 6 = 3)
    (v : Fin 7) (hv : v = 3 ∨ v = 6) :
    ∃ (ε : Bool) (T' : Formula (Fin 7)),
      T.restrict (singleAssign v ε) = .inr T' ∧ T'.size = 11 ∧
      ((T.leavesOf v).filter (fun p => T.absorbVal p == some ε)).length = 2 ∧
      (∀ p ∈ (T.leavesOf v).filter (fun p => T.absorbVal p == some ε),
        ∃ pa d w polw, p = pa ++ [d] ∧ T.subAt (pa ++ [!d]) = some (.lit w polw) ∧
          (if v = 3 then (w = 4 ∨ w = 5 ∨ w = 6) else (w = 1 ∨ w = 2 ∨ w = 3))) ∧
      (∀ r ∈ T.leafPos, r ∉ T.leavesOf v ++ ((T.leavesOf v).filter (fun p => T.absorbVal p == some ε)).filterMap sibPos →
        r ∈ survivingLeaves (singleAssign v ε) T T') ∧
      (∃ u₁ u₂ : Pos, ∃ τ₁ τ₂ : Formula (Fin 7),
        Incomp u₁ u₂ ∧ T'.subAt u₁ = some τ₁ ∧ T'.subAt u₂ = some τ₂ ∧
        τ₁.size = 3 ∧ τ₂.size = 3 ∧
        τ₁.varCount 0 = 1 ∧ τ₂.varCount 0 = 1 ∧
        (if v = 3 then
          τ₁.varCount 1 = 1 ∧ τ₁.varCount 2 = 1 ∧ τ₂.varCount 1 = 1 ∧ τ₂.varCount 2 = 1 ∧
          (∀ z : Fin 7, z = 4 ∨ z = 5 ∨ z = 6 → τ₁.varCount z = 0 ∧ τ₂.varCount z = 0)
        else
          τ₁.varCount 4 = 1 ∧ τ₁.varCount 5 = 1 ∧ τ₂.varCount 4 = 1 ∧ τ₂.varCount 5 = 1 ∧
          (∀ y : Fin 7, y = 1 ∨ y = 2 ∨ y = 3 → τ₁.varCount y = 0 ∧ τ₂.varCount y = 0))) := by
  have hge2 : 2 ≤ T.size := by omega
  have hv0 : v ≠ 0 := by rcases hv with rfl | rfl <;> decide
  have hcv : T.varCount v = 3 := by rcases hv with rfl | rfl <;> assumption
  obtain ⟨ε, habs_ge2⟩ := exists_maj_absorb_of_count3 hge2 v hcv
  obtain ⟨T', T6, hres, hT6eq, hT6eval, hT6sz, hT6c0, hT6vc⟩ := k7_restrict_var_to_j6 T hT v hv0 ε
  have h11 : 11 ≤ T'.size := by
    have := formulaSize_le T6 hT6eval
    cases ε <;> simp [j6_formula_size, j6d_formula_size] at this <;> omega
  have hbound := lemma1_restrict_size_le_of_val k7_not_const hT hmin hge2 v ε hres
  have hsum_ge := sibSum_ge_len hge2 ((T.leavesOf v).filter (fun p => T.absorbVal p == some ε))
    (fun p hp => (List.mem_filter.mp (List.mem_filter.mp hp).1).1)
  have habs_eq2 : ((T.leavesOf v).filter (fun p => T.absorbVal p == some ε)).length = 2 := by
    have := Nat.le_trans (Nat.add_le_add_left hsum_ge (T'.size + T.varCount v)) hbound; omega
  have hT'11 : T'.size = 11 := by
    have := Nat.le_trans (Nat.add_le_add_left hsum_ge (T'.size + T.varCount v)) hbound; omega
  obtain ⟨hsingle, _, _, hnot_surv, hsurv_rest⟩ :=
    tight_single_restrict_spec k7_not_const hT hmin hge2 v ε hres (by omega)
  have hT6_cnts : T6.varCount 0 = 2 ∧ T6.varCount 1 = 2 ∧ T6.varCount 2 = 2 ∧
      (∃ u₁ u₂ τ₁' τ₂', Incomp u₁ u₂ ∧ T6.subAt u₁ = some τ₁' ∧ T6.subAt u₂ = some τ₂' ∧
        τ₁'.size = 3 ∧ τ₂'.size = 3 ∧
        τ₁'.varCount 0 = 1 ∧ τ₁'.varCount 1 = 1 ∧ τ₁'.varCount 2 = 1 ∧
        τ₂'.varCount 0 = 1 ∧ τ₂'.varCount 1 = 1 ∧ τ₂'.varCount 2 = 1 ∧
        (∀ z : Fin 6, 3 ≤ z.val → τ₁'.varCount z = 0 ∧ τ₂'.varCount z = 0)) := by
    cases ε
    · simp only [Bool.false_eq_true, ↓reduceIte] at hT6eval
      obtain ⟨c0, c1, c2, _⟩ := j6_min_counts T6 hT6eval (by omega)
      obtain ⟨u₁, u₂, τ₁', τ₂', hin, hs1, hs2, h1, h2, a1, b1, d1, a2, b2, d2, hnoZ⟩ :=
        lemma6_j6_triples T6 hT6eval (by omega)
      exact ⟨c0, c1, c2, u₁, u₂, τ₁', τ₂', hin, hs1, hs2, h1, h2, a1, b1, d1, a2, b2, d2, hnoZ⟩
    · simp only [↓reduceIte] at hT6eval
      have hTd : T6.dual.eval = j6 := funext fun env => by simp [eval_dual, hT6eval, fnDual]
      obtain ⟨c0, c1, c2, _⟩ := j6_min_counts T6.dual hTd (by simp; omega)
      simp only [varCount_dual] at c0 c1 c2
      obtain ⟨u₁, u₂, τ₁', τ₂', hin, hs1, hs2, h1, h2, a1, b1, d1, a2, b2, d2, hnoZ⟩ :=
        lemma6_j6d_triples T6 hT6eval (by omega)
      exact ⟨c0, c1, c2, u₁, u₂, τ₁', τ₂', hin, hs1, hs2, h1, h2, a1, b1, d1, a2, b2, d2, hnoZ⟩
  rcases hT6_cnts with ⟨h6c0, h6c1, h6c2, u₁, u₂, τ₁', τ₂', hin, hs1, hs2, hsz1, hsz2,
    a1, b1, d1, a2, b2, d2, hnoZ⟩
  have hdel_opp : ∀ p ∈ (T.leavesOf v).filter (fun p => T.absorbVal p == some ε),
      ∃ pa d w polw, p = pa ++ [d] ∧ T.subAt (pa ++ [!d]) = some (.lit w polw) ∧
      (if v = 3 then (w = 4 ∨ w = 5 ∨ w = 6) else (w = 1 ∨ w = 2 ∨ w = 3)) := by
    intro p hp
    rcases hsingle p hp with ⟨pa, d, w, polw, hpd, hsib, hwv⟩
    have hdel_sib : pa ++ [!d] ∉ survivingLeaves (singleAssign v ε) T T' :=
      hnot_surv _ (List.mem_append.mpr (Or.inr (List.mem_filterMap.mpr ⟨p, hp, by rw [hpd, sibPos_append]⟩)))
    have hdrop := varCount_drop_one_of_deleted hres ((mem_leavesOf_iff w T _).mpr ⟨polw, hsib⟩) hdel_sib
    have hw0 : w ≠ 0 := by intro h; subst h; omega
    refine ⟨pa, d, w, polw, hpd, hsib, ?_⟩
    rcases hv with rfl | rfl
    · simp only [↓reduceIte]
      have hw1 : w ≠ 1 := by intro h; subst h; have := hT6vc 1 (by decide); simp [k7RestrictProj] at this; omega
      have hw2 : w ≠ 2 := by intro h; subst h; have := hT6vc 2 (by decide); simp [k7RestrictProj] at this; omega
      fin_cases w <;> simp_all
    · simp only [show (6 : Fin 7) ≠ 3 by decide, ↓reduceIte]
      have hw4 : w ≠ 4 := by intro h; subst h; have := hT6vc 4 (by decide); simp [k7RestrictProj] at this; omega
      have hw5 : w ≠ 5 := by intro h; subst h; have := hT6vc 5 (by decide); simp [k7RestrictProj] at this; omega
      fin_cases w <;> simp_all
  have hsubAt_mv : ∀ (S : Formula (Fin 7)) (q : Pos),
      (S.mapVars (k7RestrictProj v) (fun _ => false)).subAt q =
        (S.subAt q).map (fun F => F.mapVars (k7RestrictProj v) (fun _ => false)) := by
    intro S q; induction S generalizing q with
    | lit _ _ => cases q <;> simp [mapVars, subAt]
    | node _ l r ihl ihr => cases q with | nil => simp [mapVars, subAt] | cons d q' => cases d <;> simp [mapVars, subAt, ihl, ihr]
  rw [hT6eq, hsubAt_mv] at hs1 hs2
  rcases Option.map_eq_some_iff.mp hs1 with ⟨τ₁, hsu₁, rfl⟩
  rcases Option.map_eq_some_iff.mp hs2 with ⟨τ₂, hsu₂, rfl⟩
  simp only [size_mapVars] at hsz1 hsz2
  have hT'v0 : T'.varCount v = 0 :=
    varCount_restrict_eq_zero_of_some (singleAssign v ε) v ε (by simp [singleAssign]) T T' hres
  have hτv0 : ∀ (u : Pos) (τ : Formula (Fin 7)), T'.subAt u = some τ → τ.varCount v = 0 := by
    intro u τ hsu
    cases Nat.eq_zero_or_pos (τ.varCount v) with
    | inl h0 => exact h0
    | inr hpos =>
      exfalso; rw [← leavesOf_length] at hpos
      cases hl : τ.leavesOf v with
      | nil => simp [hl] at hpos
      | cons t _ =>
        rcases (mem_leavesOf_iff v τ t).mp (by simp [hl]) with ⟨pol, hst⟩
        have hmem : u ++ t ∈ T'.leavesOf v := (mem_leavesOf_iff v T' _).mpr ⟨pol, by rw [subAt_append, hsu]; exact hst⟩
        have := List.length_pos_of_mem hmem; rw [leavesOf_length, hT'v0] at this; omega
  have hτ1v0 := hτv0 u₁ τ₁ hsu₁; have hτ2v0 := hτv0 u₂ τ₂ hsu₂
  have hvc_pull : ∀ (τ : Formula (Fin 7)), τ.varCount v = 0 → ∀ w : Fin 7, w ≠ v →
      (τ.mapVars (k7RestrictProj v) (fun _ => false)).varCount (k7RestrictProj v w) = τ.varCount w := by
    intro τ h0 w hw
    induction τ with
    | lit u pol =>
      rcases hv with rfl | rfl <;> fin_cases w <;> (try exact absurd rfl hw) <;>
        fin_cases u <;> simp [mapVars, varCount, k7RestrictProj] at h0 ⊢
    | node _ l r ihl ihr => simp only [varCount] at h0; simp [mapVars, varCount, ihl (by omega), ihr (by omega)]
  have h01 : τ₁.varCount 0 = 1 := by
    rcases hv with rfl | rfl
    · have := hvc_pull τ₁ hτ1v0 0 (by decide); simp only [k7RestrictProj, fin_val_0, fin_val_3] at this; rw [← this]; exact a1
    · have := hvc_pull τ₁ hτ1v0 0 (by decide); simp only [k7RestrictProj, fin_val_0, fin_val_6] at this; rw [← this]; exact a1
  have h02 : τ₂.varCount 0 = 1 := by
    rcases hv with rfl | rfl
    · have := hvc_pull τ₂ hτ2v0 0 (by decide); simp only [k7RestrictProj, fin_val_0, fin_val_3] at this; rw [← this]; exact a2
    · have := hvc_pull τ₂ hτ2v0 0 (by decide); simp only [k7RestrictProj, fin_val_0, fin_val_6] at this; rw [← this]; exact a2
  refine ⟨ε, T', hres, hT'11, habs_eq2, hdel_opp, hsurv_rest, u₁, u₂, τ₁, τ₂, hin, hsu₁, hsu₂, hsz1, hsz2, h01, h02, ?_⟩
  rcases hv with rfl | rfl
  · simp only [↓reduceIte]
    have p11 := hvc_pull τ₁ hτ1v0 1 (by decide); have p12 := hvc_pull τ₁ hτ1v0 2 (by decide)
    have p21 := hvc_pull τ₂ hτ2v0 1 (by decide); have p22 := hvc_pull τ₂ hτ2v0 2 (by decide)
    simp only [k7RestrictProj, fin_val_1, fin_val_2, fin_val_3] at p11 p12 p21 p22
    refine ⟨by rw [← p11]; exact b1, by rw [← p12]; exact d1, by rw [← p21]; exact b2, by rw [← p22]; exact d2, fun z hz => ?_⟩
    have pz1 := hvc_pull τ₁ hτ1v0 z (by rcases hz with rfl | rfl | rfl <;> decide)
    have pz2 := hvc_pull τ₂ hτ2v0 z (by rcases hz with rfl | rfl | rfl <;> decide)
    have hge3 : 3 ≤ (k7RestrictProj 3 z).val := by rcases hz with rfl | rfl | rfl <;> decide
    have ⟨h1, h2⟩ := hnoZ (k7RestrictProj 3 z) hge3
    exact ⟨by rw [← pz1]; exact h1, by rw [← pz2]; exact h2⟩
  · simp only [show (6 : Fin 7) ≠ 3 by decide, ↓reduceIte]
    have p14 := hvc_pull τ₁ hτ1v0 4 (by decide); have p15 := hvc_pull τ₁ hτ1v0 5 (by decide)
    have p24 := hvc_pull τ₂ hτ2v0 4 (by decide); have p25 := hvc_pull τ₂ hτ2v0 5 (by decide)
    simp only [k7RestrictProj, fin_val_4, fin_val_5, fin_val_6] at p14 p15 p24 p25
    refine ⟨by rw [← p14]; exact b1, by rw [← p15]; exact d1, by rw [← p24]; exact b2, by rw [← p25]; exact d2, fun y hy => ?_⟩
    have py1 := hvc_pull τ₁ hτ1v0 y (by rcases hy with rfl | rfl | rfl <;> decide)
    have py2 := hvc_pull τ₂ hτ2v0 y (by rcases hy with rfl | rfl | rfl <;> decide)
    have hge3 : 3 ≤ (k7RestrictProj 6 y).val := by rcases hy with rfl | rfl | rfl <;> decide
    have ⟨h1, h2⟩ := hnoZ (k7RestrictProj 6 y) hge3
    exact ⟨by rw [← py1]; exact h1, by rw [← py2]; exact h2⟩



theorem k7_shape4_no_cherry_3w {T T6' : Formula (Fin 7)} {ε6 : Bool}
    (hres6 : T.restrict (singleAssign 6 ε6) = .inr T6')
    (hdel6_Y : ∀ p ∈ (T.leavesOf 6).filter (fun p => T.absorbVal p == some ε6),
      ∃ pa d w polw, p = pa ++ [d] ∧ T.subAt (pa ++ [!d]) = some (.lit w polw) ∧ (w = 1 ∨ w = 2 ∨ w = 3))
    (hsurv6 : ∀ r ∈ T.leafPos, r ∉ T.leavesOf 6 ++ ((T.leavesOf 6).filter (fun p => T.absorbVal p == some ε6)).filterMap sibPos →
      r ∈ survivingLeaves (singleAssign 6 ε6) T T6')
    {v₁ v₂ : Pos} {σ₁ σ₂ : Formula (Fin 7)} (hvin12 : Incomp v₁ v₂)
    (hsv₁ : T6'.subAt v₁ = some σ₁) (hsv₂ : T6'.subAt v₂ = some σ₂)
    (hσ₁sz : σ₁.size = 3) (hσ₂sz : σ₂.size = 3)
    (hσ₁3 : σ₁.varCount 3 = 0) (hσ₂3 : σ₂.varCount 3 = 0)
    {w : Fin 7} (hw : w = 4 ∨ w = 5) (hcw : T.varCount w = 2)
    (hσ₁w : σ₁.varCount w = 1) (hσ₂w : σ₂.varCount w = 1)
    {p pa : Pos} {d polp polw : Bool}
    (hsubp : T.subAt p = some (.lit 3 polp)) (hpd : p = pa ++ [d])
    (hsib : T.subAt (pa ++ [!d]) = some (.lit w polw)) :
    False := by
  have hw6 : w ≠ 6 := by rcases hw with rfl | rfl <;> decide
  have hwNotY : ¬ (w = 1 ∨ w = 2 ∨ w = 3) := by rcases hw with rfl | rfl <;> decide
  have hp_surv6 : p ∈ survivingLeaves (singleAssign 6 ε6) T T6' := by
    refine hsurv6 p ((mem_leafPos_iff T p).mpr ⟨3, polp, hsubp⟩) ?_
    intro hm; rcases List.mem_append.mp hm with h6 | hds
    · rcases (mem_leavesOf_iff 6 T p).mp h6 with ⟨_, hs⟩; rw [hsubp] at hs; cases hs
    · rcases List.mem_filterMap.mp hds with ⟨p6, hp6, hsp6⟩
      have hsp_p : sibPos p = some (pa ++ [!d]) := by rw [hpd, sibPos_append]
      rcases hdel6_Y p6 hp6 with ⟨pa6, d6, _, _, hpd6, _, _⟩
      rw [hpd6, sibPos_append] at hsp6; cases hsp6
      have h1 : sibPos (pa6 ++ [!d6]) = some p6 := by rw [hpd6, sibPos_append]; simp
      rw [hsp_p] at h1; cases h1
      rcases (mem_leavesOf_iff 6 T (pa ++ [!d])).mp (List.mem_filter.mp hp6).1 with ⟨_, hs6⟩
      rw [hsib] at hs6; cases hs6; exact hw6 rfl
  have hs_surv6 : pa ++ [!d] ∈ survivingLeaves (singleAssign 6 ε6) T T6' := by
    refine hsurv6 (pa ++ [!d]) ((mem_leafPos_iff T _).mpr ⟨w, polw, hsib⟩) ?_
    intro hm; rcases List.mem_append.mp hm with h6 | hds
    · rcases (mem_leavesOf_iff 6 T _).mp h6 with ⟨_, hs⟩
      rw [hsib] at hs; injection hs with heq; injection heq with hw6eq _; exact hw6 hw6eq
    · rcases List.mem_filterMap.mp hds with ⟨p6, hp6, hsp6⟩
      rcases hdel6_Y p6 hp6 with ⟨pa6, d6, w6, _, hpd6, hsib6, hw6Y⟩
      rw [hpd6, sibPos_append] at hsp6; injection hsp6 with hpeq
      rw [← hpeq] at hsib; rw [hsib6] at hsib; injection hsib with heq; injection heq with hw6eq _; subst hw6eq
      exact hwNotY hw6Y
  rcases (survivingLeaves_mem_iff (singleAssign 6 ε6) hres6 p).mp hp_surv6 with ⟨qp, hqp, horp⟩
  rcases (survivingLeaves_mem_iff (singleAssign 6 ε6) hres6 _).mp hs_surv6 with ⟨qs, hqs, hors⟩
  obtain ⟨qa, hqpeq, hqseq, _, _, _, _⟩ :=
    cherry_preserved_of_both_survive (singleAssign 6 ε6) hres6 hqp hqs (hpd ▸ horp) hors
  have hqs_w : qs ∈ T6'.leavesOf w := by
    rcases origPos_leaf (singleAssign 6 ε6) hres6 hqs with ⟨p', v', pol', hor', _, hsubq', hsubp', _⟩
    rw [hors] at hor'; cases hor'; rw [hsib] at hsubp'; cases hsubp'
    exact (mem_leavesOf_iff w T6' qs).mpr ⟨polw, hsubq'⟩
  have hqp_3 : qp ∈ T6'.leavesOf 3 := by
    rcases origPos_leaf (singleAssign 6 ε6) hres6 hqp with ⟨p', v', pol', hor', _, hsubq', hsubp', _⟩
    rw [horp] at hor'; cases hor'; rw [hsubp] at hsubp'; cases hsubp'
    exact (mem_leavesOf_iff 3 T6' qp).mpr ⟨polp, hsubq'⟩
  have hqs_in_v : qs ∈ T6'.subtreeLeaves v₁ ∨ qs ∈ T6'.subtreeLeaves v₂ := by
    exact Classical.byContradiction fun hnot => by
      have hwle : T6'.varCount w ≤ 2 := by have := varCount_restrict_le (singleAssign 6 ε6) w T T6' hres6; omega
      let l1 := (σ₁.leavesOf w).map (v₁ ++ ·)
      let l2 := (σ₂.leavesOf w).map (v₂ ++ ·)
      have hnd1 : l1.Nodup := list_nodup_map (fun _ _ h => List.append_cancel_left h) (σ₁.leavesOf_nodup w)
      have hnd2 : l2.Nodup := list_nodup_map (fun _ _ h => List.append_cancel_left h) (σ₂.leavesOf_nodup w)
      have hnd12 : (l1 ++ l2).Nodup := list_nodup_append hnd1 hnd2 (fun r hr1 hr2 => by
        rcases List.mem_map.mp hr1 with ⟨t₁, _, rfl⟩; rcases List.mem_map.mp hr2 with ⟨t₂, _, heq⟩
        rcases prefix_comparable_of_common_desc ⟨t₁, rfl⟩ ⟨t₂, heq⟩ with h | h
        · exact hvin12.1 h
        · exact hvin12.2 h)
      have hqs_not12 : qs ∉ l1 ++ l2 := by
        intro hm; rcases List.mem_append.mp hm with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨t, _, rfl⟩; exact hnot (Or.inl ((mem_subtreeLeaves_iff T6' v₁ _).mpr ⟨hqs, ⟨t, rfl⟩⟩))
        · rcases List.mem_map.mp h2 with ⟨t, _, rfl⟩; exact hnot (Or.inr ((mem_subtreeLeaves_iff T6' v₂ _).mpr ⟨hqs, ⟨t, rfl⟩⟩))
      have hle := list_length_le_of_subset_nodup (List.nodup_cons.mpr ⟨hqs_not12, hnd12⟩) (fun r hr => by
        rcases List.mem_cons.mp hr with rfl | hr12
        · exact hqs_w
        · rcases List.mem_append.mp hr12 with h1 | h2
          · rcases List.mem_map.mp h1 with ⟨t, ht, rfl⟩
            rcases (mem_leavesOf_iff w σ₁ t).mp ht with ⟨pol, hs⟩
            exact (mem_leavesOf_iff w T6' _).mpr ⟨pol, by rw [subAt_append, hsv₁]; exact hs⟩
          · rcases List.mem_map.mp h2 with ⟨t, ht, rfl⟩
            rcases (mem_leavesOf_iff w σ₂ t).mp ht with ⟨pol, hs⟩
            exact (mem_leavesOf_iff w T6' _).mpr ⟨pol, by rw [subAt_append, hsv₂]; exact hs⟩)
      simp only [l1, l2, List.length_cons, List.length_append, List.length_map, leavesOf_length] at hle; omega
  have hcontra_v : ∀ (vi : Pos) (σi : Formula (Fin 7)), T6'.subAt vi = some σi → σi.size = 3 → σi.varCount 3 = 0 →
      qs ∈ T6'.subtreeLeaves vi → False := by
    intro vi σi hsvi hσsz hσ3 hqsv
    have hne_vi : vi ≠ qa ++ [!d] := by
      intro h; rw [h] at hsvi
      rcases (mem_leavesOf_iff w T6' qs).mp hqs_w with ⟨_, hsubqs⟩
      rw [hqseq] at hsubqs; rw [hsubqs] at hsvi; cases hsvi; simp [size] at hσsz
    have hpref := ((mem_subtreeLeaves_iff T6' vi qs).mp hqsv).2
    have hpar : vi <+: qa := prefix_parent_of_strict_prefix (hqseq ▸ hpref) hne_vi
    have hqp_in : qp ∈ T6'.subtreeLeaves vi :=
      (mem_subtreeLeaves_iff T6' vi qp).mpr ⟨hqp, prefix_trans hpar ⟨[d], hqpeq.symm⟩⟩
    rcases (mem_subtreeLeaves_iff T6' vi qp).mp hqp_in with ⟨_, ⟨t, ht⟩⟩
    rcases (mem_leavesOf_iff 3 T6' qp).mp hqp_3 with ⟨pol, hsubqp⟩
    rw [← ht, subAt_append, hsvi] at hsubqp
    have hpos := List.length_pos_of_mem ((mem_leavesOf_iff 3 σi t).mpr ⟨pol, hsubqp⟩)
    rw [leavesOf_length, hσ3] at hpos; omega
  rcases hqs_in_v with h1 | h2
  · exact hcontra_v v₁ σ₁ hsv₁ hσ₁sz hσ₁3 h1
  · exact hcontra_v v₂ σ₂ hsv₂ hσ₂sz hσ₂3 h2


theorem k7_shape4_exp_from_tau {T T3' : Formula (Fin 7)} {ε3 : Bool}
    (hT : T.eval = k7) (hmin : T.size = formulaSize k7) (hsz : T.size = 16)
    (hc0 : T.varCount 0 = 2) (hc1 : T.varCount 1 = 2) (hc2 : T.varCount 2 = 2)
    (hres3 : T.restrict (singleAssign 3 ε3) = .inr T3')
    {u : Pos} {τ : Formula (Fin 7)}
    (hsu : T3'.subAt u = some τ) (hτsz : τ.size = 3)
    (h0 : τ.varCount 0 = 1) (h1 : τ.varCount 1 = 1) (h2 : τ.varCount 2 = 1) :
    ∃ q p, q ∈ T3'.subtreeLeaves u ∧ origPos (singleAssign 3 ε3) T q = some p ∧
      p ∈ survivingLeaves (singleAssign 3 ε3) T T3' ∧ IsExposed (singleAssign 3 ε3) T p ∧
      (p ∈ T.leavesOf 0 ∨ p ∈ T.leavesOf 1 ∨ p ∈ T.leavesOf 2) := by
  have hge2 : 2 ≤ T.size := by omega
  obtain ⟨pa, d, v₁, pol₁, v₂, pol₂, hs₁, hs₂⟩ := exists_cherry_in_size_three τ hτsz
  have hsubq₁ : T3'.subAt (u ++ pa ++ [d]) = some (.lit v₁ pol₁) := by rw [List.append_assoc, subAt_append, hsu]; exact hs₁
  have hsubq₂ : T3'.subAt (u ++ pa ++ [!d]) = some (.lit v₂ pol₂) := by rw [List.append_assoc, subAt_append, hsu]; exact hs₂
  have hq₁ : u ++ pa ++ [d] ∈ T3'.leafPos := (mem_leafPos_iff T3' _).mpr ⟨v₁, pol₁, hsubq₁⟩
  have hq₂ : u ++ pa ++ [!d] ∈ T3'.leafPos := (mem_leafPos_iff T3' _).mpr ⟨v₂, pol₂, hsubq₂⟩
  rcases origPos_leaf (singleAssign 3 ε3) hres3 hq₁ with ⟨p₁, v₁', pol₁', hor₁, hp₁l, hsq₁, hsp₁, _⟩
  rw [hsubq₁] at hsq₁; cases hsq₁
  rcases origPos_leaf (singleAssign 3 ε3) hres3 hq₂ with ⟨p₂, v₂', pol₂', hor₂, hp₂l, hsq₂, hsp₂, _⟩
  rw [hsubq₂] at hsq₂; cases hsq₂
  have hv_in : ∀ (v : Fin 7) (t : Pos) (pol : Bool), τ.subAt t = some (.lit v pol) → v = 0 ∨ v = 1 ∨ v = 2 := by
    intro v t pol hst
    have hpos : 1 ≤ τ.varCount v := by
      rw [← leavesOf_length]; exact List.length_pos_of_mem ((mem_leavesOf_iff v τ t).mpr ⟨pol, hst⟩)
    have hsum := varCountSum_finRange τ; simp [varCountSum, List.finRange] at hsum
    fin_cases v <;> simp_all <;> omega
  have hv₁_in := hv_in v₁ (pa ++ [d]) pol₁ hs₁
  have hv₂_in := hv_in v₂ (pa ++ [!d]) pol₂ hs₂
  have hv12 : v₁ ≠ v₂ := by
    intro heq; subst heq
    have hne_t : pa ++ [d] ≠ pa ++ [!d] := by intro h; have := List.append_cancel_left h; cases d <;> simp at this
    have h2le : 2 ≤ τ.varCount v₁ := by
      rw [← leavesOf_length]
      exact list_length_le_of_subset_nodup (by simp [hne_t] : ([pa ++ [d], pa ++ [!d]] : List Pos).Nodup)
        (fun t ht => by simp at ht; rcases ht with rfl | rfl; exact (mem_leavesOf_iff v₁ τ _).mpr ⟨pol₁, hs₁⟩; exact (mem_leavesOf_iff v₁ τ _).mpr ⟨pol₂, hs₂⟩)
    rcases hv₁_in with rfl | rfl | rfl <;> omega
  have hnot_sib : sibPos p₁ ≠ some p₂ := by
    intro hsib12
    simp only [sibPos, Option.map_eq_some_iff] at hsib12
    rcases hsib12 with ⟨⟨pa0, d0⟩, hsp0, hp2eq⟩
    rw [splitLast_eq_some_iff] at hsp0
    have hp₂_in : p₂ ∈ T.subtreeLeaves (pa0 ++ [!d0]) := (mem_subtreeLeaves_iff T _ _).mpr ⟨hp₂l, ⟨[], by simp [hp2eq]⟩⟩
    have hp₁_in : p₁ ∈ T.subtreeLeaves (pa0 ++ [d0]) := (mem_subtreeLeaves_iff T _ _).mpr ⟨hp₁l, ⟨[], by simp [hsp0]⟩⟩
    rcases hv₁_in with rfl | rfl | rfl <;> rcases hv₂_in with rfl | rfl | rfl
    · exact hv12 rfl
    · exact k7_sib_no_a_of_two hT hmin (by omega) hc0 (v := 1) (by decide) hc1
        ((mem_leavesOf_iff 1 T p₂).mpr ⟨pol₂, hsp₂⟩) hp2eq.symm (by simpa [hsp0] using hsp₁)
        (by simpa using hp₁_in) ((mem_leavesOf_iff 0 T p₁).mpr ⟨pol₁, hsp₁⟩)
    · exact k7_sib_no_a_of_two hT hmin (by omega) hc0 (v := 2) (by decide) hc2
        ((mem_leavesOf_iff 2 T p₂).mpr ⟨pol₂, hsp₂⟩) hp2eq.symm (by simpa [hsp0] using hsp₁)
        (by simpa using hp₁_in) ((mem_leavesOf_iff 0 T p₁).mpr ⟨pol₁, hsp₁⟩)
    · exact k7_sib_no_a_of_two hT hmin (by omega) hc0 (v := 1) (by decide) hc1
        ((mem_leavesOf_iff 1 T p₁).mpr ⟨pol₁, hsp₁⟩) hsp0 (hp2eq ▸ hsp₂) hp₂_in
        ((mem_leavesOf_iff 0 T p₂).mpr ⟨pol₂, hsp₂⟩)
    · exact hv12 rfl
    · exact k7_sib_no_mate_of_two hT hmin (by omega) (z₁ := 1) (z₂ := 2)
        (Or.inr ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩) (by decide) hc1 hc2
        ((mem_leavesOf_iff 1 T p₁).mpr ⟨pol₁, hsp₁⟩) hsp0 (hp2eq ▸ hsp₂) hp₂_in
        ((mem_leavesOf_iff 2 T p₂).mpr ⟨pol₂, hsp₂⟩)
    · exact k7_sib_no_a_of_two hT hmin (by omega) hc0 (v := 2) (by decide) hc2
        ((mem_leavesOf_iff 2 T p₁).mpr ⟨pol₁, hsp₁⟩) hsp0 (hp2eq ▸ hsp₂) hp₂_in
        ((mem_leavesOf_iff 0 T p₂).mpr ⟨pol₂, hsp₂⟩)
    · exact k7_sib_no_mate_of_two hT hmin (by omega) (z₁ := 2) (z₂ := 1)
        (Or.inr ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩) (by decide) hc2 hc1
        ((mem_leavesOf_iff 2 T p₁).mpr ⟨pol₁, hsp₁⟩) hsp0 (hp2eq ▸ hsp₂) hp₂_in
        ((mem_leavesOf_iff 1 T p₂).mpr ⟨pol₂, hsp₂⟩)
    · exact hv12 rfl
  rcases new_cherry_has_exposed (singleAssign 3 ε3) hres3 hge2 hq₁ hq₂ hor₁ hor₂ hnot_sib with hexp₁ | hexp₂
  · refine ⟨u ++ pa ++ [d], p₁, (mem_subtreeLeaves_iff T3' u _).mpr ⟨hq₁, ⟨pa ++ [d], by simp [List.append_assoc]⟩⟩,
      hor₁, (survivingLeaves_mem_iff (singleAssign 3 ε3) hres3 p₁).mpr ⟨_, hq₁, hor₁⟩, hexp₁, ?_⟩
    rcases hv₁_in with rfl | rfl | rfl
    · exact Or.inl ((mem_leavesOf_iff 0 T p₁).mpr ⟨pol₁, hsp₁⟩)
    · exact Or.inr (Or.inl ((mem_leavesOf_iff 1 T p₁).mpr ⟨pol₁, hsp₁⟩))
    · exact Or.inr (Or.inr ((mem_leavesOf_iff 2 T p₁).mpr ⟨pol₁, hsp₁⟩))
  · refine ⟨u ++ pa ++ [!d], p₂, (mem_subtreeLeaves_iff T3' u _).mpr ⟨hq₂, ⟨pa ++ [!d], by simp [List.append_assoc]⟩⟩,
      hor₂, (survivingLeaves_mem_iff (singleAssign 3 ε3) hres3 p₂).mpr ⟨_, hq₂, hor₂⟩, hexp₂, ?_⟩
    rcases hv₂_in with rfl | rfl | rfl
    · exact Or.inl ((mem_leavesOf_iff 0 T p₂).mpr ⟨pol₂, hsp₂⟩)
    · exact Or.inr (Or.inl ((mem_leavesOf_iff 1 T p₂).mpr ⟨pol₂, hsp₂⟩))
    · exact Or.inr (Or.inr ((mem_leavesOf_iff 2 T p₂).mpr ⟨pol₂, hsp₂⟩))


theorem k7_no_shape4 {T : Formula (Fin 7)} (hT : T.eval = k7)
    (hmin : T.size = formulaSize k7) (hsz : T.size = 16)
    (hc0 : T.varCount 0 = 2)
    (hc1 : T.varCount 1 = 2) (hc2 : T.varCount 2 = 2) (hc3 : T.varCount 3 = 3)
    (hc4 : T.varCount 4 = 2) (hc5 : T.varCount 5 = 2) (hc6 : T.varCount 6 = 3) :
    False := by
  have hge2 : 2 ≤ T.size := by omega
  obtain ⟨ε3, T3', hres3, _, habs3_2, hdel3_Z, hsurv3, u₁, u₂, τ₁, τ₂, hin12, hsu₁, hsu₂, hτ₁sz, hτ₂sz,
    hτ₁0, hτ₂0, hτ₁1, hτ₁2, hτ₂1, hτ₂2, hτ_noZ⟩ :=
    k7_shape4_tight_blk hT hmin hsz hc0 hc1 hc2 hc3 hc4 hc5 hc6 3 (Or.inl rfl)
  obtain ⟨ε6, T6', hres6, _, _, hdel6_Y, hsurv6, v₁, v₂, σ₁, σ₂, hvin12, hsv₁, hsv₂, hσ₁sz, hσ₂sz,
    _, _, hσ₁4, hσ₁5, hσ₂4, hσ₂5, hσ_noY⟩ :=
    k7_shape4_tight_blk hT hmin hsz hc0 hc1 hc2 hc3 hc4 hc5 hc6 6 (Or.inr rfl)
  simp only [↓reduceIte] at hdel3_Z
  simp only [show (6 : Fin 7) ≠ 3 by decide, ↓reduceIte] at hdel6_Y
  have hdel3_all6 : ∀ p ∈ (T.leavesOf 3).filter (fun p => T.absorbVal p == some ε3),
      ∃ pa d polw, p = pa ++ [d] ∧ T.subAt (pa ++ [!d]) = some (.lit 6 polw) := by
    intro p hp
    rcases hdel3_Z p hp with ⟨pa, d, w, polw, hpd, hsib, hwZ⟩
    rcases (mem_leavesOf_iff 3 T p).mp (List.mem_filter.mp hp).1 with ⟨polp, hsubp⟩
    rcases hwZ with rfl | rfl | rfl
    · exact absurd (k7_shape4_no_cherry_3w hres6 hdel6_Y hsurv6 hvin12 hsv₁ hsv₂ hσ₁sz hσ₂sz
        (hσ_noY 3 (Or.inr (Or.inr rfl))).1 (hσ_noY 3 (Or.inr (Or.inr rfl))).2 (Or.inl rfl) hc4 hσ₁4 hσ₂4 hsubp hpd hsib) id
    · exact absurd (k7_shape4_no_cherry_3w hres6 hdel6_Y hsurv6 hvin12 hsv₁ hsv₂ hσ₁sz hσ₂sz
        (hσ_noY 3 (Or.inr (Or.inr rfl))).1 (hσ_noY 3 (Or.inr (Or.inr rfl))).2 (Or.inr rfl) hc5 hσ₁5 hσ₂5 hsubp hpd hsib) id
    · exact ⟨pa, d, polw, hpd, hsib⟩
  have hT3'_c6 : T3'.varCount 6 ≤ 1 := by
    have hnd3 : ((T.leavesOf 3).filter (fun p => T.absorbVal p == some ε3)).Nodup :=
      list_nodup_filter (T.leavesOf_nodup 3) _
    cases hl : (T.leavesOf 3).filter (fun p => T.absorbVal p == some ε3) with
    | nil => simp [hl] at habs3_2
    | cons p₁ rest =>
      cases rest with
      | nil => simp [hl] at habs3_2
      | cons p₂ rest' =>
        cases rest' with
        | cons _ _ => simp [hl] at habs3_2
        | nil =>
          rw [hl] at hnd3
          have hp12 : p₁ ≠ p₂ := by simp at hnd3; exact hnd3
          have hp1m : p₁ ∈ (T.leavesOf 3).filter (fun p => T.absorbVal p == some ε3) := by rw [hl]; simp
          have hp2m : p₂ ∈ (T.leavesOf 3).filter (fun p => T.absorbVal p == some ε3) := by rw [hl]; simp
          rcases hdel3_all6 p₁ hp1m with ⟨pa₁, d₁, pol₁, hpd₁, hsib₁⟩
          rcases hdel3_all6 p₂ hp2m with ⟨pa₂, d₂, pol₂, hpd₂, hsib₂⟩
          have hsne : pa₁ ++ [!d₁] ≠ pa₂ ++ [!d₂] := by
            intro h
            have h1 : sibPos p₁ = some (pa₁ ++ [!d₁]) := by rw [hpd₁, sibPos_append]
            have h2 : sibPos p₂ = some (pa₂ ++ [!d₂]) := by rw [hpd₂, sibPos_append]
            exact hp12 (sibPos_inj h1 (h ▸ h2))
          rcases (mem_leavesOf_iff 3 T p₁).mp (List.mem_filter.mp hp1m).1 with ⟨polp₁, hsubp₁⟩
          rcases (mem_leavesOf_iff 3 T p₂).mp (List.mem_filter.mp hp2m).1 with ⟨polp₂, hsubp₂⟩
          have habs₁ : T.absorbVal p₁ = some ε3 := by have := (List.mem_filter.mp hp1m).2; simp at this; exact this
          have habs₂ : T.absorbVal p₂ = some ε3 := by have := (List.mem_filter.mp hp2m).2; simp at this; exact this
          have hdel₁ := sib_not_surviving_of_assign_absorb hres3 hsubp₁ hpd₁ habs₁ (by simp [singleAssign])
            (pa₁ ++ [!d₁]) ((mem_subtreeLeaves_iff T _ _).mpr ⟨(mem_leafPos_iff T _).mpr ⟨6, pol₁, hsib₁⟩, ⟨[], by simp⟩⟩)
          have hdel₂ := sib_not_surviving_of_assign_absorb hres3 hsubp₂ hpd₂ habs₂ (by simp [singleAssign])
            (pa₂ ++ [!d₂]) ((mem_subtreeLeaves_iff T _ _).mpr ⟨(mem_leafPos_iff T _).mpr ⟨6, pol₂, hsib₂⟩, ⟨[], by simp⟩⟩)
          have hdrop := varCountSum_drop_two_of_deleted hres3 [(6 : Fin 7)] (by decide) hsne
            (by simp) (by simp)
            ((mem_leavesOf_iff 6 T _).mpr ⟨pol₁, hsib₁⟩) ((mem_leavesOf_iff 6 T _).mpr ⟨pol₂, hsib₂⟩)
            hdel₁ hdel₂
          simp [varCountSum] at hdrop; omega
  obtain ⟨qe₁, pe₁, hqe₁u, hor_e1, hpe₁_surv, hpe₁_exp, hpe₁_var⟩ :=
    k7_shape4_exp_from_tau hT hmin hsz hc0 hc1 hc2 hres3 hsu₁ hτ₁sz hτ₁0 hτ₁1 hτ₁2
  obtain ⟨qe₂, pe₂, hqe₂u, hor_e2, hpe₂_surv, hpe₂_exp, hpe₂_var⟩ :=
    k7_shape4_exp_from_tau hT hmin hsz hc0 hc1 hc2 hres3 hsu₂ hτ₂sz hτ₂0 hτ₂1 hτ₂2
  have hpe12 : pe₁ ≠ pe₂ := by
    intro h; rw [h] at hor_e1
    have hqeq := origPos_inj _ _ hor_e1 hor_e2
    exact subtreeLeaves_disjoint_of_incomp T3' hin12 qe₂ (hqeq ▸ hqe₁u) hqe₂u
  let L45 := T.leavesOf 4 ++ T.leavesOf 5
  have hL45_nd : L45.Nodup := list_nodup_append (T.leavesOf_nodup 4) (T.leavesOf_nodup 5) (fun p h4m h5m => by
    rcases (mem_leavesOf_iff 4 T p).mp h4m with ⟨_, hs4⟩; rcases (mem_leavesOf_iff 5 T p).mp h5m with ⟨_, hs5⟩; rw [hs4] at hs5; cases hs5)
  have hL45_len : L45.length = 4 := by simp [L45, leavesOf_length, hc4, hc5]
  have hL45_surv : ∀ p ∈ L45, p ∈ survivingLeaves (singleAssign 3 ε3) T T3' := by
    intro p hp
    have hp45 : ∃ z pol, (z = 4 ∨ z = 5) ∧ T.subAt p = some (.lit z pol) := by
      rcases List.mem_append.mp hp with h4m | h5m
      · rcases (mem_leavesOf_iff 4 T p).mp h4m with ⟨pol, hs⟩; exact ⟨4, pol, Or.inl rfl, hs⟩
      · rcases (mem_leavesOf_iff 5 T p).mp h5m with ⟨pol, hs⟩; exact ⟨5, pol, Or.inr rfl, hs⟩
    rcases hp45 with ⟨z, pol, hz, hsubp⟩
    refine hsurv3 p ((mem_leafPos_iff T p).mpr ⟨z, pol, hsubp⟩) ?_
    intro hm; rcases List.mem_append.mp hm with h3 | hds
    · rcases (mem_leavesOf_iff 3 T p).mp h3 with ⟨_, hs⟩; rw [hsubp] at hs; cases hs; rcases hz with h | h <;> cases h
    · rcases List.mem_filterMap.mp hds with ⟨p3, hp3, hsp3⟩
      rcases hdel3_all6 p3 hp3 with ⟨pa3, d3, _, hpd3, hsib3⟩
      rw [hpd3, sibPos_append] at hsp3; cases hsp3
      rw [hsib3] at hsubp; cases hsubp; rcases hz with h | h <;> cases h
  open Classical in
  let L45_exp := L45.filter (fun p => decide (IsExposed (singleAssign 3 ε3) T p))
  open Classical in
  let L45_unexp := L45.filter (fun p => !decide (IsExposed (singleAssign 3 ε3) T p))
  have hpart45 : L45_exp.length + L45_unexp.length = 4 := by
    have aux : ∀ ls : List Pos, (ls.filter (fun p => decide (IsExposed (singleAssign 3 ε3) T p))).length +
        (ls.filter (fun p => !decide (IsExposed (singleAssign 3 ε3) T p))).length = ls.length := by
      intro ls; induction ls with | nil => simp | cons a as ih => cases h : decide (IsExposed (singleAssign 3 ε3) T a) <;> simp [h] <;> omega
    rw [aux L45, hL45_len]
  have h45_unexp_le1 : L45_unexp.length ≤ 1 := by
    have hch : ∀ p, ∃ q6 : Pos, p ∈ L45_unexp → q6 ∈ T3'.leavesOf 6 ∧
        ∃ q, origPos (singleAssign 3 ε3) T q = some p ∧ sibPos q = some q6 := by
      intro p; by_cases hp : p ∈ L45_unexp
      · have hp45 : p ∈ L45 := (List.mem_filter.mp hp).1
        have hp_not_exp : ¬ IsExposed (singleAssign 3 ε3) T p := by have := (List.mem_filter.mp hp).2; simp at this; exact this
        have hp_var : ∃ z pol, (z = 4 ∨ z = 5) ∧ T.subAt p = some (.lit z pol) := by
          rcases List.mem_append.mp hp45 with h4m | h5m
          · rcases (mem_leavesOf_iff 4 T p).mp h4m with ⟨pol, hs⟩; exact ⟨4, pol, Or.inl rfl, hs⟩
          · rcases (mem_leavesOf_iff 5 T p).mp h5m with ⟨pol, hs⟩; exact ⟨5, pol, Or.inr rfl, hs⟩
        rcases hp_var with ⟨z, polz, hz, hsubp⟩
        rcases (survivingLeaves_mem_iff (singleAssign 3 ε3) hres3 p).mp (hL45_surv p hp45) with ⟨q, hq, horq⟩
        rcases exposed_or_unexposed (singleAssign 3 ε3) hres3 hge2 hq horq with hexp | ⟨pa, d, S, S', hpd, hsib, hSr⟩
        · exact absurd hexp hp_not_exp
        · obtain ⟨qa, hqeq, _, hsub_sib', hsub_orig, _, _⟩ :=
            unexposed_leaf_spec (singleAssign 3 ε3) hres3 hq horq hpd hsib hSr
          have hall6 : ∀ r' ∈ T3'.subtreeLeaves (qa ++ [!d]), r' ∈ T3'.leavesOf 6 := by
            intro r' hr'
            obtain ⟨r, horr', hr_in_Bp⟩ := hsub_orig r' hr'
            have hr'l : r' ∈ T3'.leafPos := ((mem_subtreeLeaves_iff T3' _ r').mp hr').1
            rcases origPos_leaf (singleAssign 3 ε3) hres3 hr'l with ⟨r₂, vr, polr, hor₂, _, hsubr', hsubr, hav⟩
            rw [horr'] at hor₂; cases hor₂
            have hvr3 : vr ≠ 3 := by intro h; subst h; simp [singleAssign] at hav
            have hvr45 : vr ≠ 4 ∧ vr ≠ 5 := by
              constructor <;> intro h <;> subst h
              · rcases hz with rfl | rfl
                · have hz0 := lemma1_sib_varCount_zero k7_not_const hT hmin ((mem_leavesOf_iff 4 T p).mpr ⟨polz, hsubp⟩) hpd hsib
                  rcases (mem_subtreeLeaves_iff T _ r).mp hr_in_Bp with ⟨_, ⟨t, rfl⟩⟩
                  rw [subAt_append, hsib] at hsubr
                  have := List.length_pos_of_mem ((mem_leavesOf_iff 4 S t).mpr ⟨polr, hsubr⟩); rw [leavesOf_length, hz0] at this; omega
                · exact k7_sib_no_mate_of_two hT hmin (by omega) (Or.inl ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩) (by decide)
                    hc5 hc4 ((mem_leavesOf_iff 5 T p).mpr ⟨polz, hsubp⟩) hpd hsib hr_in_Bp ((mem_leavesOf_iff 4 T r).mpr ⟨polr, hsubr⟩)
              · rcases hz with rfl | rfl
                · exact k7_sib_no_mate_of_two hT hmin (by omega) (Or.inl ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩) (by decide)
                    hc4 hc5 ((mem_leavesOf_iff 4 T p).mpr ⟨polz, hsubp⟩) hpd hsib hr_in_Bp ((mem_leavesOf_iff 5 T r).mpr ⟨polr, hsubr⟩)
                · have hz0 := lemma1_sib_varCount_zero k7_not_const hT hmin ((mem_leavesOf_iff 5 T p).mpr ⟨polz, hsubp⟩) hpd hsib
                  rcases (mem_subtreeLeaves_iff T _ r).mp hr_in_Bp with ⟨_, ⟨t, rfl⟩⟩
                  rw [subAt_append, hsib] at hsubr
                  have := List.length_pos_of_mem ((mem_leavesOf_iff 5 S t).mpr ⟨polr, hsubr⟩); rw [leavesOf_length, hz0] at this; omega
            have hvr012 : vr ≠ 0 ∧ vr ≠ 1 ∧ vr ≠ 2 := by
              have hnot012 : ¬ (vr = 0 ∨ vr = 1 ∨ vr = 2) := by
                intro hvr_in
                have hr'_in_u : r' ∈ T3'.subtreeLeaves u₁ ∨ r' ∈ T3'.subtreeLeaves u₂ := by
                  exact Classical.byContradiction fun hnot => by
                    have hvr_le : T3'.varCount vr ≤ 2 := by
                      have := varCount_restrict_le (singleAssign 3 ε3) vr T T3' hres3
                      rcases hvr_in with rfl | rfl | rfl <;> omega
                    let l1 := (τ₁.leavesOf vr).map (u₁ ++ ·)
                    let l2 := (τ₂.leavesOf vr).map (u₂ ++ ·)
                    have hnd1 : l1.Nodup := list_nodup_map (fun _ _ h => List.append_cancel_left h) (τ₁.leavesOf_nodup vr)
                    have hnd2 : l2.Nodup := list_nodup_map (fun _ _ h => List.append_cancel_left h) (τ₂.leavesOf_nodup vr)
                    have hnd12 := list_nodup_append hnd1 hnd2 (fun a ha1 ha2 => by
                      rcases List.mem_map.mp ha1 with ⟨t₁, _, rfl⟩; rcases List.mem_map.mp ha2 with ⟨t₂, _, heq⟩
                      rcases prefix_comparable_of_common_desc ⟨t₁, rfl⟩ ⟨t₂, heq⟩ with h | h
                      · exact hin12.1 h
                      · exact hin12.2 h)
                    have hr'not12 : r' ∉ l1 ++ l2 := by
                      intro hm; rcases List.mem_append.mp hm with h1 | h2
                      · rcases List.mem_map.mp h1 with ⟨t, _, rfl⟩; exact hnot (Or.inl ((mem_subtreeLeaves_iff T3' u₁ _).mpr ⟨hr'l, ⟨t, rfl⟩⟩))
                      · rcases List.mem_map.mp h2 with ⟨t, _, rfl⟩; exact hnot (Or.inr ((mem_subtreeLeaves_iff T3' u₂ _).mpr ⟨hr'l, ⟨t, rfl⟩⟩))
                    have hle := list_length_le_of_subset_nodup (List.nodup_cons.mpr ⟨hr'not12, hnd12⟩) (fun a ha => by
                      rcases List.mem_cons.mp ha with haeq | ha12
                      · rw [haeq]; exact (mem_leavesOf_iff vr T3' r').mpr ⟨polr, hsubr'⟩
                      · rcases List.mem_append.mp ha12 with h1 | h2
                        · rcases List.mem_map.mp h1 with ⟨t, ht, rfl⟩; rcases (mem_leavesOf_iff vr τ₁ t).mp ht with ⟨pol, hs⟩
                          exact (mem_leavesOf_iff vr T3' _).mpr ⟨pol, by rw [subAt_append, hsu₁]; exact hs⟩
                        · rcases List.mem_map.mp h2 with ⟨t, ht, rfl⟩; rcases (mem_leavesOf_iff vr τ₂ t).mp ht with ⟨pol, hs⟩
                          exact (mem_leavesOf_iff vr T3' _).mpr ⟨pol, by rw [subAt_append, hsu₂]; exact hs⟩)
                    simp only [l1, l2, List.length_cons, List.length_append, List.length_map, leavesOf_length] at hle
                    rcases hvr_in with rfl | rfl | rfl <;> omega
                have hcontra_u : ∀ (ui : Pos) (τi : Formula (Fin 7)), T3'.subAt ui = some τi →
                    τi.varCount 0 = 1 → (∀ zz, zz = 4 ∨ zz = 5 ∨ zz = 6 → τi.varCount zz = 0) →
                    r' ∈ T3'.subtreeLeaves ui → False := by
                  intro ui τi hsui hτ0 hτnoZ hr'u
                  have hq_not_u : q ∉ T3'.subtreeLeaves ui := by
                    intro hqu; rcases (mem_subtreeLeaves_iff T3' ui q).mp hqu with ⟨_, ⟨t, ht⟩⟩
                    rcases origPos_leaf (singleAssign 3 ε3) hres3 hq with ⟨p', _, _, hor', _, hsubq', hsubp', _⟩
                    rw [horq] at hor'; cases hor'; rw [hsubp] at hsubp'; cases hsubp'
                    rw [← ht, subAt_append, hsui] at hsubq'
                    have hpos := List.length_pos_of_mem ((mem_leavesOf_iff z τi t).mpr ⟨polz, hsubq'⟩)
                    rw [leavesOf_length, hτnoZ z (by rcases hz with rfl | rfl <;> simp)] at hpos; omega
                  have hpref := sib_prefix_of_shared_leaf (hqeq ▸ hq) hr' hr'u (hqeq ▸ hq_not_u)
                  have hpos0 : 1 ≤ (τi.leavesOf 0).length := by rw [leavesOf_length, hτ0]; omega
                  cases hl0 : τi.leavesOf 0 with
                  | nil => simp [hl0] at hpos0
                  | cons t0 _ =>
                    rcases (mem_leavesOf_iff 0 τi t0).mp (by simp [hl0]) with ⟨pol0, hst0⟩
                    have hq0_sub : T3'.subAt (ui ++ t0) = some (.lit 0 pol0) := by rw [subAt_append, hsui]; exact hst0
                    have hq0_in : ui ++ t0 ∈ T3'.subtreeLeaves (qa ++ [!d]) :=
                      (mem_subtreeLeaves_iff T3' _ _).mpr ⟨(mem_leafPos_iff T3' _).mpr ⟨0, pol0, hq0_sub⟩, prefix_trans hpref ⟨t0, rfl⟩⟩
                    obtain ⟨r0, hor0, hr0Bp⟩ := hsub_orig (ui ++ t0) hq0_in
                    rcases origPos_leaf (singleAssign 3 ε3) hres3 ((mem_leafPos_iff T3' _).mpr ⟨0, pol0, hq0_sub⟩) with
                      ⟨r0', v0', pol0', hor0', _, hsq0', hsp0', _⟩
                    rw [hor0] at hor0'; cases hor0'; rw [hq0_sub] at hsq0'; cases hsq0'
                    exact k7_sib_no_a_of_two hT hmin (by omega) hc0 (v := z) (by rcases hz with rfl | rfl <;> decide)
                      (by rcases hz with rfl | rfl <;> assumption) ((mem_leavesOf_iff z T p).mpr ⟨polz, hsubp⟩)
                      hpd hsib hr0Bp ((mem_leavesOf_iff 0 T r0).mpr ⟨pol0, hsp0'⟩)
                rcases hr'_in_u with h1 | h2
                · exact hcontra_u u₁ τ₁ hsu₁ hτ₁0 (fun zz hzz => (hτ_noZ zz hzz).1) h1
                · exact hcontra_u u₂ τ₂ hsu₂ hτ₂0 (fun zz hzz => (hτ_noZ zz hzz).2) h2
              exact ⟨fun h => hnot012 (Or.inl h), fun h => hnot012 (Or.inr (Or.inl h)), fun h => hnot012 (Or.inr (Or.inr h))⟩
            have hvr6 : vr = 6 := by fin_cases vr <;> simp_all
            subst hvr6; exact (mem_leavesOf_iff 6 T3' r').mpr ⟨polr, hsubr'⟩
          have hS'1 : S'.size = 1 := by
            have hle_sl := list_length_le_of_subset_nodup
              (show (T3'.subtreeLeaves (qa ++ [!d])).Nodup from list_nodup_filter T3'.leafPos_nodup _) hall6
            rw [subtreeLeaves_length hsub_sib', leavesOf_length] at hle_sl
            have := S'.size_pos; omega
          cases S' with
          | node _ l r => simp [size] at hS'1; have := l.size_pos; have := r.size_pos; omega
          | lit v6 pol6 =>
            have hq6_in : qa ++ [!d] ∈ T3'.leavesOf 6 :=
              hall6 (qa ++ [!d]) ((mem_subtreeLeaves_iff T3' _ _).mpr ⟨(mem_leafPos_iff T3' _).mpr ⟨v6, pol6, hsub_sib'⟩, ⟨[], by simp⟩⟩)
            exact ⟨qa ++ [!d], fun _ => ⟨hq6_in, q, horq, by rw [hqeq, sibPos_append]⟩⟩
      · exact ⟨[], fun h => absurd h hp⟩
    let g : Pos → Pos := fun p => Classical.choose (hch p)
    have hL45_unexp_nd : L45_unexp.Nodup := list_nodup_filter hL45_nd _
    have hle := list_length_le_of_inj hL45_unexp_nd g (fun p₁ p₂ hp₁ hp₂ hgeq => by
      rcases (Classical.choose_spec (hch p₁) hp₁).2 with ⟨q₁, hor₁, hs₁⟩
      rcases (Classical.choose_spec (hch p₂) hp₂).2 with ⟨q₂, hor₂, hs₂⟩
      dsimp only [g] at hgeq; rw [hgeq] at hs₁
      have hqeq := sibPos_inj hs₁ hs₂
      rw [hqeq, hor₂] at hor₁; cases hor₁; rfl) (fun p hp => (Classical.choose_spec (hch p) hp).1)
    rw [leavesOf_length] at hle; omega
  have hpe_not45 : ∀ pe, (pe ∈ T.leavesOf 0 ∨ pe ∈ T.leavesOf 1 ∨ pe ∈ T.leavesOf 2) → pe ∉ L45_exp := by
    intro pe hpe hm
    have hp45 := (List.mem_filter.mp hm).1
    have hp_var : ∃ v, (v = 0 ∨ v = 1 ∨ v = 2) ∧ ∃ pol, T.subAt pe = some (.lit v pol) := by
      rcases hpe with h0 | h1 | h2
      · rcases (mem_leavesOf_iff 0 T pe).mp h0 with ⟨pol, hs⟩; exact ⟨0, Or.inl rfl, pol, hs⟩
      · rcases (mem_leavesOf_iff 1 T pe).mp h1 with ⟨pol, hs⟩; exact ⟨1, Or.inr (Or.inl rfl), pol, hs⟩
      · rcases (mem_leavesOf_iff 2 T pe).mp h2 with ⟨pol, hs⟩; exact ⟨2, Or.inr (Or.inr rfl), pol, hs⟩
    rcases hp_var with ⟨v, hv, _, hsv⟩
    rcases List.mem_append.mp hp45 with h4m | h5m
    · rcases (mem_leavesOf_iff 4 T pe).mp h4m with ⟨_, hs4⟩; rw [hsv] at hs4; cases hs4; rcases hv with h | h | h <;> cases h
    · rcases (mem_leavesOf_iff 5 T pe).mp h5m with ⟨_, hs5⟩; rw [hsv] at hs5; cases hs5; rcases hv with h | h | h <;> cases h
  let E_all := pe₁ :: pe₂ :: L45_exp
  have hE_nd : E_all.Nodup := by
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨fun h => ?_, hpe_not45 pe₂ hpe₂_var, list_nodup_filter hL45_nd _⟩
    rcases List.mem_cons.mp h with h12 | hm
    · exact hpe12 h12
    · exact hpe_not45 pe₁ hpe₁_var hm
  have hE_surv : ∀ p ∈ E_all, p ∈ survivingLeaves (singleAssign 3 ε3) T T3' := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp1
    · exact hpe₁_surv
    · rcases List.mem_cons.mp hp1 with rfl | hp2
      · exact hpe₂_surv
      · exact hL45_surv p (List.mem_filter.mp hp2).1
  have hE_exp : ∀ p ∈ E_all, IsExposed (singleAssign 3 ε3) T p := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp1
    · exact hpe₁_exp
    · rcases List.mem_cons.mp hp1 with rfl | hp2
      · exact hpe₂_exp
      · have := (List.mem_filter.mp hp2).2; simp at this; exact this
  have hlem7 := lemma7_exposed_le_varCount hres3 E_all hE_nd hE_surv hE_exp
  simp only [E_all, List.length_cons] at hlem7
  omega


theorem k7_formula_size : formulaSize k7 = 17 := by
  apply formulaSize_eq_of _ _ (hasFormula_fin (by omega) k7)
  · let Ty := maj3Formula.mapVars (fun i : Fin 3 => (⟨i.val + 1, by omega⟩ : Fin 7)) (fun _ => false)
    let Tz := maj3Formula.mapVars (fun i : Fin 3 => (⟨i.val + 4, by omega⟩ : Fin 7)) (fun _ => false)
    let T : Formula (Fin 7) :=
      .node .or (.node .and Ty (.node .or (.lit 0 true) Tz))
                (.node .and (.lit 0 true) Tz)
    exact formulaSize_le T (funext fun env => by
      simp only [T, Ty, Tz, Formula.eval, GateOp.eval, evalLit, eval_mapVars, eval_maj3Formula, maj3, k7,
        Bool.false_eq_true, ↓reduceIte, fin_val_0, fin_val_1, fin_val_2]
      have h1 : (⟨0 + 1, by omega⟩ : Fin 7) = 1 := rfl
      have h2 : (⟨1 + 1, by omega⟩ : Fin 7) = 2 := rfl
      have h3 : (⟨2 + 1, by omega⟩ : Fin 7) = 3 := rfl
      have h4 : (⟨0 + 4, by omega⟩ : Fin 7) = 4 := rfl
      have h5 : (⟨1 + 4, by omega⟩ : Fin 7) = 5 := rfl
      have h6 : (⟨2 + 4, by omega⟩ : Fin 7) = 6 := rfl
      rw [h1, h2, h3, h4, h5, h6]
      cases env 0 <;> cases maj3Val (env 1) (env 2) (env 3) <;>
        cases maj3Val (env 4) (env 5) (env 6) <;> rfl)
  · have hmin_ge : 17 ≤ formulaSize k7 := by
      rcases exists_min_formula (hasFormula_fin (by omega) k7) with ⟨T, hT, hsz⟩
      rw [← hsz]
      by_cases hle16 : T.size ≤ 16
      · exfalso
        have hc0_pos : 1 ≤ T.varCount 0 :=
          varCount_pos_of_dependsOn (i := 0) ⟨fin7Env false true true false false false false, by decide⟩ T hT
        have hc0_ge2 : 2 ≤ T.varCount 0 := by
          by_cases h1 : T.varCount 0 = 1
          · have := k7_single_a_lower T hT h1; omega
          · omega
        have hblk_ge2 : ∀ v : Fin 7, v ≠ 0 → 2 ≤ T.varCount v := by
          intro v hv
          have hpos : 1 ≤ T.varCount v := by
            fin_cases v
            · exact absurd rfl hv
            · exact varCount_pos_of_dependsOn (i := 1) ⟨fin7Env false false true false true true false, by decide⟩ T hT
            · exact varCount_pos_of_dependsOn (i := 2) ⟨fin7Env false true false false true true false, by decide⟩ T hT
            · exact varCount_pos_of_dependsOn (i := 3) ⟨fin7Env false true false false true true false, by decide⟩ T hT
            · exact varCount_pos_of_dependsOn (i := 4) ⟨fin7Env false true true false false true false, by decide⟩ T hT
            · exact varCount_pos_of_dependsOn (i := 5) ⟨fin7Env false true true false true false false, by decide⟩ T hT
            · exact varCount_pos_of_dependsOn (i := 6) ⟨fin7Env false true true false true false false, by decide⟩ T hT
          by_cases h1 : T.varCount v = 1
          · fin_cases v
            · exact absurd rfl hv
            · have := (k7_single_block_lower_Y T hT (Or.inl rfl) h1).1; omega
            · have := (k7_single_block_lower_Y T hT (Or.inr (Or.inl rfl)) h1).1; omega
            · have := (k7_single_block_lower_Y T hT (Or.inr (Or.inr rfl)) h1).1; omega
            · have := (k7_single_block_lower_Z T hT (Or.inl rfl) h1).1; omega
            · have := (k7_single_block_lower_Z T hT (Or.inr (Or.inl rfl)) h1).1; omega
            · have := (k7_single_block_lower_Z T hT (Or.inr (Or.inr rfl)) h1).1; omega
          · omega
        have hge2 : 2 ≤ T.size := by have := varCount_le_size 0 T; omega
        have hblk_le3 : ∀ v : Fin 7, v ≠ 0 → T.varCount v ≤ 3 := by
          intro v hv
          by_cases h4 : 4 ≤ T.varCount v
          · obtain ⟨ε, hε⟩ := lemma1_elim k7_not_const hT hsz hge2 v
            have h11 := k7_restrict_block_ge11 v hv ε; omega
          · omega
        have hsum := varCountSum_finRange T
        simp [varCountSum, List.finRange] at hsum
        have h1 := hblk_ge2 1 (by decide); have h2 := hblk_ge2 2 (by decide); have h3 := hblk_ge2 3 (by decide)
        have h4 := hblk_ge2 4 (by decide); have h5 := hblk_ge2 5 (by decide); have h6 := hblk_ge2 6 (by decide)
        have h1u := hblk_le3 1 (by decide); have h2u := hblk_le3 2 (by decide); have h3u := hblk_le3 3 (by decide)
        have h4u := hblk_le3 4 (by decide); have h5u := hblk_le3 5 (by decide); have h6u := hblk_le3 6 (by decide)
        by_cases hle15 : T.size ≤ 15
        · have hall2 : ∀ v : Fin 7, v ≠ 0 → T.varCount v = 2 := by
            intro v hv
            have hv2 := hblk_ge2 v hv
            by_cases h3v : 3 ≤ T.varCount v
            · obtain ⟨ε, hε⟩ := lemma1_elim k7_not_const hT hsz hge2 v
              have h11 := k7_restrict_block_ge11 v hv ε; omega
            · omega
          exact k7_no_le15 hT hsz hle15 (by omega)
            (hall2 1 (by decide)) (hall2 2 (by decide)) (hall2 3 (by decide))
            (hall2 4 (by decide)) (hall2 5 (by decide)) (hall2 6 (by decide))
        · have hs16 : T.size = 16 := by omega
          by_cases hZ6 : T.varCount 4 = 2 ∧ T.varCount 5 = 2 ∧ T.varCount 6 = 2
          · rcases hZ6 with ⟨hc4, hc5, hc6⟩
            by_cases hY6 : T.varCount 1 = 2 ∧ T.varCount 2 = 2 ∧ T.varCount 3 = 2
            · exact k7_no_shape1 hT hsz hs16 (by omega) hY6.1 hY6.2.1 hY6.2.2 hc4 hc5 hc6
            · by_cases hc1_3 : T.varCount 1 = 3
              · exact k7_no_shape23 hT hsz hs16 hc4 hc5 hc6 1 (Or.inl rfl) hc1_3
              · by_cases hc2_3 : T.varCount 2 = 3
                · exact k7_no_shape23 hT hsz hs16 hc4 hc5 hc6 2 (Or.inr (Or.inl rfl)) hc2_3
                · exact k7_no_shape23 hT hsz hs16 hc4 hc5 hc6 3 (Or.inr (Or.inr rfl)) (by omega)
          · by_cases hY6 : T.varCount 1 = 2 ∧ T.varCount 2 = 2 ∧ T.varCount 3 = 2
            · let Tsw := T.mapVars k7SwapBlocks (fun _ => false)
              have hTsw : Tsw.eval = k7 := k7_swap_blocks_eval T hT
              have hsw_min : Tsw.size = formulaSize k7 := by simpa [Tsw] using hsz
              have hsw_16 : Tsw.size = 16 := by simpa [Tsw] using hs16
              have hvc_sw : ∀ a b : Fin 7, k7SwapBlocks a = b → Tsw.varCount b = T.varCount a := by
                intro a b hab
                have aux : ∀ S : Formula (Fin 7), (S.mapVars k7SwapBlocks (fun _ => false)).varCount b = S.varCount a := by
                  intro S; induction S with
                  | lit u pol => fin_cases a <;> fin_cases b <;> simp [k7SwapBlocks] at hab <;> fin_cases u <;> rfl
                  | node _ l r ihl ihr => simp [mapVars, varCount, ihl, ihr]
                exact aux T
              have hc4' : Tsw.varCount 4 = 2 := by rw [hvc_sw 1 4 rfl]; exact hY6.1
              have hc5' : Tsw.varCount 5 = 2 := by rw [hvc_sw 2 5 rfl]; exact hY6.2.1
              have hc6' : Tsw.varCount 6 = 2 := by rw [hvc_sw 3 6 rfl]; exact hY6.2.2
              by_cases hc4_3 : T.varCount 4 = 3
              · exact k7_no_shape23 hTsw hsw_min hsw_16 hc4' hc5' hc6' 1 (Or.inl rfl) (by rw [hvc_sw 4 1 rfl]; exact hc4_3)
              · by_cases hc5_3 : T.varCount 5 = 3
                · exact k7_no_shape23 hTsw hsw_min hsw_16 hc4' hc5' hc6' 2 (Or.inr (Or.inl rfl)) (by rw [hvc_sw 5 2 rfl]; exact hc5_3)
                · exact k7_no_shape23 hTsw hsw_min hsw_16 hc4' hc5' hc6' 3 (Or.inr (Or.inr rfl)) (by rw [hvc_sw 6 3 rfl]; omega)
            · have hc0_2 : T.varCount 0 = 2 := by omega
              have hYsum : T.varCount 1 + T.varCount 2 + T.varCount 3 = 7 := by omega
              have hZsum : T.varCount 4 + T.varCount 5 + T.varCount 6 = 7 := by omega
              have hexY : ∃ y3 : Fin 7, (y3 = 1 ∨ y3 = 2 ∨ y3 = 3) ∧ T.varCount y3 = 3 := by
                by_cases h13 : T.varCount 1 = 3
                · exact ⟨1, Or.inl rfl, h13⟩
                · by_cases h23 : T.varCount 2 = 3
                  · exact ⟨2, Or.inr (Or.inl rfl), h23⟩
                  · exact ⟨3, Or.inr (Or.inr rfl), by omega⟩
              have hexZ : ∃ z3 : Fin 7, (z3 = 4 ∨ z3 = 5 ∨ z3 = 6) ∧ T.varCount z3 = 3 := by
                by_cases h43 : T.varCount 4 = 3
                · exact ⟨4, Or.inl rfl, h43⟩
                · by_cases h53 : T.varCount 5 = 3
                  · exact ⟨5, Or.inr (Or.inl rfl), h53⟩
                  · exact ⟨6, Or.inr (Or.inr rfl), by omega⟩
              rcases hexY with ⟨y3, hy3, hcy3⟩
              rcases hexZ with ⟨z3, hz3, hcz3⟩
              let T1 := T.mapVars (swapFin7 y3 3) (fun _ => false)
              have hT1 : T1.eval = k7 := k7_swap_in_Y_eval hy3 (Or.inr (Or.inr rfl)) T hT
              let T2 := T1.mapVars (swapFin7 z3 6) (fun _ => false)
              have hT2 : T2.eval = k7 := k7_swap_in_Z_eval hz3 (Or.inr (Or.inr rfl)) T1 hT1
              have hT2_min : T2.size = formulaSize k7 := by simpa [T2, T1] using hsz
              have hT2_16 : T2.size = 16 := by simpa [T2, T1] using hs16
              have hvc_T2 : ∀ (v : Fin 7), T2.varCount v = T.varCount (swapFin7 y3 3 (swapFin7 z3 6 v)) := by
                intro v
                have aux : ∀ (f g : Fin 7 → Fin 7) (hf : ∀ x, f (f x) = x) (hg : ∀ x, g (g x) = x) (S : Formula (Fin 7)) (w : Fin 7),
                    ((S.mapVars f (fun _ => false)).mapVars g (fun _ => false)).varCount w = S.varCount (f (g w)) := by
                  intro f g hf hg S w; induction S with
                  | lit u pol =>
                    simp only [mapVars, varCount]
                    by_cases h : g (f u) = w
                    · have hu : u = f (g w) := by rw [← h, hg, hf]
                      simp [hu, hf, hg]
                    · have hu : u ≠ f (g w) := by intro heq; apply h; rw [heq, hf, hg]
                      simp [h, hu]
                  | node _ l r ihl ihr => simp [mapVars, varCount, ihl, ihr]
                refine aux (swapFin7 y3 3) (swapFin7 z3 6) ?_ ?_ T v
                · intro x; simp only [swapFin7]; by_cases h1 : x = y3 <;> by_cases h2 : x = 3 <;> simp_all
                · intro x; simp only [swapFin7]; by_cases h1 : x = z3 <;> by_cases h2 : x = 6 <;> simp_all
              have h2c0 : T2.varCount 0 = 2 := by rw [hvc_T2]; rcases hy3 with rfl | rfl | rfl <;> rcases hz3 with rfl | rfl | rfl <;> simp [swapFin7] <;> omega
              have h2c3 : T2.varCount 3 = 3 := by rw [hvc_T2]; rcases hy3 with rfl | rfl | rfl <;> rcases hz3 with rfl | rfl | rfl <;> simp [swapFin7] <;> omega
              have h2c6 : T2.varCount 6 = 3 := by rw [hvc_T2]; rcases hy3 with rfl | rfl | rfl <;> rcases hz3 with rfl | rfl | rfl <;> simp [swapFin7] <;> omega
              have h2c1 : T2.varCount 1 = 2 := by rw [hvc_T2]; rcases hy3 with rfl | rfl | rfl <;> rcases hz3 with rfl | rfl | rfl <;> simp [swapFin7] <;> omega
              have h2c2 : T2.varCount 2 = 2 := by rw [hvc_T2]; rcases hy3 with rfl | rfl | rfl <;> rcases hz3 with rfl | rfl | rfl <;> simp [swapFin7] <;> omega
              have h2c4 : T2.varCount 4 = 2 := by rw [hvc_T2]; rcases hy3 with rfl | rfl | rfl <;> rcases hz3 with rfl | rfl | rfl <;> simp [swapFin7] <;> omega
              have h2c5 : T2.varCount 5 = 2 := by rw [hvc_T2]; rcases hy3 with rfl | rfl | rfl <;> rcases hz3 with rfl | rfl | rfl <;> simp [swapFin7] <;> omega
              exact k7_no_shape4 hT2 hT2_min hT2_16 h2c0 h2c1 h2c2 h2c3 h2c4 h2c5 h2c6
      · omega
    intro T hT; have := formulaSize_le T hT; omega



def fin8Env (x0 x1 x2 x3 x4 x5 x6 x7 : Bool) : Fin 8 → Bool :=
  fun i => match i.val with
    | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5 | 6 => x6 | _ => x7

theorem f8_not_const : ¬ IsConstant f8 := by
  rintro ⟨b, hb⟩
  have h0 := hb (fin8Env false false false false false false false false)
  have h1 := hb (fin8Env true true true true true true true true)
  simp [f8, maj3Val, fin8Env] at h0 h1; simp_all

def f8RestrictProj (k : Fin 8) : Fin 8 → Fin 7 :=
  if k = 0 then fun i => match i.val with | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 5 | _ => 6
  else fun i => match i.val with | 0 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 5 | _ => 6

theorem f8_restrict_bin_to_k7 (T : Formula (Fin 8)) (hT : T.eval = f8)
    {k m : Fin 8} (hkm : (k = 0 ∧ m = 1) ∨ (k = 1 ∧ m = 0)) :
    ∃ (T' : Formula (Fin 8)) (T7 : Formula (Fin 7)),
      T.restrict (singleAssign k true) = .inr T' ∧
      T7 = T'.mapVars (f8RestrictProj k) (fun _ => false) ∧
      T7.eval = k7 ∧ T7.size = T'.size ∧ T7.varCount 0 = T'.varCount m := by
  have hnc : ¬ IsConstant (fnRestrict (singleAssign k true) f8) := by
    rintro ⟨b, hb⟩
    have h0 := hb (fun _ => false); have h1 := hb (fun _ => true)
    rcases hkm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [fnRestrict, applyAssign, singleAssign, f8, maj3Val] at h0 h1 <;> simp_all
  obtain ⟨T', hres, hT'⟩ := restrict_eq_inr_of_not_const (singleAssign k true) T hT hnc
  refine ⟨T', T'.mapVars (f8RestrictProj k) (fun _ => false), hres, rfl, ?_, size_mapVars _ _ _, ?_⟩
  · funext env
    simp only [eval_mapVars, hT', fnRestrict, f8, k7, Bool.false_eq_true, ↓reduceIte]
    rcases hkm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [f8RestrictProj, applyAssign, singleAssign, maj3Val]
  · have hv0 : T'.varCount k = 0 :=
      varCount_restrict_eq_zero_of_some (singleAssign k true) k true (by simp [singleAssign]) T T' hres
    have aux : ∀ S : Formula (Fin 8), S.varCount k = 0 →
        (S.mapVars (f8RestrictProj k) (fun _ => false)).varCount 0 = S.varCount m := by
      intro S; induction S with
      | lit u pol =>
        intro h0; rcases hkm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases u <;> simp [mapVars, varCount, f8RestrictProj] at h0 ⊢
      | node _ l r ihl ihr => intro h0; simp only [varCount] at h0; simp [mapVars, varCount, ihl (by omega), ihr (by omega)]
    exact aux T' hv0


theorem f8_single_bin_lower (T : Formula (Fin 8)) (hT : T.eval = f8)
    (h1 : T.varCount 0 = 1 ∨ T.varCount 1 = 1) : 22 ≤ T.size := by
  have hc0 : 1 ≤ T.varCount 0 :=
    varCount_pos_of_dependsOn (i := 0) ⟨fin8Env false true true true false false false false, by decide⟩ T hT
  have hc1 : 1 ≤ T.varCount 1 :=
    varCount_pos_of_dependsOn (i := 1) ⟨fin8Env true false true true false false false false, by decide⟩ T hT
  rcases h1 with h01 | h11
  · obtain ⟨T', T7, hres, _, hT7eval, hT7sz, hT7c0⟩ := f8_restrict_bin_to_k7 T hT (k := 1) (m := 0) (Or.inr ⟨rfl, rfl⟩)
    have hlt := size_restrict_lt_of_varCount_pos hc1 hres
    have hle0 := varCount_restrict_le (singleAssign 1 true) 0 T T' hres
    have hpos0 : 1 ≤ T7.varCount 0 :=
      varCount_pos_of_dependsOn (i := 0) ⟨fin7Env false true true false false false false, by decide⟩ T7 hT7eval
    have h21 := k7_single_a_lower T7 hT7eval (by omega)
    omega
  · obtain ⟨T', T7, hres, _, hT7eval, hT7sz, hT7c0⟩ := f8_restrict_bin_to_k7 T hT (k := 0) (m := 1) (Or.inl ⟨rfl, rfl⟩)
    have hlt := size_restrict_lt_of_varCount_pos hc0 hres
    have hle1 := varCount_restrict_le (singleAssign 0 true) 1 T T' hres
    have hpos0 : 1 ≤ T7.varCount 0 :=
      varCount_pos_of_dependsOn (i := 0) ⟨fin7Env false true true false false false false, by decide⟩ T7 hT7eval
    have h21 := k7_single_a_lower T7 hT7eval (by omega)
    omega

theorem f8d_single_bin_lower (T : Formula (Fin 8)) (hT : T.eval = fnDual f8)
    (h1 : T.varCount 0 = 1 ∨ T.varCount 1 = 1) : 22 ≤ T.size := by
  have hTd : T.dual.eval = f8 := funext fun env => by simp [eval_dual, hT, fnDual]
  have := f8_single_bin_lower T.dual hTd (by simpa using h1)
  simpa using this


theorem f8_formula_size : formulaSize f8 = 19 := by
  apply formulaSize_eq_of _ _ (hasFormula_fin (by omega) f8)
  · let bin : Formula (Fin 8) := .node .and (.lit 0 true) (.lit 1 true)
    let Ty := maj3Formula.mapVars (fun i : Fin 3 => (⟨i.val + 2, by omega⟩ : Fin 8)) (fun _ => false)
    let Tz := maj3Formula.mapVars (fun i : Fin 3 => (⟨i.val + 5, by omega⟩ : Fin 8)) (fun _ => false)
    let T : Formula (Fin 8) :=
      .node .or (.node .and Ty (.node .or Tz bin))
                (.node .and Tz bin)
    exact formulaSize_le T (funext fun env => by
      simp only [T, bin, Ty, Tz, Formula.eval, GateOp.eval, evalLit, eval_mapVars, eval_maj3Formula, maj3, f8,
        Bool.false_eq_true, ↓reduceIte, fin_val_0, fin_val_1, fin_val_2]
      have h2 : (⟨0 + 2, by omega⟩ : Fin 8) = 2 := rfl
      have h3 : (⟨1 + 2, by omega⟩ : Fin 8) = 3 := rfl
      have h4 : (⟨2 + 2, by omega⟩ : Fin 8) = 4 := rfl
      have h5 : (⟨0 + 5, by omega⟩ : Fin 8) = 5 := rfl
      have h6 : (⟨1 + 5, by omega⟩ : Fin 8) = 6 := rfl
      have h7 : (⟨2 + 5, by omega⟩ : Fin 8) = 7 := rfl
      rw [h2, h3, h4, h5, h6, h7]
      cases (env 0 && env 1) <;> cases maj3Val (env 2) (env 3) (env 4) <;>
        cases maj3Val (env 5) (env 6) (env 7) <;> rfl)
  · intro T hT
    by_cases hle18 : T.size ≤ 18
    · exfalso
      have hc0 : 1 ≤ T.varCount 0 :=
        varCount_pos_of_dependsOn (i := 0) ⟨fin8Env false true true true false false false false, by decide⟩ T hT
      have hc0_ge2 : 2 ≤ T.varCount 0 := by
        by_cases h1 : T.varCount 0 = 1
        · have := f8_single_bin_lower T hT (Or.inl h1); omega
        · omega
      obtain ⟨T', T7, hres, _, hT7eval, hT7sz, _⟩ := f8_restrict_bin_to_k7 T hT (k := 0) (m := 1) (Or.inl ⟨rfl, rfl⟩)
      have hdel := size_add_deleted_le (singleAssign 0 true) hres (T.leavesOf_nodup 0)
        (fun p hp => (List.mem_filter.mp hp).1)
        (fun p hp => by rcases (mem_leavesOf_iff 0 T p).mp hp with ⟨pol, hs⟩
                        exact not_mem_surviving_of_assigned (singleAssign 0 true) hres hs (b := true) (by simp [singleAssign]))
      rw [leavesOf_length] at hdel
      have h17 := formulaSize_le T7 hT7eval
      rw [k7_formula_size] at h17; omega
    · omega

theorem f8d_formula_size : formulaSize (fnDual f8) = 19 := by
  rw [formulaSize_fnDual, f8_formula_size]


theorem f8_min_rigidity (T : Formula (Fin 8)) (hT : T.eval = f8) (hsz : T.size = 19) :
    T.varCount 0 = 2 ∧ T.varCount 1 = 2 ∧
    (∀ p ∈ T.leavesOf 0, T.absorbVal p = some false) ∧
    (∀ p ∈ T.leavesOf 1, T.absorbVal p = some false) := by
  have hmin : T.size = formulaSize f8 := by rw [f8_formula_size, hsz]
  have hge2 : 2 ≤ T.size := by omega
  have hcheck : ∀ (k m : Fin 8), (k = 0 ∧ m = 1) ∨ (k = 1 ∧ m = 0) →
      T.varCount k = 2 ∧ ∀ p ∈ T.leavesOf k, T.absorbVal p = some false := by
    intro k m hkm
    have hck_pos : 1 ≤ T.varCount k := by
      rcases hkm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact varCount_pos_of_dependsOn (i := 0) ⟨fin8Env false true true true false false false false, by decide⟩ T hT
      · exact varCount_pos_of_dependsOn (i := 1) ⟨fin8Env true false true true false false false false, by decide⟩ T hT
    have hck_ge2 : 2 ≤ T.varCount k := by
      by_cases h1 : T.varCount k = 1
      · have hor : T.varCount 0 = 1 ∨ T.varCount 1 = 1 := by
          rcases hkm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl h1
          · exact Or.inr h1
        have := f8_single_bin_lower T hT hor; omega
      · omega
    obtain ⟨T', T7, hres, _, hT7eval, hT7sz, _⟩ := f8_restrict_bin_to_k7 T hT hkm
    have h17 : 17 ≤ T'.size := by
      have := formulaSize_le T7 hT7eval; rw [k7_formula_size] at this; omega
    have hbound := lemma1_restrict_size_le_of_val f8_not_const hT hmin hge2 k true hres
    have hck_eq2 : T.varCount k = 2 := by omega
    refine ⟨hck_eq2, fun p hp => ?_⟩
    rcases (mem_leavesOf_iff k T p).mp hp with ⟨pol, hsub⟩
    obtain ⟨pa, d, _, S, ε, hpd, _, hsib, habs⟩ :=
      absorbVal_isSome_of_size_ge_two hge2 ((mem_leafPos_iff T p).mpr ⟨k, pol, hsub⟩)
    cases ε
    · exact habs
    · exfalso
      have hp_in : p ∈ (T.leavesOf k).filter (fun q => T.absorbVal q == some true) :=
        List.mem_filter.mpr ⟨hp, by simp [habs]⟩
      have h1le := sibSum_ge_one hge2 hp_in ((mem_leafPos_iff T p).mpr ⟨k, pol, hsub⟩)
      have := Nat.le_trans (Nat.add_le_add_left h1le (T'.size + T.varCount k)) hbound
      omega
  obtain ⟨hc0, ha0⟩ := hcheck 0 1 (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨hc1, ha1⟩ := hcheck 1 0 (Or.inr ⟨rfl, rfl⟩)
  exact ⟨hc0, hc1, ha0, ha1⟩


theorem f8d_min_rigidity (T : Formula (Fin 8)) (hT : T.eval = fnDual f8) (hsz : T.size = 19) :
    T.varCount 0 = 2 ∧ T.varCount 1 = 2 ∧
    (∀ p ∈ T.leavesOf 0, T.absorbVal p = some true) ∧
    (∀ p ∈ T.leavesOf 1, T.absorbVal p = some true) := by
  have hTd : T.dual.eval = f8 := funext fun env => by simp [eval_dual, hT, fnDual]
  obtain ⟨hc0, hc1, ha0, ha1⟩ := f8_min_rigidity T.dual hTd (by simpa using hsz)
  simp only [varCount_dual] at hc0 hc1
  refine ⟨hc0, hc1, ?_, ?_⟩
  · intro p hp
    have hpd : p ∈ T.dual.leavesOf 0 := by
      rcases (mem_leavesOf_iff 0 T p).mp hp with ⟨pol, hs⟩
      exact (mem_leavesOf_iff 0 T.dual p).mpr ⟨pol, by rw [subAt_dual, hs]; rfl⟩
    have h := ha0 p hpd
    rw [absorbVal_dual] at h
    cases hv : T.absorbVal p with
    | none => simp [hv] at h
    | some b => cases b <;> simp [hv] at h ⊢
  · intro p hp
    have hpd : p ∈ T.dual.leavesOf 1 := by
      rcases (mem_leavesOf_iff 1 T p).mp hp with ⟨pol, hs⟩
      exact (mem_leavesOf_iff 1 T.dual p).mpr ⟨pol, by rw [subAt_dual, hs]; rfl⟩
    have h := ha1 p hpd
    rw [absorbVal_dual] at h
    cases hv : T.absorbVal p with
    | none => simp [hv] at h
    | some b => cases b <;> simp [hv] at h ⊢

end Maj3FormulaSize
