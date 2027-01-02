module

public import Maj3FormulaSize.Symmetry

@[expose] public section

namespace Maj3FormulaSize




abbrev Pos := List Bool


def Incomp (p q : Pos) : Prop := ¬ (p <+: q) ∧ ¬ (q <+: p)

theorem incomp_symm {p q : Pos} (h : Incomp p q) : Incomp q p := ⟨h.2, h.1⟩

theorem prefix_trichotomy (p q : Pos) : p <+: q ∨ q <+: p ∨ Incomp p q := by
  by_cases h1 : p <+: q
  · exact Or.inl h1
  · by_cases h2 : q <+: p
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)

theorem incomp_cons_diff (d₁ d₂ : Bool) (hd : d₁ ≠ d₂) (p q : Pos) :
    Incomp (d₁ :: p) (d₂ :: q) := by
  constructor
  · rintro ⟨t, ht⟩; simp at ht; exact hd ht.1
  · rintro ⟨t, ht⟩; simp at ht; exact hd ht.1.symm

theorem prefix_cons_iff (d : Bool) (p q : Pos) : (d :: p) <+: (d :: q) ↔ p <+: q := by
  constructor
  · rintro ⟨t, ht⟩; simp at ht; exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩; exact ⟨t, by simp [ht]⟩

theorem prefix_append_left_iff (w p q : Pos) : (w ++ p) <+: (w ++ q) ↔ p <+: q := by
  induction w with
  | nil => simp
  | cons d w ih => simp [List.cons_append, ih]

theorem incomp_cons_iff (d : Bool) (p q : Pos) : Incomp (d :: p) (d :: q) ↔ Incomp p q := by
  simp [Incomp]

theorem prefix_trans {p q r : Pos} (h1 : p <+: q) (h2 : q <+: r) : p <+: r := by
  rcases h1 with ⟨t1, rfl⟩
  rcases h2 with ⟨t2, rfl⟩
  exact ⟨t1 ++ t2, by rw [List.append_assoc]⟩

theorem prefix_antisymm {p q : Pos} (h1 : p <+: q) (h2 : q <+: p) : p = q := by
  rcases h1 with ⟨t1, h1⟩
  rcases h2 with ⟨t2, h2⟩
  have hlen : p.length = q.length := by
    have := congrArg List.length h1
    have := congrArg List.length h2
    simp at *; omega
  have ht1 : t1 = [] := by
    have := congrArg List.length h1
    simp at this
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst ht1; simpa using h1

theorem incomp_of_prefix_incomp {u₁ u₂ v₁ v₂ : Pos}
    (h : Incomp u₁ u₂) (h1 : u₁ <+: v₁) (h2 : u₂ <+: v₂) : Incomp v₁ v₂ := by
  constructor
  · intro hv
    rcases prefix_comparable_of_common_desc (prefix_trans h1 hv) h2 with hc | hc
    · exact h.1 hc
    · exact h.2 hc
  · intro hv
    rcases prefix_comparable_of_common_desc h1 (prefix_trans h2 hv) with hc | hc
    · exact h.1 hc
    · exact h.2 hc
where
  prefix_comparable_of_common_desc {u v p : Pos} (hu : u <+: p) (hv : v <+: p) :
      u <+: v ∨ v <+: u := by
    induction u generalizing v p with
    | nil => exact Or.inl List.nil_prefix
    | cons a us ih =>
      cases v with
      | nil => exact Or.inr List.nil_prefix
      | cons b vs =>
        cases p with
        | nil => rcases hu with ⟨t, ht⟩; cases ht
        | cons c ps =>
          rcases hu with ⟨tu, htu⟩
          rcases hv with ⟨tv, htv⟩
          simp at htu htv
          have hab : a = b := htu.1.trans htv.1.symm
          subst hab
          rcases ih ⟨tu, htu.2⟩ ⟨tv, htv.2⟩ with h' | h'
          · exact Or.inl ((prefix_cons_iff a us vs).mpr h')
          · exact Or.inr ((prefix_cons_iff a vs us).mpr h')


theorem prefix_comparable_of_common_desc {u v p : Pos} (hu : u <+: p) (hv : v <+: p) :
    u <+: v ∨ v <+: u := by
  induction u generalizing v p with
  | nil => exact Or.inl List.nil_prefix
  | cons a us ih =>
    cases v with
    | nil => exact Or.inr List.nil_prefix
    | cons b vs =>
      cases p with
      | nil => rcases hu with ⟨t, ht⟩; cases ht
      | cons c ps =>
        rcases hu with ⟨tu, htu⟩
        rcases hv with ⟨tv, htv⟩
        simp at htu htv
        have hab : a = b := htu.1.trans htv.1.symm
        subst hab
        rcases ih ⟨tu, htu.2⟩ ⟨tv, htv.2⟩ with h | h
        · exact Or.inl ((prefix_cons_iff a us vs).mpr h)
        · exact Or.inr ((prefix_cons_iff a vs us).mpr h)


theorem prefix_parent_of_strict_prefix {u pa : Pos} {d : Bool}
    (hpref : u <+: pa ++ [d]) (hne : u ≠ pa ++ [d]) : u <+: pa := by
  rcases hpref with ⟨t, ht⟩
  cases t with
  | nil => simp at ht; exact absurd ht hne
  | cons b bs =>
    have hlen : u.length ≤ pa.length := by
      have := congrArg List.length ht; simp at this; omega
    rcases prefix_comparable_of_common_desc ⟨b :: bs, ht⟩ ⟨[d], rfl⟩ with h | h
    · exact h
    · rcases h with ⟨s, hs⟩
      have hs0 : s = [] := by
        have := congrArg List.length hs; simp at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hs0; simp at hs; subst hs; exact List.prefix_refl _


def splitLast : Pos → Option (Pos × Bool)
  | [] => none
  | [d] => some ([], d)
  | a :: b :: rest => (splitLast (b :: rest)).map (fun (pa, d) => (a :: pa, d))

theorem splitLast_append (pa : Pos) (d : Bool) : splitLast (pa ++ [d]) = some (pa, d) := by
  induction pa with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b bs =>
      change (splitLast (b :: (bs ++ [d]))).map (fun (p, d) => (a :: p, d)) = some (a :: b :: bs, d)
      rw [show b :: (bs ++ [d]) = (b :: bs) ++ [d] from rfl, ih]
      rfl

theorem splitLast_eq_some_iff (p pa : Pos) (d : Bool) :
    splitLast p = some (pa, d) ↔ p = pa ++ [d] := by
  constructor
  · intro h
    induction p generalizing pa with
    | nil => simp [splitLast] at h
    | cons a rest ih =>
      cases rest with
      | nil => simp [splitLast] at h; rcases h with ⟨rfl, rfl⟩; rfl
      | cons b bs =>
        simp only [splitLast, Option.map_eq_some_iff] at h
        rcases h with ⟨⟨pa', d'⟩, h1, h2⟩
        cases h2
        have := ih pa' h1
        simpa using congrArg (a :: ·) this
  · rintro rfl; exact splitLast_append pa d

theorem splitLast_of_ne_nil {p : Pos} (hp : p ≠ []) : ∃ pa d, p = pa ++ [d] := by
  induction p with
  | nil => exact absurd rfl hp
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨[], a, rfl⟩
    | cons b bs =>
      obtain ⟨pa, d, h⟩ := ih (by simp)
      exact ⟨a :: pa, d, by simp [h]⟩


def sibPos (p : Pos) : Option Pos :=
  (splitLast p).map (fun (pa, d) => pa ++ [!d])

theorem sibPos_append (pa : Pos) (d : Bool) : sibPos (pa ++ [d]) = some (pa ++ [!d]) := by
  simp [sibPos, splitLast_append]

theorem sibPos_involutive {p q : Pos} (h : sibPos p = some q) : sibPos q = some p := by
  simp only [sibPos, Option.map_eq_some_iff] at h
  rcases h with ⟨⟨pa, d⟩, hsp, rfl⟩
  rw [splitLast_eq_some_iff] at hsp
  subst hsp
  simp [sibPos_append]

theorem sibPos_inj {p₁ p₂ q : Pos} (h₁ : sibPos p₁ = some q) (h₂ : sibPos p₂ = some q) :
    p₁ = p₂ := by
  have := (sibPos_involutive h₁).symm.trans (sibPos_involutive h₂)
  cases this; rfl

theorem incomp_sib (pa : Pos) (d : Bool) : Incomp (pa ++ [d]) (pa ++ [!d]) := by
  induction pa with
  | nil => exact incomp_cons_diff d (!d) (by cases d <;> decide) [] []
  | cons a rest ih =>
    simpa [List.cons_append, incomp_cons_iff] using ih



theorem list_length_le_of_subset_nodup {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x, x ∈ l₁ → x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, hnd'⟩
    have ha₂ : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x, x ∈ as → x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => ha (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih hnd' hsub'
    have her : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha₂]
      have hpos : 1 ≤ l₂.length := by
        cases l₂ with
        | nil => cases ha₂
        | cons _ _ => simp
      omega
    simp only [List.length_cons]
    omega

theorem list_eq_of_subset_nodup_length {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (hnd₁ : l₁.Nodup) (_hnd₂ : l₂.Nodup) (hsub : ∀ x, x ∈ l₁ → x ∈ l₂)
    (hlen : l₁.length = l₂.length) : ∀ x, x ∈ l₂ → x ∈ l₁ := by
  intro x hx
  exact Classical.byContradiction fun hnot => by
    have hnd' : (x :: l₁).Nodup := List.nodup_cons.mpr ⟨hnot, hnd₁⟩
    have hsub' : ∀ y, y ∈ x :: l₁ → y ∈ l₂ := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hx
      · exact hsub y hy'
    have hle := list_length_le_of_subset_nodup hnd' hsub'
    simp at hle; omega

theorem list_length_filter_add_not {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    cases h : p a <;> simp [h] <;> omega

theorem list_length_le_of_inj {α β : Type} [DecidableEq β] {l₁ : List α} {l₂ : List β}
    (hnd : l₁.Nodup) (f : α → β)
    (hinj : ∀ a b, a ∈ l₁ → b ∈ l₁ → f a = f b → a = b)
    (hmem : ∀ a, a ∈ l₁ → f a ∈ l₂) : l₁.length ≤ l₂.length := by
  have hnd_map : (l₁.map f).Nodup := by
    clear hmem l₂
    induction l₁ with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      rcases List.nodup_cons.mp hnd with ⟨ha, hnd'⟩
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd' (fun x y hx hy => hinj x y (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy))⟩
      intro hm
      rcases List.mem_map.mp hm with ⟨b, hb, hfb⟩
      have heq := hinj b a (List.mem_cons_of_mem a hb) (List.mem_cons_self ..) hfb
      exact ha (heq ▸ hb)
  have hsub : ∀ y, y ∈ l₁.map f → y ∈ l₂ := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨a, ha, rfl⟩
    exact hmem a ha
  have hle := list_length_le_of_subset_nodup hnd_map hsub
  simpa using hle


theorem bool_pigeonhole {α : Type} (l : List α) (c : α → Bool) :
    ∃ b : Bool, (l.length + 1) / 2 ≤ (l.filter (fun x => c x == b)).length := by
  have hsum : (l.filter (fun x => c x == true)).length +
      (l.filter (fun x => c x == false)).length = l.length := by
    have h1 := list_length_filter_add_not (fun x => c x == true) l
    have h2 : (fun x => !(c x == true)) = (fun x => c x == false) := by
      funext x; cases c x <;> rfl
    rw [h2] at h1; exact h1
  by_cases hcmp : (l.filter (fun x => c x == false)).length ≤ (l.filter (fun x => c x == true)).length
  · exact ⟨true, by omega⟩
  · exact ⟨false, by omega⟩



namespace Formula


def subAt {α : Type} : Formula α → Pos → Option (Formula α)
  | T, [] => some T
  | .node _ l _, false :: p => l.subAt p
  | .node _ _ r, true  :: p => r.subAt p
  | .lit _ _, _ :: _ => none

theorem subAt_append {α : Type} (T : Formula α) (p q : Pos) :
    T.subAt (p ++ q) = (T.subAt p).bind (fun S => S.subAt q) := by
  induction T generalizing p with
  | lit _ _ => cases p <;> simp [subAt]
  | node _ l r ihl ihr =>
    cases p with
    | nil => simp [subAt]
    | cons d p' => cases d <;> simp [subAt, ihl, ihr]


def leafPos {α : Type} : Formula α → List Pos
  | .lit _ _ => [[]]
  | .node _ l r => l.leafPos.map (false :: ·) ++ r.leafPos.map (true :: ·)

theorem leafPos_length {α : Type} (T : Formula α) : T.leafPos.length = T.size := by
  induction T with
  | lit _ _ => rfl
  | node _ l r ihl ihr => simp [leafPos, size, ihl, ihr]

theorem leafPos_nodup {α : Type} (T : Formula α) : T.leafPos.Nodup := by
  induction T with
  | lit _ _ => simp [leafPos]
  | node _ l r ihl ihr =>
    refine list_nodup_append
      (list_nodup_map (fun _ _ h => (List.cons.inj h).2) ihl)
      (list_nodup_map (fun _ _ h => (List.cons.inj h).2) ihr) ?_
    intro x hx1 hx2
    rcases List.mem_map.mp hx1 with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hx2 with ⟨_, _, h⟩
    cases h

theorem mem_leafPos_iff {α : Type} (T : Formula α) (p : Pos) :
    p ∈ T.leafPos ↔ ∃ v pol, T.subAt p = some (.lit v pol) := by
  induction T generalizing p with
  | lit v pol =>
    cases p with
    | nil => simp [leafPos, subAt]
    | cons _ _ => simp [leafPos, subAt]
  | node op l r ihl ihr =>
    cases p with
    | nil => simp [leafPos, subAt]
    | cons d p' =>
      cases d
      · simp only [leafPos, List.mem_append, List.mem_map, subAt]
        constructor
        · rintro (⟨q, hq, h⟩ | ⟨_, _, h⟩)
          · cases h; exact (ihl p').mp hq
          · cases h
        · intro h; exact Or.inl ⟨p', (ihl p').mpr h, rfl⟩
      · simp only [leafPos, List.mem_append, List.mem_map, subAt]
        constructor
        · rintro (⟨_, _, h⟩ | ⟨q, hq, h⟩)
          · cases h
          · cases h; exact (ihr p').mp hq
        · intro h; exact Or.inr ⟨p', (ihr p').mpr h, rfl⟩

theorem leafPos_incomp {α : Type} {T : Formula α} {p q : Pos}
    (hp : p ∈ T.leafPos) (hq : q ∈ T.leafPos) (hne : p ≠ q) : Incomp p q := by
  rcases (mem_leafPos_iff T p).mp hp with ⟨vp, polp, hsubp⟩
  rcases (mem_leafPos_iff T q).mp hq with ⟨vq, polq, hsubq⟩
  constructor
  · rintro ⟨t, rfl⟩
    cases t with
    | nil => exact hne (by simp)
    | cons d ds =>
      rw [subAt_append, hsubp] at hsubq; simp [subAt] at hsubq
  · rintro ⟨t, rfl⟩
    cases t with
    | nil => exact hne (by simp)
    | cons d ds =>
      rw [subAt_append, hsubq] at hsubp; simp [subAt] at hsubp


def subtreeLeaves {α : Type} (T : Formula α) (u : Pos) : List Pos :=
  T.leafPos.filter (fun p => u.isPrefixOf p)

theorem isPrefixOf_iff_prefix (u p : Pos) : u.isPrefixOf p = true ↔ u <+: p := by
  induction u generalizing p with
  | nil => simp [List.isPrefixOf]
  | cons a us ih =>
    cases p with
    | nil => simp [List.isPrefixOf]
    | cons b bs =>
      simp only [List.isPrefixOf, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨rfl, h⟩; exact (prefix_cons_iff a us bs).mpr ((ih bs).mp h)
      · rintro ⟨t, ht⟩; simp at ht; rcases ht with ⟨rfl, h⟩; exact ⟨rfl, (ih bs).mpr ⟨t, h⟩⟩

theorem mem_subtreeLeaves_iff {α : Type} (T : Formula α) (u p : Pos) :
    p ∈ T.subtreeLeaves u ↔ p ∈ T.leafPos ∧ u <+: p := by
  simp [subtreeLeaves]

theorem subtreeLeaves_nodup {α : Type} (T : Formula α) (u : Pos) : (T.subtreeLeaves u).Nodup :=
  T.leafPos_nodup.filter _

theorem subtreeLeaves_eq_map {α : Type} {T S : Formula α} {u : Pos}
    (h : T.subAt u = some S) : T.subtreeLeaves u = S.leafPos.map (u ++ ·) := by
  induction T generalizing u with
  | lit v pol =>
    cases u with
    | nil => simp [subAt] at h; subst h; simp [subtreeLeaves, leafPos, List.isPrefixOf]
    | cons _ _ => simp [subAt] at h
  | node op l r ihl ihr =>
    cases u with
    | nil =>
      simp [subAt] at h; subst h
      simp [subtreeLeaves, List.isPrefixOf]
    | cons d u' =>
      cases d
      · simp only [subAt] at h
        have ih := ihl h
        simp only [subtreeLeaves, leafPos, List.filter_append, List.filter_map]
        have hright : (r.leafPos.filter ((false :: u').isPrefixOf ∘ (true :: ·))) = [] := by
          apply List.filter_eq_nil_iff.mpr; intro p _; simp [List.isPrefixOf]
        rw [hright, List.map_nil, List.append_nil]
        have hleft : (l.leafPos.filter ((false :: u').isPrefixOf ∘ (false :: ·))) = l.subtreeLeaves u' := by
          apply List.filter_congr; intro p _; simp [List.isPrefixOf]
        rw [hleft, ih, List.map_map]; simp [Function.comp]
      · simp only [subAt] at h
        have ih := ihr h
        simp only [subtreeLeaves, leafPos, List.filter_append, List.filter_map]
        have hleft : (l.leafPos.filter ((true :: u').isPrefixOf ∘ (false :: ·))) = [] := by
          apply List.filter_eq_nil_iff.mpr; intro p _; simp [List.isPrefixOf]
        rw [hleft, List.map_nil, List.nil_append]
        have hright : (r.leafPos.filter ((true :: u').isPrefixOf ∘ (true :: ·))) = r.subtreeLeaves u' := by
          apply List.filter_congr; intro p _; simp [List.isPrefixOf]
        rw [hright, ih, List.map_map]; simp [Function.comp]

theorem subtreeLeaves_length {α : Type} {T S : Formula α} {u : Pos}
    (h : T.subAt u = some S) : (T.subtreeLeaves u).length = S.size := by
  rw [subtreeLeaves_eq_map h, List.length_map, leafPos_length]

theorem subtreeLeaves_nonempty {α : Type} {T S : Formula α} {u : Pos}
    (h : T.subAt u = some S) : ∃ p, p ∈ T.subtreeLeaves u := by
  have hlen : 1 ≤ (T.subtreeLeaves u).length := by rw [subtreeLeaves_length h]; exact S.size_pos
  cases hl : T.subtreeLeaves u with
  | nil => simp [hl] at hlen
  | cons p _ => exact ⟨p, by simp⟩

theorem subtreeLeaves_disjoint_of_incomp {α : Type} (T : Formula α) {u₁ u₂ : Pos}
    (hin : Incomp u₁ u₂) : ∀ p, p ∈ T.subtreeLeaves u₁ → p ∉ T.subtreeLeaves u₂ := by
  intro p h1 h2
  rw [mem_subtreeLeaves_iff] at h1 h2
  rcases prefix_comparable_of_common_desc h1.2 h2.2 with h | h
  · exact hin.1 h
  · exact hin.2 h


def varAt {α : Type} (T : Formula α) (p : Pos) : Option α :=
  match T.subAt p with
  | some (.lit v _) => some v
  | _ => none


def polAt {α : Type} (T : Formula α) (p : Pos) : Option Bool :=
  match T.subAt p with
  | some (.lit _ pol) => some pol
  | _ => none


def leavesOf {α : Type} [DecidableEq α] (x : α) (T : Formula α) : List Pos :=
  T.leafPos.filter (fun p => T.varAt p == some x)

theorem leavesOf_nodup {α : Type} [DecidableEq α] (x : α) (T : Formula α) :
    (T.leavesOf x).Nodup :=
  T.leafPos_nodup.filter _

theorem mem_leavesOf_iff {α : Type} [DecidableEq α] (x : α) (T : Formula α) (p : Pos) :
    p ∈ T.leavesOf x ↔ ∃ pol, T.subAt p = some (.lit x pol) := by
  simp only [leavesOf, List.mem_filter, beq_iff_eq, mem_leafPos_iff, varAt]
  constructor
  · rintro ⟨⟨v, pol, hsub⟩, hv⟩
    rw [hsub] at hv; cases hv; exact ⟨pol, hsub⟩
  · rintro ⟨pol, hsub⟩
    exact ⟨⟨x, pol, hsub⟩, by rw [hsub]⟩

theorem leavesOf_length {α : Type} [DecidableEq α] (x : α) (T : Formula α) :
    (T.leavesOf x).length = T.varCount x := by
  induction T with
  | lit v pol =>
    simp only [leavesOf, leafPos, List.filter_cons, List.filter_nil, varAt, subAt, varCount]
    by_cases h : v = x <;> simp [h]
  | node op l r ihl ihr =>
    simp only [leavesOf, leafPos, List.filter_append, List.length_append, List.filter_map,
      List.length_map, varCount]
    have hl : l.leafPos.filter ((fun p => (Formula.node op l r).varAt p == some x) ∘ (false :: ·)) =
        l.leavesOf x := by
      apply List.filter_congr; intro p _; simp [varAt, subAt]
    have hr : r.leafPos.filter ((fun p => (Formula.node op l r).varAt p == some x) ∘ (true :: ·)) =
        r.leavesOf x := by
      apply List.filter_congr; intro p _; simp [varAt, subAt]
    rw [hl, hr, ihl, ihr]


def parentOp {α : Type} (T : Formula α) (p : Pos) : Option GateOp :=
  match splitLast p with
  | some (pa, _) =>
    match T.subAt pa with
    | some (.node op _ _) => some op
    | _ => none
  | none => none


def absorbVal {α : Type} (T : Formula α) (p : Pos) : Option Bool :=
  match T.polAt p, T.parentOp p with
  | some pol, some op => some (if pol then op.absorb else !op.absorb)
  | _, _ => none

theorem evalLit_absorbVal {α : Type} {T : Formula α} {p : Pos} {v : α} {pol : Bool}
    {op : GateOp} {ε : Bool}
    (hsub : T.subAt p = some (.lit v pol))
    (hop : T.parentOp p = some op)
    (habs : T.absorbVal p = some ε) :
    evalLit pol ε = op.absorb := by
  simp only [absorbVal, polAt, hsub, hop] at habs
  cases habs
  cases pol <;> simp [evalLit]

theorem subAt_parent_of_leaf {α : Type} {T : Formula α} {p pa : Pos} {d : Bool}
    (hp : p ∈ T.leafPos) (hsp : p = pa ++ [d]) :
    ∃ op l r, T.subAt pa = some (.node op l r) ∧
      T.subAt (pa ++ [d]) = some (if d then r else l) ∧
      T.subAt (pa ++ [!d]) = some (if d then l else r) := by
  rcases (mem_leafPos_iff T p).mp hp with ⟨v, pol, hsub⟩
  rw [hsp, subAt_append] at hsub
  cases hpa : T.subAt pa with
  | none => simp [hpa] at hsub
  | some P =>
    cases P with
    | lit _ _ => simp [hpa, subAt] at hsub
    | node op l r =>
      refine ⟨op, l, r, rfl, ?_, ?_⟩
      · cases d <;> simp [subAt_append, hpa, subAt]
      · cases d <;> simp [subAt_append, hpa, subAt]

theorem absorbVal_isSome_of_size_ge_two {α : Type} {T : Formula α} (hsz : 2 ≤ T.size)
    {p : Pos} (hp : p ∈ T.leafPos) :
    ∃ pa d op S ε, p = pa ++ [d] ∧ T.parentOp p = some op ∧
      T.subAt (pa ++ [!d]) = some S ∧ T.absorbVal p = some ε := by
  have hpne : p ≠ [] := by
    intro h; subst h
    rcases (mem_leafPos_iff T []).mp hp with ⟨v, pol, hsub⟩
    simp [subAt] at hsub; subst hsub; simp [size] at hsz
  obtain ⟨pa, d, hpd⟩ := splitLast_of_ne_nil hpne
  obtain ⟨op, l, r, hpa, _, hsib⟩ := subAt_parent_of_leaf hp hpd
  rcases (mem_leafPos_iff T p).mp hp with ⟨v, pol, hsub⟩
  refine ⟨pa, d, op, if d then l else r, if pol then op.absorb else !op.absorb,
    hpd, ?_, hsib, ?_⟩
  · simp [parentOp, hpd, splitLast_append, hpa]
  · simp only [absorbVal, polAt, hsub, parentOp]
    rw [hpd, splitLast_append]
    simp [hpa]


theorem subAt_dual {α : Type} (T : Formula α) (p : Pos) :
    T.dual.subAt p = (T.subAt p).map Formula.dual := by
  induction T generalizing p with
  | lit _ _ => cases p <;> simp [dual, subAt]
  | node _ l r ihl ihr =>
    cases p with
    | nil => simp [dual, subAt]
    | cons d p' => cases d <;> simp [dual, subAt, ihl, ihr]

theorem leafPos_dual {α : Type} (T : Formula α) : T.dual.leafPos = T.leafPos := by
  induction T with
  | lit _ _ => rfl
  | node _ l r ihl ihr => simp [dual, leafPos, ihl, ihr]

theorem absorbVal_dual {α : Type} (T : Formula α) (p : Pos) :
    T.dual.absorbVal p = (T.absorbVal p).map Bool.not := by
  simp only [absorbVal, polAt, parentOp, subAt_dual]
  cases hp : T.subAt p with
  | none => simp
  | some S =>
    cases S with
    | node _ _ _ => simp [dual]
    | lit v pol =>
      simp only [Option.map_some, dual]
      cases hsp : splitLast p with
      | none => simp
      | some pad =>
        simp only
        cases hpa : T.subAt pad.1 with
        | none => simp
        | some P =>
          cases P with
          | lit _ _ => simp [dual]
          | node op l r =>
            cases pol <;> cases op <;> simp [dual, GateOp.dual, GateOp.absorb]





def origPos {α : Type} (assign : α → Option Bool) : Formula α → Pos → Option Pos
  | .lit v _, [] =>
    match assign v with
    | none => some []
    | some _ => none
  | .lit _ _, _ :: _ => none
  | .node op l r, q =>
    match l.restrict assign, r.restrict assign with
    | .inl b, .inr _ =>
      if b = op.absorb then none else (origPos assign r q).map (true :: ·)
    | .inr _, .inl c =>
      if c = op.absorb then none else (origPos assign l q).map (false :: ·)
    | .inr _, .inr _ =>
      match q with
      | [] => some []
      | false :: q' => (origPos assign l q').map (false :: ·)
      | true  :: q' => (origPos assign r q').map (true :: ·)
    | .inl _, .inl _ => none

theorem origPos_subAt {α : Type} (assign : α → Option Bool) {T T' : Formula α}
    (hres : T.restrict assign = .inr T') {q : Pos} {S' : Formula α}
    (hq : T'.subAt q = some S') :
    ∃ u S, origPos assign T q = some u ∧ T.subAt u = some S ∧ S.restrict assign = .inr S' := by
  induction T generalizing T' q S' with
  | lit v pol =>
    simp only [restrict] at hres
    cases ha : assign v <;> simp [ha] at hres
    subst hres
    cases q with
    | nil =>
      simp [subAt] at hq; subst hq
      exact ⟨[], .lit v pol, by simp [origPos, ha], rfl, by simp [restrict, ha]⟩
    | cons _ _ => simp [subAt] at hq
  | node op l r ihl ihr =>
    simp only [restrict] at hres
    cases hl : l.restrict assign with
    | inl b =>
      cases hr : r.restrict assign with
      | inl c => simp [hl, hr] at hres
      | inr r' =>
        simp [hl, hr] at hres
        split at hres
        · cases hres
        · rename_i hba
          cases hres
          obtain ⟨u, S, horig, hsub, hSr⟩ := ihr hr hq
          exact ⟨true :: u, S, by simp [origPos, hl, hr, hba, horig],
            by simpa [subAt] using hsub, hSr⟩
    | inr l' =>
      cases hr : r.restrict assign with
      | inl c =>
        simp [hl, hr] at hres
        split at hres
        · cases hres
        · rename_i hca
          cases hres
          obtain ⟨u, S, horig, hsub, hSr⟩ := ihl hl hq
          exact ⟨false :: u, S, by simp [origPos, hl, hr, hca, horig],
            by simpa [subAt] using hsub, hSr⟩
      | inr r' =>
        simp [hl, hr] at hres
        cases hres
        cases q with
        | nil =>
          simp [subAt] at hq; subst hq
          exact ⟨[], .node op l r, by simp [origPos, hl, hr], rfl, by simp [restrict, hl, hr]⟩
        | cons d q' =>
          cases d
          · simp only [subAt] at hq
            obtain ⟨u, S, horig, hsub, hSr⟩ := ihl hl hq
            exact ⟨false :: u, S, by simp [origPos, hl, hr, horig],
              by simpa [subAt] using hsub, hSr⟩
          · simp only [subAt] at hq
            obtain ⟨u, S, horig, hsub, hSr⟩ := ihr hr hq
            exact ⟨true :: u, S, by simp [origPos, hl, hr, horig],
              by simpa [subAt] using hsub, hSr⟩

theorem origPos_prefix_iff {α : Type} (assign : α → Option Bool) (T : Formula α)
    {q₁ q₂ u₁ u₂ : Pos}
    (h₁ : origPos assign T q₁ = some u₁) (h₂ : origPos assign T q₂ = some u₂) :
    q₁ <+: q₂ ↔ u₁ <+: u₂ := by
  induction T generalizing q₁ q₂ u₁ u₂ with
  | lit v pol =>
    cases q₁ <;> cases q₂ <;> simp [origPos] at h₁ h₂
    cases ha : assign v <;> simp [ha] at h₁ h₂
    subst h₁; subst h₂; simp
  | node op l r ihl ihr =>
    simp only [origPos] at h₁ h₂
    cases hl : l.restrict assign <;> cases hr : r.restrict assign <;> simp [hl, hr] at h₁ h₂
    · rcases h₁ with ⟨_, w₁, hw₁, rfl⟩
      rcases h₂ with ⟨_, w₂, hw₂, rfl⟩
      rw [prefix_cons_iff]; exact ihr hw₁ hw₂
    · rcases h₁ with ⟨_, w₁, hw₁, rfl⟩
      rcases h₂ with ⟨_, w₂, hw₂, rfl⟩
      rw [prefix_cons_iff]; exact ihl hw₁ hw₂
    · cases q₁ with
      | nil => cases h₁; simp
      | cons d₁ q₁' =>
        cases q₂ with
        | nil =>
          cases h₂
          cases d₁
          · rcases Option.map_eq_some_iff.mp h₁ with ⟨w₁, _, rfl⟩; simp
          · rcases Option.map_eq_some_iff.mp h₁ with ⟨w₁, _, rfl⟩; simp
        | cons d₂ q₂' =>
          cases d₁ <;> cases d₂
          · rcases Option.map_eq_some_iff.mp h₁ with ⟨w₁, hw₁, rfl⟩
            rcases Option.map_eq_some_iff.mp h₂ with ⟨w₂, hw₂, rfl⟩
            rw [prefix_cons_iff, prefix_cons_iff]; exact ihl hw₁ hw₂
          · rcases Option.map_eq_some_iff.mp h₁ with ⟨w₁, _, rfl⟩
            rcases Option.map_eq_some_iff.mp h₂ with ⟨w₂, _, rfl⟩
            constructor <;> (rintro ⟨t, ht⟩; simp at ht)
          · rcases Option.map_eq_some_iff.mp h₁ with ⟨w₁, _, rfl⟩
            rcases Option.map_eq_some_iff.mp h₂ with ⟨w₂, _, rfl⟩
            constructor <;> (rintro ⟨t, ht⟩; simp at ht)
          · rcases Option.map_eq_some_iff.mp h₁ with ⟨w₁, hw₁, rfl⟩
            rcases Option.map_eq_some_iff.mp h₂ with ⟨w₂, hw₂, rfl⟩
            rw [prefix_cons_iff, prefix_cons_iff]; exact ihr hw₁ hw₂

theorem origPos_inj {α : Type} (assign : α → Option Bool) (T : Formula α)
    {q₁ q₂ u : Pos}
    (h₁ : origPos assign T q₁ = some u) (h₂ : origPos assign T q₂ = some u) :
    q₁ = q₂ :=
  prefix_antisymm
    ((origPos_prefix_iff assign T h₁ h₂).mpr (List.prefix_refl u))
    ((origPos_prefix_iff assign T h₂ h₁).mpr (List.prefix_refl u))



theorem origPos_append {α : Type} (assign : α → Option Bool) {T T' : Formula α}
    (hres : T.restrict assign = .inr T') {qa pa : Pos} {S : Formula α}
    (hor : origPos assign T qa = some pa) (hsub : T.subAt pa = some S) (q' : Pos) :
    origPos assign T (qa ++ q') = (origPos assign S q').map (pa ++ ·) := by
  induction T generalizing T' qa pa with
  | lit v pol =>
    cases qa <;> simp [origPos] at hor
    cases ha : assign v <;> simp [ha] at hor
    subst hor; simp [subAt] at hsub; subst hsub; simp
  | node op l r ihl ihr =>
    simp only [restrict] at hres
    simp only [origPos] at hor
    cases hl : l.restrict assign <;> cases hr : r.restrict assign <;> simp [hl, hr] at hres hor
    · split at hres
      · cases hres
      · rename_i hba; simp [hba] at hor; cases hres
        rcases hor with ⟨u, hu, rfl⟩
        simp only [subAt] at hsub
        simp only [origPos, hl, hr, hba, ↓reduceIte, ihr hr hu hsub, Option.map_map]
        rfl
    · split at hres
      · cases hres
      · rename_i hca; simp [hca] at hor; cases hres
        rcases hor with ⟨u, hu, rfl⟩
        simp only [subAt] at hsub
        simp only [origPos, hl, hr, hca, ↓reduceIte, ihl hl hu hsub, Option.map_map]
        rfl
    · cases hres
      cases qa with
      | nil =>
        cases hor; simp [subAt] at hsub; subst hsub; simp
      | cons d qa' =>
        cases d
        · rcases Option.map_eq_some_iff.mp hor with ⟨u, hu, rfl⟩
          simp only [subAt] at hsub
          simp only [List.cons_append, origPos, hl, hr, ihl hl hu hsub, Option.map_map]
          rfl
        · rcases Option.map_eq_some_iff.mp hor with ⟨u, hu, rfl⟩
          simp only [subAt] at hsub
          simp only [List.cons_append, origPos, hl, hr, ihr hr hu hsub, Option.map_map]
          rfl

theorem origPos_ancestor_not_const {α : Type} (assign : α → Option Bool) {T T' : Formula α}
    (hres : T.restrict assign = .inr T') {q p w : Pos}
    (horig : origPos assign T q = some p) (hw : w <+: p) :
    ∃ S S', T.subAt w = some S ∧ S.restrict assign = .inr S' := by
  induction T generalizing T' q p w with
  | lit v pol =>
    cases q <;> simp [origPos] at horig
    cases ha : assign v <;> simp [ha] at horig
    subst horig
    cases w with
    | nil => exact ⟨.lit v pol, T', rfl, hres⟩
    | cons _ _ => rcases hw with ⟨t, ht⟩; cases ht
  | node op l r ihl ihr =>
    cases w with
    | nil => exact ⟨.node op l r, T', rfl, hres⟩
    | cons d w' =>
      simp only [restrict] at hres
      simp only [origPos] at horig
      cases hl : l.restrict assign <;> cases hr : r.restrict assign <;> simp [hl, hr] at hres horig
      · split at hres
        · cases hres
        · rename_i hba; simp [hba] at horig
          rcases horig with ⟨u, hu, rfl⟩
          cases d
          · rcases hw with ⟨t, ht⟩; simp at ht
          · exact ihr hr hu ((prefix_cons_iff true w' u).mp hw)
      · split at hres
        · cases hres
        · rename_i hca; simp [hca] at horig
          rcases horig with ⟨u, hu, rfl⟩
          cases d
          · exact ihl hl hu ((prefix_cons_iff false w' u).mp hw)
          · rcases hw with ⟨t, ht⟩; simp at ht
      · cases q with
        | nil => cases horig; rcases hw with ⟨t, ht⟩; cases ht
        | cons dq q' =>
          cases dq
          · rcases Option.map_eq_some_iff.mp horig with ⟨u, hu, rfl⟩
            cases d
            · exact ihl hl hu ((prefix_cons_iff false w' u).mp hw)
            · rcases hw with ⟨t, ht⟩; simp at ht
          · rcases Option.map_eq_some_iff.mp horig with ⟨u, hu, rfl⟩
            cases d
            · rcases hw with ⟨t, ht⟩; simp at ht
            · exact ihr hr hu ((prefix_cons_iff true w' u).mp hw)

theorem origPos_surj_of_node {α : Type} (assign : α → Option Bool) {T T' : Formula α}
    (hres : T.restrict assign = .inr T') {q p w : Pos}
    (horig : origPos assign T q = some p) (hw : w <+: p)
    {op : GateOp} {l r l' r' : Formula α}
    (hsubw : T.subAt w = some (.node op l r))
    (hl' : l.restrict assign = .inr l') (hr' : r.restrict assign = .inr r') :
    ∃ qw, qw <+: q ∧ origPos assign T qw = some w ∧ T'.subAt qw = some (.node op l' r') := by
  induction T generalizing T' q p w with
  | lit v pol =>
    cases w with
    | nil => simp [subAt] at hsubw
    | cons _ _ =>
      cases q <;> simp [origPos] at horig
      cases ha : assign v <;> simp [ha] at horig
      subst horig; rcases hw with ⟨t, ht⟩; cases ht
  | node op₀ l₀ r₀ ihl ihr =>
    simp only [restrict] at hres
    simp only [origPos] at horig
    cases w with
    | nil =>
      simp [subAt] at hsubw; rcases hsubw with ⟨rfl, rfl, rfl⟩
      simp [hl', hr'] at hres
      subst hres
      exact ⟨[], List.nil_prefix, by simp [origPos, hl', hr'], rfl⟩
    | cons d w' =>
      cases hl₀ : l₀.restrict assign <;> cases hr₀ : r₀.restrict assign <;>
        simp [hl₀, hr₀] at hres horig
      · split at hres
        · cases hres
        · rename_i hba; simp [hba] at horig; cases hres
          rcases horig with ⟨u, hu, rfl⟩
          cases d
          · rcases hw with ⟨t, ht⟩; simp at ht
          · simp only [subAt] at hsubw
            obtain ⟨qw, hqw, hor, hsubq⟩ := ihr hr₀ hu ((prefix_cons_iff true w' u).mp hw) hsubw
            exact ⟨qw, hqw, by simp [origPos, hl₀, hr₀, hba, hor], hsubq⟩
      · split at hres
        · cases hres
        · rename_i hca; simp [hca] at horig; cases hres
          rcases horig with ⟨u, hu, rfl⟩
          cases d
          · simp only [subAt] at hsubw
            obtain ⟨qw, hqw, hor, hsubq⟩ := ihl hl₀ hu ((prefix_cons_iff false w' u).mp hw) hsubw
            exact ⟨qw, hqw, by simp [origPos, hl₀, hr₀, hca, hor], hsubq⟩
          · rcases hw with ⟨t, ht⟩; simp at ht
      · cases hres
        cases q with
        | nil => cases horig; rcases hw with ⟨t, ht⟩; cases ht
        | cons dq q' =>
          cases dq
          · rcases Option.map_eq_some_iff.mp horig with ⟨u, hu, rfl⟩
            cases d
            · simp only [subAt] at hsubw
              obtain ⟨qw, hqw, hor, hsubq⟩ := ihl hl₀ hu ((prefix_cons_iff false w' u).mp hw) hsubw
              exact ⟨false :: qw, (prefix_cons_iff false qw q').mpr hqw,
                by simp [origPos, hl₀, hr₀, hor], by simpa [subAt] using hsubq⟩
            · rcases hw with ⟨t, ht⟩; simp at ht
          · rcases Option.map_eq_some_iff.mp horig with ⟨u, hu, rfl⟩
            cases d
            · rcases hw with ⟨t, ht⟩; simp at ht
            · simp only [subAt] at hsubw
              obtain ⟨qw, hqw, hor, hsubq⟩ := ihr hr₀ hu ((prefix_cons_iff true w' u).mp hw) hsubw
              exact ⟨true :: qw, (prefix_cons_iff true qw q').mpr hqw,
                by simp [origPos, hl₀, hr₀, hor], by simpa [subAt] using hsubq⟩

theorem origPos_leaf {α : Type} (assign : α → Option Bool) {T T' : Formula α}
    (hres : T.restrict assign = .inr T') {q : Pos} (hq : q ∈ T'.leafPos) :
    ∃ p v pol, origPos assign T q = some p ∧ p ∈ T.leafPos ∧
      T'.subAt q = some (.lit v pol) ∧ T.subAt p = some (.lit v pol) ∧ assign v = none := by
  rcases (mem_leafPos_iff T' q).mp hq with ⟨v, pol, hsubq⟩
  obtain ⟨p, S, horig, hsubp, hSres⟩ := origPos_subAt assign hres hsubq
  have hSlit : S = .lit v pol ∧ assign v = none := by
    clear hsubq hq
    induction T generalizing T' q p S with
    | lit v₀ pol₀ =>
      simp only [restrict] at hres
      cases ha : assign v₀ <;> simp [ha] at hres
      subst hres
      cases q <;> simp [origPos, ha] at horig
      subst horig; simp [subAt] at hsubp; subst hsubp
      simp [restrict, ha] at hSres; rcases hSres with ⟨rfl, rfl⟩; exact ⟨rfl, ha⟩
    | node op l r ihl ihr =>
      simp only [restrict] at hres
      simp only [origPos] at horig
      cases hl : l.restrict assign <;> cases hr : r.restrict assign <;>
        simp [hl, hr] at hres horig
      · split at hres
        · cases hres
        · rename_i hba; simp [hba] at horig; cases hres
          rcases horig with ⟨u, hu, rfl⟩
          simp only [subAt] at hsubp
          exact ihr (T' := _) hr (q := q) (p := u) (S := S) hu hsubp hSres
      · split at hres
        · cases hres
        · rename_i hca; simp [hca] at horig; cases hres
          rcases horig with ⟨u, hu, rfl⟩
          simp only [subAt] at hsubp
          exact ihl (T' := _) hl (q := q) (p := u) (S := S) hu hsubp hSres
      · cases hres
        cases q with
        | nil =>
          cases horig; simp [subAt] at hsubp; subst hsubp
          simp [restrict, hl, hr] at hSres
        | cons d q' =>
          cases d
          · rcases Option.map_eq_some_iff.mp horig with ⟨u, hu, rfl⟩
            simp only [subAt] at hsubp
            exact ihl (T' := _) hl (q := q') (p := u) (S := S) hu hsubp hSres
          · rcases Option.map_eq_some_iff.mp horig with ⟨u, hu, rfl⟩
            simp only [subAt] at hsubp
            exact ihr (T' := _) hr (q := q') (p := u) (S := S) hu hsubp hSres
  rcases hSlit with ⟨rfl, hav⟩
  exact ⟨p, v, pol, horig, (mem_leafPos_iff T p).mpr ⟨v, pol, hsubp⟩, hsubq, hsubp, hav⟩


def survivingLeaves {α : Type} (assign : α → Option Bool) (T T' : Formula α) : List Pos :=
  T'.leafPos.filterMap (origPos assign T)

theorem survivingLeaves_mem_iff {α : Type} (assign : α → Option Bool) {T T' : Formula α}
    (_hres : T.restrict assign = .inr T') (p : Pos) :
    p ∈ survivingLeaves assign T T' ↔ ∃ q, q ∈ T'.leafPos ∧ origPos assign T q = some p := by
  simp [survivingLeaves]

theorem survivingLeaves_subset {α : Type} (assign : α → Option Bool) {T T' : Formula α}
    (hres : T.restrict assign = .inr T') :
    ∀ p, p ∈ survivingLeaves assign T T' → p ∈ T.leafPos := by
  intro p hp
  rcases (survivingLeaves_mem_iff assign hres p).mp hp with ⟨q, hq, horig⟩
  rcases origPos_leaf assign hres hq with ⟨p', _, _, horig', hp', _, _, _⟩
  rw [horig] at horig'; cases horig'; exact hp'

theorem survivingLeaves_nodup {α : Type} (assign : α → Option Bool) {T T' : Formula α}
    (_hres : T.restrict assign = .inr T') : (survivingLeaves assign T T').Nodup := by
  have aux : ∀ (qs : List Pos), qs.Nodup → (qs.filterMap (origPos assign T)).Nodup := by
    intro qs hnd
    induction qs with
    | nil => exact List.nodup_nil
    | cons q qs ih =>
      rcases List.nodup_cons.mp hnd with ⟨hq, hnd'⟩
      cases ho : origPos assign T q with
      | none => simp [ho, ih hnd']
      | some p =>
        simp only [List.filterMap_cons, ho, List.nodup_cons]
        refine ⟨?_, ih hnd'⟩
        intro hm
        rcases List.mem_filterMap.mp hm with ⟨q', hq', ho'⟩
        have heq := origPos_inj assign T ho ho'
        exact hq (heq ▸ hq')
  exact aux T'.leafPos T'.leafPos_nodup

theorem survivingLeaves_length {α : Type} (assign : α → Option Bool) {T T' : Formula α}
    (hres : T.restrict assign = .inr T') : (survivingLeaves assign T T').length = T'.size := by
  have aux : ∀ (qs : List Pos), (∀ q ∈ qs, (origPos assign T q).isSome) →
      (qs.filterMap (origPos assign T)).length = qs.length := by
    intro qs hall
    induction qs with
    | nil => rfl
    | cons q qs ih =>
      have hs := hall q (List.mem_cons_self ..)
      cases ho : origPos assign T q with
      | none => simp [ho] at hs
      | some p =>
        simp [ho, ih (fun q' hq' => hall q' (List.mem_cons_of_mem q hq'))]
  rw [survivingLeaves, aux T'.leafPos, leafPos_length]
  intro q hq
  rcases origPos_leaf assign hres hq with ⟨p, _, _, ho, _, _, _, _⟩
  simp [ho]

theorem not_mem_surviving_of_const_ancestor {α : Type} (assign : α → Option Bool)
    {T T' : Formula α} (hres : T.restrict assign = .inr T')
    {w p : Pos} {S : Formula α} {b : Bool}
    (hsub : T.subAt w = some S) (hconst : S.restrict assign = .inl b) (hw : w <+: p) :
    p ∉ survivingLeaves assign T T' := by
  intro hm
  rcases (survivingLeaves_mem_iff assign hres p).mp hm with ⟨q, _, horig⟩
  obtain ⟨S', T'', hsub', hres'⟩ := origPos_ancestor_not_const assign hres horig hw
  rw [hsub] at hsub'; cases hsub'
  rw [hconst] at hres'; cases hres'

theorem not_mem_surviving_of_assigned {α : Type} (assign : α → Option Bool)
    {T T' : Formula α} (hres : T.restrict assign = .inr T')
    {p : Pos} {v : α} {pol b : Bool}
    (hsub : T.subAt p = some (.lit v pol)) (hb : assign v = some b) :
    p ∉ survivingLeaves assign T T' :=
  not_mem_surviving_of_const_ancestor assign hres hsub (b := evalLit pol b)
    (by simp [restrict, hb]) (List.prefix_refl p)

theorem size_add_deleted_le {α : Type} (assign : α → Option Bool) {T T' : Formula α}
    (hres : T.restrict assign = .inr T') {D : List Pos}
    (hD_nodup : D.Nodup)
    (hD_sub : ∀ p ∈ D, p ∈ T.leafPos)
    (hD_del : ∀ p ∈ D, p ∉ survivingLeaves assign T T') :
    T'.size + D.length ≤ T.size := by
  have hnd : (survivingLeaves assign T T' ++ D).Nodup :=
    list_nodup_append (survivingLeaves_nodup assign hres) hD_nodup
      (fun p hp hpd => hD_del p hpd hp)
  have hsub : ∀ p, p ∈ survivingLeaves assign T T' ++ D → p ∈ T.leafPos := by
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact survivingLeaves_subset assign hres p h
    · exact hD_sub p h
  have hle := list_length_le_of_subset_nodup hnd hsub
  rw [List.length_append, survivingLeaves_length assign hres, leafPos_length] at hle
  exact hle

theorem mem_surviving_of_tight_deleted {α : Type} (assign : α → Option Bool) {T T' : Formula α}
    (hres : T.restrict assign = .inr T') {D : List Pos}
    (hD_nodup : D.Nodup)
    (hD_sub : ∀ p ∈ D, p ∈ T.leafPos)
    (hD_del : ∀ p ∈ D, p ∉ survivingLeaves assign T T')
    (htight : T'.size + D.length = T.size) :
    ∀ p ∈ T.leafPos, p ∉ D → p ∈ survivingLeaves assign T T' := by
  have hnd : (survivingLeaves assign T T' ++ D).Nodup :=
    list_nodup_append (survivingLeaves_nodup assign hres) hD_nodup
      (fun p hp hpd => hD_del p hpd hp)
  have hsub : ∀ p, p ∈ survivingLeaves assign T T' ++ D → p ∈ T.leafPos := by
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact survivingLeaves_subset assign hres p h
    · exact hD_sub p h
  have hlen : (survivingLeaves assign T T' ++ D).length = T.leafPos.length := by
    rw [List.length_append, survivingLeaves_length assign hres, leafPos_length, htight]
  intro p hp hpD
  have hall := list_eq_of_subset_nodup_length hnd T.leafPos_nodup hsub hlen p hp
  rcases List.mem_append.mp hall with h | h
  · exact h
  · exact absurd h hpD








theorem unexposed_leaf_spec {α : Type} (assign : α → Option Bool) {T T' : Formula α}
    (hres : T.restrict assign = .inr T') {q p pa : Pos} {d : Bool}
    (hq : q ∈ T'.leafPos) (horig : origPos assign T q = some p) (hpd : p = pa ++ [d])
    {S S' : Formula α}
    (hsib : T.subAt (pa ++ [!d]) = some S) (hSres : S.restrict assign = .inr S') :
    ∃ qa, q = qa ++ [d] ∧ origPos assign T qa = some pa ∧
      T'.subAt (qa ++ [!d]) = some S' ∧
      (∀ q' ∈ T'.subtreeLeaves (qa ++ [!d]), ∃ p', origPos assign T q' = some p' ∧
        p' ∈ T.subtreeLeaves (pa ++ [!d])) ∧
      T'.parentOp q = T.parentOp p ∧ T'.absorbVal q = T.absorbVal p := by
  rcases origPos_leaf assign hres hq with ⟨p', v, pol, horig', hp', hsubq, hsubp, hav⟩
  rw [horig] at horig'; cases horig'
  obtain ⟨op, l, r, hpa, hchild, hsib'⟩ := subAt_parent_of_leaf hp' hpd
  rw [hpd] at hsubp
  have hlres : (Formula.lit v pol).restrict assign = .inr (.lit v pol) := by simp [restrict, hav]

  have hqa_exists : ∃ qa, qa <+: q ∧ origPos assign T qa = some pa ∧
      T'.subAt qa = some (if d then .node op S' (.lit v pol) else .node op (.lit v pol) S') := by
    cases d
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hchild hsib' hsib ⊢
      rw [hchild] at hsubp; cases hsubp; rw [hsib] at hsib'; cases hsib'
      exact origPos_surj_of_node assign hres horig ⟨[false], hpd.symm⟩ hpa hlres hSres
    · simp only [↓reduceIte, Bool.not_true] at hchild hsib' hsib ⊢
      rw [hchild] at hsubp; cases hsubp; rw [hsib] at hsib'; cases hsib'
      exact origPos_surj_of_node assign hres horig ⟨[true], hpd.symm⟩ hpa hSres hlres
  obtain ⟨qa, _, horqa, hsubqa⟩ := hqa_exists

  have hq_d : origPos assign T (qa ++ [d]) = some (pa ++ [d]) := by
    rw [origPos_append assign hres horqa hpa [d]]
    cases d
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hchild hsib' hsib
      rw [hchild] at hsubp; cases hsubp; rw [hsib] at hsib'; cases hsib'
      simp [origPos, hlres, hSres, hav]
    · simp only [↓reduceIte, Bool.not_true] at hchild hsib' hsib
      rw [hchild] at hsubp; cases hsubp; rw [hsib] at hsib'; cases hsib'
      simp [origPos, hlres, hSres, hav]
  have hqeq : q = qa ++ [d] := origPos_inj assign T (horig.trans (congrArg some hpd)) hq_d
  refine ⟨qa, hqeq, horqa, ?_, ?_, ?_, ?_⟩
  · cases d <;> simp [subAt_append, hsubqa, subAt]
  · intro q' hq'
    rw [mem_subtreeLeaves_iff] at hq'
    rcases hq' with ⟨hq'leaf, ⟨t, rfl⟩⟩
    obtain ⟨p₂, _, _, hor₂, hp₂leaf, _, _, _⟩ := origPos_leaf assign hres hq'leaf
    refine ⟨p₂, hor₂, (mem_subtreeLeaves_iff T (pa ++ [!d]) p₂).mpr ⟨hp₂leaf, ?_⟩⟩
    rw [List.append_assoc, List.singleton_append, origPos_append assign hres horqa hpa ((!d) :: t)] at hor₂
    rcases Option.map_eq_some_iff.mp hor₂ with ⟨u, hu, hpu⟩
    have hpref : [!d] <+: u := by
      cases d
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hchild hsib' hsib hu ⊢
        rw [hchild] at hsubp; cases hsubp; rw [hsib] at hsib'; cases hsib'
        simp [origPos, hlres, hSres] at hu
        rcases hu with ⟨w, _, rfl⟩
        exact ⟨w, rfl⟩
      · simp only [↓reduceIte, Bool.not_true] at hchild hsib' hsib hu ⊢
        rw [hchild] at hsubp; cases hsubp; rw [hsib] at hsib'; cases hsib'
        simp [origPos, hlres, hSres] at hu
        rcases hu with ⟨w, _, rfl⟩
        exact ⟨w, rfl⟩
    rw [← hpu]
    exact (prefix_append_left_iff pa [!d] u).mpr hpref
  · cases d <;> simp [parentOp, hqeq, hpd, splitLast_append, hsubqa, hpa]
  · simp only [absorbVal, polAt, hsubq, hpd, hsubp]
    cases d <;> simp [parentOp, hqeq, splitLast_append, hsubqa, hpa]


def IsExposed {α : Type} (assign : α → Option Bool) (T : Formula α) (p : Pos) : Prop :=
  ∃ pa d S b, p = pa ++ [d] ∧ T.subAt (pa ++ [!d]) = some S ∧ S.restrict assign = .inl b


theorem exposed_or_unexposed {α : Type} (assign : α → Option Bool) {T T' : Formula α}
    (hres : T.restrict assign = .inr T') (hsz : 2 ≤ T.size) {q p : Pos}
    (hq : q ∈ T'.leafPos) (horig : origPos assign T q = some p) :
    IsExposed assign T p ∨
    (∃ pa d S S', p = pa ++ [d] ∧ T.subAt (pa ++ [!d]) = some S ∧ S.restrict assign = .inr S') := by
  have hp : p ∈ T.leafPos := survivingLeaves_subset assign hres p ((survivingLeaves_mem_iff assign hres p).mpr ⟨q, hq, horig⟩)
  obtain ⟨pa, d, _, S, _, hpd, _, hsib, _⟩ := absorbVal_isSome_of_size_ge_two hsz hp
  cases hSr : S.restrict assign with
  | inl b => exact Or.inl ⟨pa, d, S, b, hpd, hsib, hSr⟩
  | inr S' => exact Or.inr ⟨pa, d, S, S', hpd, hsib, hSr⟩



theorem cherry_preserved_of_both_survive {α : Type} (assign : α → Option Bool)
    {T T' : Formula α} (hres : T.restrict assign = .inr T')
    {pa q₁ q₂ : Pos} {d : Bool}
    (hq₁ : q₁ ∈ T'.leafPos) (hq₂ : q₂ ∈ T'.leafPos)
    (hor₁ : origPos assign T q₁ = some (pa ++ [d]))
    (hor₂ : origPos assign T q₂ = some (pa ++ [!d])) :
    ∃ qa, q₁ = qa ++ [d] ∧ q₂ = qa ++ [!d] ∧ origPos assign T qa = some pa ∧
      T'.parentOp q₁ = T.parentOp (pa ++ [d]) ∧
      T'.absorbVal q₁ = T.absorbVal (pa ++ [d]) ∧
      T'.absorbVal q₂ = T.absorbVal (pa ++ [!d]) := by
  rcases origPos_leaf assign hres hq₂ with ⟨p₂, v₂, pol₂, hor₂', _, _, hsub₂, hav₂⟩
  rw [hor₂] at hor₂'; cases hor₂'
  have hSres₂ : (Formula.lit v₂ pol₂).restrict assign = .inr (.lit v₂ pol₂) := by simp [restrict, hav₂]
  obtain ⟨qa, hq₁eq, horqa, _, _, hop₁, habs₁⟩ :=
    unexposed_leaf_spec assign hres hq₁ hor₁ rfl hsub₂ hSres₂
  rcases origPos_leaf assign hres hq₁ with ⟨p₁, v₁, pol₁, hor₁', _, _, hsub₁, hav₁⟩
  rw [hor₁] at hor₁'; cases hor₁'
  have hSres₁ : (Formula.lit v₁ pol₁).restrict assign = .inr (.lit v₁ pol₁) := by simp [restrict, hav₁]
  have hnotd : pa ++ [!!d] = pa ++ [d] := by simp
  obtain ⟨qa₂, hq₂eq, horqa₂, _, _, _, habs₂⟩ :=
    unexposed_leaf_spec assign hres hq₂ hor₂ rfl (by simpa using hsub₁) hSres₁
  have hqa_eq : qa = qa₂ := origPos_inj assign T horqa horqa₂
  subst hqa_eq
  exact ⟨qa, hq₁eq, hq₂eq, horqa, hop₁, habs₁, habs₂⟩




theorem new_cherry_has_exposed {α : Type} (assign : α → Option Bool)
    {T T' : Formula α} (hres : T.restrict assign = .inr T') (hsz : 2 ≤ T.size)
    {qa p₁ p₂ : Pos} {d : Bool}
    (hq₁ : qa ++ [d] ∈ T'.leafPos) (hq₂ : qa ++ [!d] ∈ T'.leafPos)
    (hor₁ : origPos assign T (qa ++ [d]) = some p₁)
    (hor₂ : origPos assign T (qa ++ [!d]) = some p₂)
    (hnot_sib : sibPos p₁ ≠ some p₂) :
    IsExposed assign T p₁ ∨ IsExposed assign T p₂ := by
  rcases exposed_or_unexposed assign hres hsz hq₁ hor₁ with hexp₁ | ⟨pa₁, d₁, S₁, S₁', hp₁, hsib₁, hSr₁⟩
  · exact Or.inl hexp₁
  · rcases exposed_or_unexposed assign hres hsz hq₂ hor₂ with hexp₂ | ⟨pa₂, d₂, S₂, S₂', hp₂, hsib₂, hSr₂⟩
    · exact Or.inr hexp₂
    · exfalso
      obtain ⟨qa₁, hq₁eq, horqa₁, _, _, _, _⟩ := unexposed_leaf_spec assign hres hq₁ hor₁ hp₁ hsib₁ hSr₁
      obtain ⟨qa₂, hq₂eq, horqa₂, _, _, _, _⟩ := unexposed_leaf_spec assign hres hq₂ hor₂ hp₂ hsib₂ hSr₂
      have hsp₁ := splitLast_append qa d
      rw [hq₁eq, splitLast_append] at hsp₁; cases hsp₁
      have hsp₂ := splitLast_append qa (!d)
      rw [hq₂eq, splitLast_append] at hsp₂; cases hsp₂
      rw [horqa₁] at horqa₂; cases horqa₂

      apply hnot_sib
      rw [hp₁, hp₂, sibPos_append]




theorem restrict_singleAssign_not_inl_of_varCount_zero {α : Type} [DecidableEq α]
    (v : α) (ε : Bool) (S : Formula α) (hzero : S.varCount v = 0) :
    ∀ b, S.restrict (singleAssign v ε) ≠ .inl b := by
  induction S with
  | lit x pol =>
    simp only [varCount] at hzero
    have hne : x ≠ v := by intro h; simp [h] at hzero
    intro b; simp [restrict, singleAssign, hne]
  | node op l r ihl ihr =>
    simp only [varCount] at hzero
    have hl0 : l.varCount v = 0 := by omega
    have hr0 : r.varCount v = 0 := by omega
    intro b
    simp only [restrict]
    cases hl : l.restrict (singleAssign v ε) with
    | inl c => exact absurd hl (ihl hl0 c)
    | inr l' =>
      cases hr : r.restrict (singleAssign v ε) with
      | inl c => exact absurd hr (ihr hr0 c)
      | inr r' => simp


theorem exists_var_leaf_of_restrict_inl {α : Type} [DecidableEq α]
    {v : α} {ε b : Bool} {S : Formula α} (h : S.restrict (singleAssign v ε) = .inl b) :
    ∃ r, r ∈ S.leavesOf v := by
  have hpos : 1 ≤ S.varCount v := by
    cases Nat.eq_zero_or_pos (S.varCount v) with
    | inr hp => exact hp
    | inl hz => exact absurd h (restrict_singleAssign_not_inl_of_varCount_zero v ε S hz b)
  rw [← leavesOf_length] at hpos
  cases hl : S.leavesOf v with
  | nil => simp [hl] at hpos
  | cons r _ => exact ⟨r, by simp⟩


theorem exposed_sibs_incomp {α : Type} (assign : α → Option Bool) {T T' : Formula α}
    (hres : T.restrict assign = .inr T')
    {p₁ p₂ pa₁ pa₂ : Pos} {d₁ d₂ : Bool} {S₁ S₂ : Formula α} {b₁ b₂ : Bool}
    (hsurv₁ : p₁ ∈ survivingLeaves assign T T') (hsurv₂ : p₂ ∈ survivingLeaves assign T T')
    (hne : p₁ ≠ p₂)
    (hp₁ : p₁ = pa₁ ++ [d₁]) (hsib₁ : T.subAt (pa₁ ++ [!d₁]) = some S₁) (hc₁ : S₁.restrict assign = .inl b₁)
    (hp₂ : p₂ = pa₂ ++ [d₂]) (hsib₂ : T.subAt (pa₂ ++ [!d₂]) = some S₂) (hc₂ : S₂.restrict assign = .inl b₂) :
    Incomp (pa₁ ++ [!d₁]) (pa₂ ++ [!d₂]) := by
  have hne_sib : pa₁ ++ [!d₁] ≠ pa₂ ++ [!d₂] := by
    intro heq
    have h1 : sibPos p₁ = some (pa₁ ++ [!d₁]) := by rw [hp₁, sibPos_append]
    have h2 : sibPos p₂ = some (pa₁ ++ [!d₁]) := by rw [hp₂, sibPos_append, heq]
    exact hne (sibPos_inj h1 h2)
  constructor
  · intro hpref
    have hpar : pa₁ ++ [!d₁] <+: pa₂ := prefix_parent_of_strict_prefix hpref hne_sib
    have hdesc : pa₁ ++ [!d₁] <+: p₂ := prefix_trans hpar ⟨[d₂], hp₂.symm⟩
    exact not_mem_surviving_of_const_ancestor assign hres hsib₁ hc₁ hdesc hsurv₂
  · intro hpref
    have hpar : pa₂ ++ [!d₂] <+: pa₁ := prefix_parent_of_strict_prefix hpref hne_sib.symm
    have hdesc : pa₂ ++ [!d₂] <+: p₁ := prefix_trans hpar ⟨[d₁], hp₁.symm⟩
    exact not_mem_surviving_of_const_ancestor assign hres hsib₂ hc₂ hdesc hsurv₁





theorem lemma7_exposed_le_filtered {α : Type} [DecidableEq α]
    {v : α} {ε : Bool} {T T' : Formula α}
    (hres : T.restrict (singleAssign v ε) = .inr T')
    (E : List Pos) (hE_nodup : E.Nodup)
    (hE_surv : ∀ p ∈ E, p ∈ survivingLeaves (singleAssign v ε) T T')
    (hE_exp : ∀ p ∈ E, IsExposed (singleAssign v ε) T p)
    (allowed : List Pos)
    (hallow : ∀ p ∈ E, ∀ pa d S b, p = pa ++ [d] → T.subAt (pa ++ [!d]) = some S →
      S.restrict (singleAssign v ε) = .inl b →
      ∃ r, r ∈ T.subtreeLeaves (pa ++ [!d]) ∧ r ∈ allowed) :
    E.length ≤ allowed.length := by

  have hchoice : ∀ p, ∃ r : Pos, p ∈ E → ∃ pa d S b, p = pa ++ [d] ∧
      T.subAt (pa ++ [!d]) = some S ∧ S.restrict (singleAssign v ε) = .inl b ∧
      r ∈ T.subtreeLeaves (pa ++ [!d]) ∧ r ∈ allowed := by
    intro p
    by_cases hp : p ∈ E
    · rcases hE_exp p hp with ⟨pa, d, S, b, hpd, hsib, hconst⟩
      rcases hallow p hp pa d S b hpd hsib hconst with ⟨r, hrsub, hrall⟩
      exact ⟨r, fun _ => ⟨pa, d, S, b, hpd, hsib, hconst, hrsub, hrall⟩⟩
    · exact ⟨[], fun h => absurd h hp⟩
  let f : Pos → Pos := fun p => Classical.choose (hchoice p)
  have hf : ∀ p ∈ E, ∃ pa d S b, p = pa ++ [d] ∧
      T.subAt (pa ++ [!d]) = some S ∧ S.restrict (singleAssign v ε) = .inl b ∧
      f p ∈ T.subtreeLeaves (pa ++ [!d]) ∧ f p ∈ allowed :=
    fun p hp => Classical.choose_spec (hchoice p) hp
  refine list_length_le_of_inj hE_nodup f ?_ (fun p hp => (hf p hp).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2)
  intro p₁ p₂ hp₁ hp₂ hfeq
  exact Classical.byContradiction fun hne => by
    rcases hf p₁ hp₁ with ⟨pa₁, d₁, S₁, b₁, hpd₁, hsib₁, hc₁, hsub₁, _⟩
    rcases hf p₂ hp₂ with ⟨pa₂, d₂, S₂, b₂, hpd₂, hsib₂, hc₂, hsub₂, _⟩
    have hin := exposed_sibs_incomp (singleAssign v ε) hres (hE_surv p₁ hp₁) (hE_surv p₂ hp₂) hne
      hpd₁ hsib₁ hc₁ hpd₂ hsib₂ hc₂
    rw [hfeq] at hsub₁
    exact subtreeLeaves_disjoint_of_incomp T hin (f p₂) hsub₁ hsub₂


theorem lemma7_exposed_le_varCount {α : Type} [DecidableEq α]
    {v : α} {ε : Bool} {T T' : Formula α}
    (hres : T.restrict (singleAssign v ε) = .inr T')
    (E : List Pos) (hE_nodup : E.Nodup)
    (hE_surv : ∀ p ∈ E, p ∈ survivingLeaves (singleAssign v ε) T T')
    (hE_exp : ∀ p ∈ E, IsExposed (singleAssign v ε) T p) :
    E.length ≤ T.varCount v := by
  rw [← leavesOf_length v T]
  refine lemma7_exposed_le_filtered hres E hE_nodup hE_surv hE_exp (T.leavesOf v) ?_
  intro p _ pa d S b _ hsib hconst
  obtain ⟨r₀, hr₀⟩ := exists_var_leaf_of_restrict_inl hconst
  rcases (mem_leavesOf_iff v S r₀).mp hr₀ with ⟨pol, hSr₀⟩
  refine ⟨(pa ++ [!d]) ++ r₀, ?_, ?_⟩
  · rw [mem_subtreeLeaves_iff]
    refine ⟨(mem_leafPos_iff T _).mpr ⟨v, pol, ?_⟩, ⟨r₀, rfl⟩⟩
    rw [subAt_append, hsib]; exact hSr₀
  · rw [mem_leavesOf_iff]
    exact ⟨pol, by rw [subAt_append, hsib]; exact hSr₀⟩






theorem lemma5_block_parents_incomp {α : Type} {T : Formula α} (inBlock : α → Bool)
    (hno : ∀ p pa d S, p ∈ T.leafPos → p = pa ++ [d] →
      (∃ v, T.varAt p = some v ∧ inBlock v = true) →
      T.subAt (pa ++ [!d]) = some S →
      ∀ r ∈ T.subtreeLeaves (pa ++ [!d]), ∀ w, T.varAt r = some w → inBlock w = false)
    {p₁ p₂ pa₁ pa₂ : Pos} {d₁ d₂ : Bool}
    (hp₁ : p₁ ∈ T.leafPos) (hp₂ : p₂ ∈ T.leafPos) (hne : p₁ ≠ p₂)
    (hpd₁ : p₁ = pa₁ ++ [d₁]) (hpd₂ : p₂ = pa₂ ++ [d₂])
    (hb₁ : ∃ v₁, T.varAt p₁ = some v₁ ∧ inBlock v₁ = true)
    (hb₂ : ∃ v₂, T.varAt p₂ = some v₂ ∧ inBlock v₂ = true) :
    Incomp pa₁ pa₂ ∧ Incomp (pa₁ ++ [!d₁]) (pa₂ ++ [!d₂]) := by
  have hpar : Incomp pa₁ pa₂ := by
    have helper : ∀ {p q pa qa : Pos} {dp dq : Bool},
        p ∈ T.leafPos → q ∈ T.leafPos → p ≠ q →
        p = pa ++ [dp] → q = qa ++ [dq] →
        (∃ v, T.varAt p = some v ∧ inBlock v = true) →
        (∃ w, T.varAt q = some w ∧ inBlock w = true) →
        ¬ (pa <+: qa) := by
      intro p q pa qa dp dq hp hq hpq hpp hqq hbp hbq hpref

      have hpaq : pa <+: q := prefix_trans hpref ⟨[dq], hqq.symm⟩
      rcases hpaq with ⟨t, ht⟩
      cases t with
      | nil =>
        simp at ht; subst ht
        have := leafPos_incomp hq hp hpq.symm
        exact this.1 ⟨[dp], hpp.symm⟩
      | cons dt ts =>
        by_cases hdt : dt = dp
        · subst hdt

          have hle : p <+: q := by rw [hpp, ← ht]; exact ⟨ts, by simp⟩
          exact (leafPos_incomp hp hq hpq).1 hle
        · have hdt' : dt = !dp := by cases dt <;> cases dp <;> simp_all
          subst hdt'
          obtain ⟨op, l, r, _, _, hsib⟩ := subAt_parent_of_leaf hp hpp
          have hqsub : q ∈ T.subtreeLeaves (pa ++ [!dp]) := by
            rw [mem_subtreeLeaves_iff]
            exact ⟨hq, ⟨ts, by simp [ht]⟩⟩
          rcases hbq with ⟨w, hvw, hbw⟩
          have hfalse := hno p pa dp _ hp hpp hbp hsib q hqsub w hvw
          rw [hbw] at hfalse; cases hfalse
    exact ⟨helper hp₁ hp₂ hne hpd₁ hpd₂ hb₁ hb₂, helper hp₂ hp₁ hne.symm hpd₂ hpd₁ hb₂ hb₁⟩
  exact ⟨hpar, incomp_of_prefix_incomp hpar ⟨[!d₁], rfl⟩ ⟨[!d₂], rfl⟩⟩





def replaceAtSum {α : Type} : Formula α → Pos → Sum Bool (Formula α) → Sum Bool (Formula α)
  | _, [], rep => rep
  | .lit v pol, _ :: _, _ => .inr (.lit v pol)
  | .node op l r, false :: u', rep =>
    match replaceAtSum l u' rep with
    | .inl b => if b = op.absorb then .inl op.absorb else .inr r
    | .inr l' => .inr (.node op l' r)
  | .node op l r, true :: u', rep =>
    match replaceAtSum r u' rep with
    | .inl c => if c = op.absorb then .inl op.absorb else .inr l
    | .inr r' => .inr (.node op l r')

theorem size_replaceAtSum_lt {α : Type} {T S : Formula α} {u : Pos} {rep : Sum Bool (Formula α)}
    (hsub : T.subAt u = some S)
    (hlt : ∀ S', rep = .inr S' → S'.size < S.size) :
    ∀ T', replaceAtSum T u rep = .inr T' → T'.size < T.size := by
  induction T generalizing u with
  | lit v pol =>
    cases u with
    | nil =>
      simp [subAt] at hsub; subst hsub
      intro T' h; simp [replaceAtSum] at h; exact hlt T' h
    | cons _ _ => simp [subAt] at hsub
  | node op l r ihl ihr =>
    cases u with
    | nil =>
      simp [subAt] at hsub; subst hsub
      intro T' h; simp [replaceAtSum] at h; exact hlt T' h
    | cons d u' =>
      cases d
      · simp only [subAt] at hsub
        intro T' h
        simp only [replaceAtSum] at h
        cases hrp : replaceAtSum l u' rep with
        | inl b =>
          simp [hrp] at h
          split at h
          · cases h
          · cases h; have := l.size_pos; simp [size]; omega
        | inr l' =>
          simp [hrp] at h; cases h
          have := ihl hsub l' hrp
          simp [size]; omega
      · simp only [subAt] at hsub
        intro T' h
        simp only [replaceAtSum] at h
        cases hrp : replaceAtSum r u' rep with
        | inl c =>
          simp [hrp] at h
          split at h
          · cases h
          · cases h; have := r.size_pos; simp [size]; omega
        | inr r' =>
          simp [hrp] at h; cases h
          have := ihr hsub r' hrp
          simp [size]; omega

theorem eval_replaceAtSum_of_eq {α : Type} {T S : Formula α} {u : Pos}
    {rep : Sum Bool (Formula α)} (env : α → Bool)
    (hsub : T.subAt u = some S)
    (heq : (match rep with | .inl b => b | .inr S' => S'.eval env) = S.eval env) :
    (match replaceAtSum T u rep with | .inl b => b | .inr T' => T'.eval env) = T.eval env := by
  induction T generalizing u with
  | lit v pol =>
    cases u with
    | nil => simp [subAt] at hsub; subst hsub; exact heq
    | cons _ _ => simp [subAt] at hsub
  | node op l r ihl ihr =>
    cases u with
    | nil => simp [subAt] at hsub; subst hsub; exact heq
    | cons d u' =>
      cases d
      · simp only [subAt] at hsub
        have ih := ihl hsub
        simp only [replaceAtSum, eval]
        cases hrp : replaceAtSum l u' rep with
        | inl b =>
          rw [hrp] at ih
          by_cases hba : b = op.absorb
          · subst hba; simp [← ih]
          · have hb : b = op.neutral := by cases op <;> cases b <;> simp_all [GateOp.absorb, GateOp.neutral]
            subst hb; simp [hba, ← ih]
        | inr l' =>
          rw [hrp] at ih; simp [eval, ih]
      · simp only [subAt] at hsub
        have ih := ihr hsub
        simp only [replaceAtSum, eval]
        cases hrp : replaceAtSum r u' rep with
        | inl c =>
          rw [hrp] at ih
          by_cases hca : c = op.absorb
          · subst hca; simp [← ih]
          · have hc : c = op.neutral := by cases op <;> cases c <;> simp_all [GateOp.absorb, GateOp.neutral]
            subst hc; simp [hca, ← ih]
        | inr r' =>
          rw [hrp] at ih; simp [eval, ih]



theorem eval_replaceAtSum_sib_of_absorb {α : Type} {T : Formula α} {pa : Pos} {d : Bool}
    {v : α} {pol : Bool} {op : GateOp} {S : Formula α} {rep : Sum Bool (Formula α)}
    (env : α → Bool)
    (hpa : T.subAt pa = some (if d then .node op S (.lit v pol) else .node op (.lit v pol) S))
    (habs : evalLit pol (env v) = op.absorb) :
    (match replaceAtSum T (pa ++ [!d]) rep with | .inl b => b | .inr T' => T'.eval env) = T.eval env := by
  induction T generalizing pa with
  | lit _ _ => cases pa <;> simp [subAt] at hpa; cases d <;> simp at hpa
  | node op₀ l₀ r₀ ihl ihr =>
    cases pa with
    | nil =>
      simp [subAt] at hpa
      cases d
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.nil_append] at hpa ⊢
        rcases hpa with ⟨rfl, rfl, rfl⟩
        simp only [replaceAtSum, eval]
        cases rep with
        | inl c =>
          by_cases hca : c = op.absorb
          · subst hca; simp [habs]
          · simp [hca, eval, habs]
        | inr S' => simp [eval, habs]
      · simp only [↓reduceIte, Bool.not_true, List.nil_append] at hpa ⊢
        rcases hpa with ⟨rfl, rfl, rfl⟩
        simp only [replaceAtSum, eval]
        cases rep with
        | inl b =>
          by_cases hba : b = op.absorb
          · subst hba; simp [habs]
          · simp [hba, eval, habs]
        | inr S' => simp [eval, habs]
    | cons d₀ pa' =>
      cases d₀
      · simp only [subAt] at hpa
        have ih := ihl hpa
        simp only [List.cons_append, replaceAtSum, eval]
        cases hrp : replaceAtSum l₀ (pa' ++ [!d]) rep with
        | inl b =>
          rw [hrp] at ih
          by_cases hba : b = op₀.absorb
          · subst hba; simp [← ih]
          · have hb : b = op₀.neutral := by cases op₀ <;> cases b <;> simp_all [GateOp.absorb, GateOp.neutral]
            subst hb; simp [hba, ← ih]
        | inr l' =>
          rw [hrp] at ih; simp [eval, ih]
      · simp only [subAt] at hpa
        have ih := ihr hpa
        simp only [List.cons_append, replaceAtSum, eval]
        cases hrp : replaceAtSum r₀ (pa' ++ [!d]) rep with
        | inl c =>
          rw [hrp] at ih
          by_cases hca : c = op₀.absorb
          · subst hca; simp [← ih]
          · have hc : c = op₀.neutral := by cases op₀ <;> cases c <;> simp_all [GateOp.absorb, GateOp.neutral]
            subst hc; simp [hca, ← ih]
        | inr r' =>
          rw [hrp] at ih; simp [eval, ih]


theorem size_restrict_lt_of_varCount_pos {α : Type} [DecidableEq α]
    {x : α} {b : Bool} {S S' : Formula α}
    (hpos : 1 ≤ S.varCount x) (hres : S.restrict (singleAssign x b) = .inr S') :
    S'.size < S.size := by
  have hle := size_add_deleted_le (singleAssign x b) hres (S.leavesOf_nodup x)
    (fun p hp => by rcases (mem_leavesOf_iff x S p).mp hp with ⟨pol, hs⟩; exact (mem_leafPos_iff S p).mpr ⟨x, pol, hs⟩)
    (fun p hp => by
      rcases (mem_leavesOf_iff x S p).mp hp with ⟨pol, hs⟩
      exact not_mem_surviving_of_assigned (singleAssign x b) hres hs (b := b) (by simp [singleAssign]))
  rw [leavesOf_length] at hle
  omega




theorem lemma1_sib_varCount_zero {α : Type} [DecidableEq α]
    {f : (α → Bool) → Bool} (hnc : ¬ IsConstant f)
    {T : Formula α} (hT : T.eval = f) (hmin : T.size = formulaSize f)
    {x : α} {p pa : Pos} {d : Bool} {S : Formula α}
    (hp : p ∈ T.leavesOf x) (hpd : p = pa ++ [d]) (hsib : T.subAt (pa ++ [!d]) = some S) :
    S.varCount x = 0 := by
  cases Nat.eq_zero_or_pos (S.varCount x) with
  | inl hz => exact hz
  | inr hpos =>
    exfalso
    rcases (mem_leavesOf_iff x T p).mp hp with ⟨pol, hsubp⟩
    have hpleaf : p ∈ T.leafPos := (mem_leafPos_iff T p).mpr ⟨x, pol, hsubp⟩
    obtain ⟨op, l, r, hpa, hchild, hsib'⟩ := subAt_parent_of_leaf hpleaf hpd
    rw [hpd] at hsubp
    have hpa' : T.subAt pa = some (if d then .node op S (.lit x pol) else .node op (.lit x pol) S) := by
      cases d
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hchild hsib' hsib ⊢
        rw [hchild] at hsubp; cases hsubp; rw [hsib] at hsib'; cases hsib'; exact hpa
      · simp only [↓reduceIte, Bool.not_true] at hchild hsib' hsib ⊢
        rw [hchild] at hsubp; cases hsubp; rw [hsib] at hsib'; cases hsib'; exact hpa
    let ε : Bool := if pol then op.absorb else !op.absorb
    have habs : evalLit pol ε = op.absorb := by cases pol <;> simp [ε, evalLit]
    let rep := S.restrict (singleAssign x (!ε))
    let res := replaceAtSum T (pa ++ [!d]) rep
    have heval : ∀ env, (match res with | .inl b => b | .inr T' => T'.eval env) = f env := by
      intro env
      rw [← hT]
      by_cases hx : env x = ε
      · exact eval_replaceAtSum_sib_of_absorb env hpa' (by rw [hx]; exact habs)
      · have hx' : env x = !ε := by
          generalize hεe : ε = e at hx ⊢
          cases h1 : env x <;> cases e <;> simp_all
        refine eval_replaceAtSum_of_eq env hsib ?_
        have hr := S.eval_restrict (singleAssign x (!ε)) env
        have hupd : applyAssign (singleAssign x (!ε)) env = env := by
          funext y; simp only [applyAssign, singleAssign]
          by_cases hy : y = x
          · subst hy; simp [hx']
          · simp [hy]
        rw [hupd] at hr
        exact hr
    cases hres : res with
    | inl b =>
      apply hnc; refine ⟨b, fun env => ?_⟩
      have := heval env; rw [hres] at this; exact this.symm
    | inr T' =>
      have hT' : T'.eval = f := funext fun env => by have := heval env; rw [hres] at this; exact this
      have hlt : T'.size < T.size :=
        size_replaceAtSum_lt hsib (fun S' hS' => size_restrict_lt_of_varCount_pos hpos hS') T' hres
      have hle : formulaSize f ≤ T'.size := formulaSize_le T' hT'
      omega



theorem lemma1_sibs_incomp {α : Type} [DecidableEq α]
    {f : (α → Bool) → Bool} (hnc : ¬ IsConstant f)
    {T : Formula α} (hT : T.eval = f) (hmin : T.size = formulaSize f)
    {x : α} {p₁ p₂ pa₁ pa₂ : Pos} {d₁ d₂ : Bool}
    (hp₁ : p₁ ∈ T.leavesOf x) (hp₂ : p₂ ∈ T.leavesOf x) (hne : p₁ ≠ p₂)
    (hpd₁ : p₁ = pa₁ ++ [d₁]) (hpd₂ : p₂ = pa₂ ++ [d₂]) :
    Incomp pa₁ pa₂ ∧ Incomp (pa₁ ++ [!d₁]) (pa₂ ++ [!d₂]) := by
  refine @lemma5_block_parents_incomp α T (fun v => decide (v = x)) ?_ p₁ p₂ pa₁ pa₂ d₁ d₂ ?_ ?_ hne hpd₁ hpd₂ ?_ ?_
  · intro p pa d S _ hpd ⟨v, hv, hvx⟩ hsib r hr w hw
    have hvx' : v = x := of_decide_eq_true hvx
    subst hvx'
    have hpx : p ∈ T.leavesOf v := by
      simp only [varAt] at hv
      cases hsub : T.subAt p <;> simp [hsub] at hv
      rename_i S0; cases S0 <;> simp at hv
      subst hv; exact (mem_leavesOf_iff _ T p).mpr ⟨_, hsub⟩
    have hz := lemma1_sib_varCount_zero hnc hT hmin hpx hpd hsib
    simp only [decide_eq_false_iff_not]
    intro hwx; subst hwx
    rw [mem_subtreeLeaves_iff] at hr
    rcases hr with ⟨hrleaf, ⟨t, rfl⟩⟩
    simp only [varAt] at hw
    cases hsubr : T.subAt (pa ++ (!d) :: t) with
    | none => simp [hsubr] at hw
    | some S0 =>
      cases S0 with
      | node _ _ _ => simp [hsubr] at hw
      | lit v0 pol0 =>
        simp [hsubr] at hw
        subst hw
        rw [← List.singleton_append, ← List.append_assoc, subAt_append, hsib] at hsubr
        have hmem : t ∈ S.leavesOf v0 := (mem_leavesOf_iff v0 S t).mpr ⟨pol0, hsubr⟩
        have hpos : 1 ≤ (S.leavesOf v0).length := by
          have := List.length_pos_of_mem hmem
          omega
        rw [leavesOf_length] at hpos; omega
  · rcases (mem_leavesOf_iff x T p₁).mp hp₁ with ⟨pol, hs⟩; exact (mem_leafPos_iff T p₁).mpr ⟨x, pol, hs⟩
  · rcases (mem_leavesOf_iff x T p₂).mp hp₂ with ⟨pol, hs⟩; exact (mem_leafPos_iff T p₂).mpr ⟨x, pol, hs⟩
  · rcases (mem_leavesOf_iff x T p₁).mp hp₁ with ⟨pol, hs⟩; exact ⟨x, by simp [varAt, hs], by simp⟩
  · rcases (mem_leavesOf_iff x T p₂).mp hp₂ with ⟨pol, hs⟩; exact ⟨x, by simp [varAt, hs], by simp⟩




theorem lemma1_restrict_size_le_of_val {α : Type} [DecidableEq α]
    {f : (α → Bool) → Bool} (hnc : ¬ IsConstant f)
    {T : Formula α} (hT : T.eval = f) (hmin : T.size = formulaSize f) (hsz : 2 ≤ T.size)
    (x : α) (ε : Bool) {T' : Formula α} (hres : T.restrict (singleAssign x ε) = .inr T') :
    let absLeaves := (T.leavesOf x).filter (fun p => T.absorbVal p == some ε)
    T'.size + T.varCount x +
      (absLeaves.map (fun p => match sibPos p with | some s => (T.subtreeLeaves s).length | none => 0)).sum
      ≤ T.size := by
  intro absLeaves
  have hsub_sib : ∀ p ∈ absLeaves, ∃ pa d op S, p = pa ++ [d] ∧ T.parentOp p = some op ∧
      T.subAt (pa ++ [!d]) = some S ∧ T.absorbVal p = some ε ∧
      (∃ pol, T.subAt p = some (.lit x pol) ∧ evalLit pol ε = op.absorb) := by
    intro p hp
    simp only [absLeaves, List.mem_filter, beq_iff_eq] at hp
    rcases hp with ⟨hpx, habs⟩
    rcases (mem_leavesOf_iff x T p).mp hpx with ⟨pol, hsubp⟩
    have hpleaf : p ∈ T.leafPos := (mem_leafPos_iff T p).mpr ⟨x, pol, hsubp⟩
    obtain ⟨pa, d, op, S, ε', hpd, hop, hsib, habs'⟩ := absorbVal_isSome_of_size_ge_two hsz hpleaf
    rw [habs] at habs'; cases habs'
    exact ⟨pa, d, op, S, hpd, hop, hsib, habs, pol, hsubp, evalLit_absorbVal hsubp hop habs⟩
  let sibList : Pos → List Pos := fun p => match sibPos p with | some s => T.subtreeLeaves s | none => []
  let D : List Pos := T.leavesOf x ++ absLeaves.flatMap sibList
  have hD_nodup : D.Nodup := by
    refine list_nodup_append (T.leavesOf_nodup x) ?_ ?_
    · refine list_nodup_flatMap ((T.leavesOf_nodup x).filter _) ?_ ?_
      · intro p hp
        rcases hsub_sib p hp with ⟨pa, d, _, _, hpd, _, _, _, _⟩
        simp [sibList, hpd, sibPos_append, subtreeLeaves_nodup]
      · intro p₁ p₂ hp₁ hp₂ hne r hr₁ hr₂
        rcases hsub_sib p₁ hp₁ with ⟨pa₁, d₁, _, _, hpd₁, _, _, _, _⟩
        rcases hsub_sib p₂ hp₂ with ⟨pa₂, d₂, _, _, hpd₂, _, _, _, _⟩
        simp [sibList, hpd₁, sibPos_append] at hr₁
        simp [sibList, hpd₂, sibPos_append] at hr₂
        have hpx₁ : p₁ ∈ T.leavesOf x := (List.mem_filter.mp hp₁).1
        have hpx₂ : p₂ ∈ T.leavesOf x := (List.mem_filter.mp hp₂).1
        have hin := (lemma1_sibs_incomp hnc hT hmin hpx₁ hpx₂ hne hpd₁ hpd₂).2
        exact subtreeLeaves_disjoint_of_incomp T hin r hr₁ hr₂
    · intro r hrx hrfm
      rcases List.mem_flatMap.mp hrfm with ⟨p, hp, hrp⟩
      rcases hsub_sib p hp with ⟨pa, d, _, S, hpd, _, hsib, _, _⟩
      simp [sibList, hpd, sibPos_append, mem_subtreeLeaves_iff] at hrp
      rcases hrp with ⟨_, ⟨t, rfl⟩⟩
      rcases (mem_leavesOf_iff x T _).mp hrx with ⟨polr, hsubr⟩
      rw [subAt_append, hsib] at hsubr
      have hmem : t ∈ S.leavesOf x := (mem_leavesOf_iff x S t).mpr ⟨polr, hsubr⟩
      have hpos : 1 ≤ (S.leavesOf x).length := by
        cases hl : S.leavesOf x with
        | nil => simp [hl] at hmem
        | cons _ _ => simp
      rw [leavesOf_length] at hpos
      have hpx : p ∈ T.leavesOf x := (List.mem_filter.mp hp).1
      have hz := lemma1_sib_varCount_zero hnc hT hmin hpx hpd hsib
      omega
  have hD_sub : ∀ r ∈ D, r ∈ T.leafPos := by
    intro r hr
    rcases List.mem_append.mp hr with hrx | hrfm
    · rcases (mem_leavesOf_iff x T r).mp hrx with ⟨pol, hs⟩; exact (mem_leafPos_iff T r).mpr ⟨x, pol, hs⟩
    · rcases List.mem_flatMap.mp hrfm with ⟨p, hp, hrp⟩
      rcases hsub_sib p hp with ⟨pa, d, _, _, hpd, _, _, _, _⟩
      simp [sibList, hpd, sibPos_append, mem_subtreeLeaves_iff] at hrp
      exact hrp.1
  have hD_del : ∀ r ∈ D, r ∉ survivingLeaves (singleAssign x ε) T T' := by
    intro r hr
    rcases List.mem_append.mp hr with hrx | hrfm
    · rcases (mem_leavesOf_iff x T r).mp hrx with ⟨pol, hs⟩
      exact not_mem_surviving_of_assigned (singleAssign x ε) hres hs (b := ε) (by simp [singleAssign])
    · rcases List.mem_flatMap.mp hrfm with ⟨p, hp, hrp⟩
      rcases hsub_sib p hp with ⟨pa, d, op, S, hpd, hop, hsib, _, pol, hsubp, hev⟩
      simp [sibList, hpd, sibPos_append, mem_subtreeLeaves_iff] at hrp

      have hpleaf : p ∈ T.leafPos := (mem_leafPos_iff T p).mpr ⟨x, pol, hsubp⟩
      obtain ⟨op', l, r₀, hpa, hchild, hsib'⟩ := subAt_parent_of_leaf hpleaf hpd
      have hop_eq : op' = op := by simp [parentOp, hpd, splitLast_append, hpa] at hop; exact hop
      subst hop_eq
      rw [hpd] at hsubp
      have hpa_const : (Formula.node op' l r₀).restrict (singleAssign x ε) = .inl op'.absorb := by
        cases d
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hchild hsib'
          rw [hchild] at hsubp; cases hsubp
          simp only [restrict, singleAssign, ↓reduceIte, hev]
          cases r₀.restrict (singleAssign x ε) <;> simp
        · simp only [↓reduceIte, Bool.not_true] at hchild hsib'
          rw [hchild] at hsubp; cases hsubp
          simp only [restrict, singleAssign, ↓reduceIte, hev]
          cases l.restrict (singleAssign x ε) <;> simp
      have hdesc : pa <+: r := prefix_trans ⟨[!d], rfl⟩ hrp.2
      exact not_mem_surviving_of_const_ancestor (singleAssign x ε) hres hpa hpa_const hdesc
  have hle := size_add_deleted_le (singleAssign x ε) hres hD_nodup hD_sub hD_del
  have hDlen : D.length = T.varCount x +
      (absLeaves.map (fun p => match sibPos p with | some s => (T.subtreeLeaves s).length | none => 0)).sum := by
    simp only [D, List.length_append, leavesOf_length]
    congr 1
    induction absLeaves with
    | nil => rfl
    | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]
      congr 1
      simp only [sibList]
      cases sibPos a <;> rfl
  rw [hDlen] at hle
  omega




theorem lemma1_elim {α : Type} [DecidableEq α]
    {f : (α → Bool) → Bool} (hnc : ¬ IsConstant f)
    {T : Formula α} (hT : T.eval = f) (hmin : T.size = formulaSize f) (hsz : 2 ≤ T.size)
    (x : α) :
    ∃ ε : Bool, formulaSizeStar (fnRestrict (singleAssign x ε) f) ≤
      T.size - T.varCount x - (T.varCount x + 1) / 2 := by
  let c : Pos → Bool := fun p => (T.absorbVal p).getD false
  obtain ⟨ε, hε⟩ := bool_pigeonhole (T.leavesOf x) c
  rw [leavesOf_length] at hε
  refine ⟨ε, ?_⟩
  by_cases hres_const : IsConstant (fnRestrict (singleAssign x ε) f)
  · rw [formulaSizeStar_eq_zero_of_const hres_const]; exact Nat.zero_le _
  · rw [formulaSizeStar_eq_of_not_const hres_const]
    obtain ⟨T', hres, hT'⟩ := restrict_eq_inr_of_not_const (singleAssign x ε) T hT hres_const
    have hbound := lemma1_restrict_size_le_of_val hnc hT hmin hsz x ε hres

    let absLeaves := (T.leavesOf x).filter (fun p => T.absorbVal p == some ε)
    have hsum_ge : absLeaves.length ≤
        (absLeaves.map (fun p => match sibPos p with | some s => (T.subtreeLeaves s).length | none => 0)).sum := by
      have aux : ∀ (ls : List Pos), (∀ p ∈ ls, p ∈ T.leafPos) →
          ls.length ≤ (ls.map (fun p => match sibPos p with | some s => (T.subtreeLeaves s).length | none => 0)).sum := by
        intro ls hls
        induction ls with
        | nil => simp
        | cons a as ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          obtain ⟨pa, d, _, S, _, hpd, _, hsib, _⟩ := absorbVal_isSome_of_size_ge_two hsz (hls a (List.mem_cons_self ..))
          have h1 : 1 ≤ (match sibPos a with | some s => (T.subtreeLeaves s).length | none => 0) := by
            rw [hpd, sibPos_append]
            dsimp only
            rw [subtreeLeaves_length hsib]; exact S.size_pos
          have h2 := ih (fun q hq => hls q (List.mem_cons_of_mem a hq))
          omega
      refine aux absLeaves (fun p hp => ?_)
      have hpx := (List.mem_filter.mp hp).1
      rcases (mem_leavesOf_iff x T p).mp hpx with ⟨pol, hs⟩
      exact (mem_leafPos_iff T p).mpr ⟨x, pol, hs⟩
    have hfilt_eq : absLeaves = (T.leavesOf x).filter (fun p => c p == ε) := by
      apply List.filter_congr
      intro p hp
      rcases (mem_leavesOf_iff x T p).mp hp with ⟨pol, hs⟩
      obtain ⟨_, _, _, _, ε', _, _, _, habs⟩ := absorbVal_isSome_of_size_ge_two hsz ((mem_leafPos_iff T p).mpr ⟨x, pol, hs⟩)
      simp [c, habs]
    have hle : formulaSize (fnRestrict (singleAssign x ε) f) ≤ T'.size := formulaSize_le T' hT'
    change T'.size + T.varCount x +
      (absLeaves.map (fun p => match sibPos p with | some s => (T.subtreeLeaves s).length | none => 0)).sum ≤ T.size at hbound
    have hbound' : T'.size + T.varCount x + absLeaves.length ≤ T.size := by omega
    rw [hfilt_eq] at hbound'
    omega




def ancSides {α : Type} : Formula α → Pos → List (GateOp × Formula α)
  | .node op l r, false :: p => (op, r) :: ancSides l p
  | .node op l r, true  :: p => (op, l) :: ancSides r p
  | _, _ => []


def foldGate {α : Type} (op : GateOp) : List (Formula α) → Option (Formula α)
  | [] => none
  | [S] => some S
  | S :: rest => (foldGate op rest).map (Formula.node op S)

theorem foldGate_some_of_ne_nil {α : Type} (op : GateOp) {ls : List (Formula α)} (h : ls ≠ []) :
    ∃ F, foldGate op ls = some F ∧
      F.size = (ls.map Formula.size).sum ∧
      (∀ env, F.eval env = match op with
        | .and => ls.all (fun S => S.eval env)
        | .or  => ls.any (fun S => S.eval env)) := by
  induction ls with
  | nil => exact absurd rfl h
  | cons S rest ih =>
    cases rest with
    | nil =>
      refine ⟨S, rfl, by simp, fun env => ?_⟩
      cases op <;> simp
    | cons S₂ rest' =>
      obtain ⟨F', hF', hsz', hev'⟩ := ih (by simp)
      refine ⟨.node op S F', by simp [foldGate, hF'], ?_, fun env => ?_⟩
      · simp [size, hsz']
      · simp only [eval, hev']
        cases op <;> simp [GateOp.eval]

theorem foldGate_varCount {α : Type} [DecidableEq α] (op : GateOp) (y : α)
    {ls : List (Formula α)} {F : Formula α} (h : foldGate op ls = some F) :
    F.varCount y = (ls.map (fun S => S.varCount y)).sum := by
  induction ls generalizing F with
  | nil => simp [foldGate] at h
  | cons S rest ih =>
    cases rest with
    | nil => simp [foldGate] at h; subst h; simp
    | cons S₂ rest' =>
      simp only [foldGate, Option.map_eq_some_iff] at h
      rcases h with ⟨F', hF', rfl⟩
      simp [varCount, ih hF']

theorem ancSides_size_sum {α : Type} {T : Formula α} {p : Pos} {v : α} {pol : Bool}
    (hsub : T.subAt p = some (.lit v pol)) :
    1 + ((ancSides T p).map (fun x => x.2.size)).sum = T.size := by
  induction T generalizing p with
  | lit v₀ pol₀ =>
    cases p <;> simp [subAt] at hsub
    simp [ancSides, size]
  | node op l r ihl ihr =>
    cases p with
    | nil => simp [subAt] at hsub
    | cons d p' =>
      cases d
      · simp only [subAt] at hsub
        have ih := ihl hsub
        simp [ancSides, size]; omega
      · simp only [subAt] at hsub
        have ih := ihr hsub
        simp [ancSides, size]; omega

theorem ancSides_varCount_sum {α : Type} [DecidableEq α] {T : Formula α} {p : Pos}
    {v : α} {pol : Bool} (hsub : T.subAt p = some (.lit v pol)) (y : α) (hy : y ≠ v) :
    ((ancSides T p).map (fun x => x.2.varCount y)).sum = T.varCount y := by
  induction T generalizing p with
  | lit v₀ pol₀ =>
    cases p <;> simp [subAt] at hsub
    rcases hsub with ⟨rfl, rfl⟩
    simp [ancSides, varCount, Ne.symm hy]
  | node op l r ihl ihr =>
    cases p with
    | nil => simp [subAt] at hsub
    | cons d p' =>
      cases d
      · simp only [subAt] at hsub
        have ih := ihl hsub
        simp [ancSides, varCount]; omega
      · simp only [subAt] at hsub
        have ih := ihr hsub
        simp [ancSides, varCount]; omega


theorem eval_mono_of_unique_lit {α : Type} [DecidableEq α] (w : α) (T : Formula α)
    {p : Pos} {pol : Bool} (hcnt : T.varCount w = 1) (hsub : T.subAt p = some (.lit w pol))
    (env : α → Bool) :
    (pol = false → T.eval (updateEnv env w true) = true → T.eval (updateEnv env w false) = true) := by
  induction T generalizing p with
  | lit v pol₀ =>
    cases p <;> simp [subAt] at hsub
    rcases hsub with ⟨rfl, rfl⟩
    intro hpol ht; subst hpol; simp [eval, updateEnv] at ht
  | node op l r ihl ihr =>
    cases p with
    | nil => simp [subAt] at hsub
    | cons d p' =>
      simp only [varCount] at hcnt
      cases d
      · simp only [subAt] at hsub
        have hlpos : 1 ≤ l.varCount w := by
          have hm : p' ∈ l.leavesOf w := (mem_leavesOf_iff w l p').mpr ⟨pol, hsub⟩
          rw [← leavesOf_length]; cases hl' : l.leavesOf w with | nil => simp [hl'] at hm | cons _ _ => simp
        have hl1 : l.varCount w = 1 := by omega
        have hr0 : r.varCount w = 0 := by omega
        have hreq := eval_updateEnv_of_varCount_zero w r hr0 env
        intro hpol ht
        simp only [eval] at ht ⊢
        exact GateOp.eval_mono (ihl hl1 hsub hpol) (fun hr => by rwa [hreq]) ht
      · simp only [subAt] at hsub
        have hrpos : 1 ≤ r.varCount w := by
          have hm : p' ∈ r.leavesOf w := (mem_leavesOf_iff w r p').mpr ⟨pol, hsub⟩
          rw [← leavesOf_length]; cases hr' : r.leavesOf w with | nil => simp [hr'] at hm | cons _ _ => simp
        have hr1 : r.varCount w = 1 := by omega
        have hl0 : l.varCount w = 0 := by omega
        have hleq := eval_updateEnv_of_varCount_zero w l hl0 env
        intro hpol ht
        simp only [eval] at ht ⊢
        exact GateOp.eval_mono (fun hl => by rwa [hleq]) (ihr hr1 hsub hpol) ht

theorem eval_updateEnv_self_of_varCount_zero {α : Type} [DecidableEq α]
    (w : α) (S : Formula α) (h0 : S.varCount w = 0) (b : Bool) (env : α → Bool) :
    S.eval (updateEnv env w b) = S.eval env := by
  induction S with
  | lit v pol =>
    simp only [varCount] at h0
    have hne : v ≠ w := by intro h; simp [h] at h0
    simp [eval, updateEnv, hne]
  | node op l r ihl ihr =>
    simp only [varCount] at h0
    simp [eval, ihl (by omega), ihr (by omega)]









theorem lemma3_single_leaf_decomp {α : Type} [DecidableEq α]
    (w : α) (T : Formula α) (hcnt : T.varCount w = 1)
    (hinc : ∃ env0, T.eval (updateEnv env0 w false) = false ∧ T.eval (updateEnv env0 w true) = true) :
    ∃ (andLs orLs : List (Formula α)),
      (let αfn : (α → Bool) → Bool := fun env => andLs.all (fun S => S.eval env)
       let βfn : (α → Bool) → Bool := fun env => orLs.any (fun S => S.eval env)
       1 + (andLs.map Formula.size).sum + (orLs.map Formula.size).sum = T.size ∧
       (∀ y, y ≠ w → (andLs.map (fun S => S.varCount y)).sum +
         (orLs.map (fun S => S.varCount y)).sum = T.varCount y) ∧
       (∀ S ∈ andLs, S.varCount w = 0) ∧
       (∀ S ∈ orLs, S.varCount w = 0) ∧
       (∀ env, T.eval (updateEnv env w false) = false → T.eval (updateEnv env w true) = true →
         αfn env = true ∧ βfn env = false) ∧
       (∀ env, T.eval (updateEnv env w true) = false → αfn env = false) ∧
       (∀ env, T.eval (updateEnv env w false) = true → βfn env = true)) := by
  have hlen1 : (T.leavesOf w).length = 1 := by rw [leavesOf_length, hcnt]
  obtain ⟨p, hp⟩ : ∃ p, p ∈ T.leavesOf w := by
    cases hl : T.leavesOf w with | nil => simp [hl] at hlen1 | cons p _ => exact ⟨p, by simp⟩
  rcases (mem_leavesOf_iff w T p).mp hp with ⟨pol, hsub⟩

  have hpol : pol = true := by
    cases pol with
    | true => rfl
    | false =>
      rcases hinc with ⟨env0, h0, h1⟩
      have := eval_mono_of_unique_lit w T hcnt hsub env0 rfl h1
      rw [h0] at this; cases this
  subst hpol
  let sides := ancSides T p
  let andLs := (sides.filter (fun x => x.1 == .and)).map Prod.snd
  let orLs  := (sides.filter (fun x => x.1 == .or)).map Prod.snd
  refine ⟨andLs, orLs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have hsplit : ∀ (ls : List (GateOp × Formula α)),
        ((ls.filter (fun x => x.1 == .and)).map (fun x => x.2.size)).sum +
        ((ls.filter (fun x => x.1 == .or)).map (fun x => x.2.size)).sum =
        (ls.map (fun x => x.2.size)).sum := by
      intro ls; induction ls with
      | nil => rfl
      | cons a as ih =>
        cases h1 : a.1 <;> simp [h1] <;> omega
    have h1 := hsplit sides
    have h2 : 1 + (sides.map (fun x => x.2.size)).sum = T.size := ancSides_size_sum hsub
    have ha_eq : (andLs.map Formula.size).sum = ((sides.filter (fun x => x.1 == .and)).map (fun x => x.2.size)).sum := by
      simp [andLs, List.map_map]; rfl
    have ho_eq : (orLs.map Formula.size).sum = ((sides.filter (fun x => x.1 == .or)).map (fun x => x.2.size)).sum := by
      simp [orLs, List.map_map]; rfl
    rw [ha_eq, ho_eq]; omega
  ·
    intro y hy
    have hsplit : ∀ (ls : List (GateOp × Formula α)),
        ((ls.filter (fun x => x.1 == .and)).map (fun x => x.2.varCount y)).sum +
        ((ls.filter (fun x => x.1 == .or)).map (fun x => x.2.varCount y)).sum =
        (ls.map (fun x => x.2.varCount y)).sum := by
      intro ls; induction ls with
      | nil => rfl
      | cons a as ih =>
        cases h1 : a.1 <;> simp [h1] <;> omega
    have h1 := hsplit sides
    have h2 : (sides.map (fun x => x.2.varCount y)).sum = T.varCount y := ancSides_varCount_sum hsub y hy
    have ha_eq : (andLs.map (fun S => S.varCount y)).sum =
        ((sides.filter (fun x => x.1 == .and)).map (fun x => x.2.varCount y)).sum := by
      simp [andLs, List.map_map]; rfl
    have ho_eq : (orLs.map (fun S => S.varCount y)).sum =
        ((sides.filter (fun x => x.1 == .or)).map (fun x => x.2.varCount y)).sum := by
      simp [orLs, List.map_map]; rfl
    rw [ha_eq, ho_eq]; omega
  ·
    have hnoW : ∀ (F : Formula α) (q : Pos), F.varCount w = 1 → F.subAt q = some (.lit w true) →
        ∀ x ∈ ancSides F q, x.2.varCount w = 0 := by
      intro F q
      induction F generalizing q with
      | lit _ _ => intro _ _ x hx; simp [ancSides] at hx
      | node op l r ihl ihr =>
        intro hc hs
        cases q with
        | nil => simp [subAt] at hs
        | cons d q' =>
          simp only [varCount] at hc
          cases d
          · simp only [subAt] at hs
            have hl1 : 1 ≤ l.varCount w := by
              have hm : q' ∈ l.leavesOf w := (mem_leavesOf_iff w l q').mpr ⟨true, hs⟩
              rw [← leavesOf_length]; have := List.length_pos_of_mem hm; omega
            intro x hx
            simp only [ancSides, List.mem_cons] at hx
            rcases hx with rfl | hx'
            · dsimp only; omega
            · exact ihl q' (by omega) hs x hx'
          · simp only [subAt] at hs
            have hr1 : 1 ≤ r.varCount w := by
              have hm : q' ∈ r.leavesOf w := (mem_leavesOf_iff w r q').mpr ⟨true, hs⟩
              rw [← leavesOf_length]; have := List.length_pos_of_mem hm; omega
            intro x hx
            simp only [ancSides, List.mem_cons] at hx
            rcases hx with rfl | hx'
            · dsimp only; omega
            · exact ihr q' (by omega) hs x hx'
    intro S hS
    rcases List.mem_map.mp hS with ⟨x, hx, rfl⟩
    exact hnoW T p hcnt hsub x (List.mem_filter.mp hx).1
  ·
    have hnoW : ∀ (F : Formula α) (q : Pos), F.varCount w = 1 → F.subAt q = some (.lit w true) →
        ∀ x ∈ ancSides F q, x.2.varCount w = 0 := by
      intro F q
      induction F generalizing q with
      | lit _ _ => intro _ _ x hx; simp [ancSides] at hx
      | node op l r ihl ihr =>
        intro hc hs
        cases q with
        | nil => simp [subAt] at hs
        | cons d q' =>
          simp only [varCount] at hc
          cases d
          · simp only [subAt] at hs
            have hl1 : 1 ≤ l.varCount w := by
              have hm : q' ∈ l.leavesOf w := (mem_leavesOf_iff w l q').mpr ⟨true, hs⟩
              rw [← leavesOf_length]; have := List.length_pos_of_mem hm; omega
            intro x hx
            simp only [ancSides, List.mem_cons] at hx
            rcases hx with rfl | hx'
            · dsimp only; omega
            · exact ihl q' (by omega) hs x hx'
          · simp only [subAt] at hs
            have hr1 : 1 ≤ r.varCount w := by
              have hm : q' ∈ r.leavesOf w := (mem_leavesOf_iff w r q').mpr ⟨true, hs⟩
              rw [← leavesOf_length]; have := List.length_pos_of_mem hm; omega
            intro x hx
            simp only [ancSides, List.mem_cons] at hx
            rcases hx with rfl | hx'
            · dsimp only; omega
            · exact ihr q' (by omega) hs x hx'
    intro S hS
    rcases List.mem_map.mp hS with ⟨x, hx, rfl⟩
    exact hnoW T p hcnt hsub x (List.mem_filter.mp hx).1

  ·
    have hD : ∀ (F : Formula α) (q : Pos) (env : α → Bool),
        F.varCount w = 1 → F.subAt q = some (.lit w true) →
        F.eval (updateEnv env w false) = false → F.eval (updateEnv env w true) = true →
        (∀ x ∈ ancSides F q, x.1 = .and → x.2.eval env = true) ∧
        (∀ x ∈ ancSides F q, x.1 = .or  → x.2.eval env = false) := by
      intro F q env
      induction F generalizing q with
      | lit _ _ => intro _ _ _ _; simp [ancSides]
      | node op l r ihl ihr =>
        intro hc hs h0 h1
        cases q with
        | nil => simp [subAt] at hs
        | cons d q' =>
          simp only [varCount] at hc
          cases d
          · simp only [subAt] at hs
            have hl1 : 1 ≤ l.varCount w := by
              have hm : q' ∈ l.leavesOf w := (mem_leavesOf_iff w l q').mpr ⟨true, hs⟩
              rw [← leavesOf_length]; cases hl' : l.leavesOf w with | nil => simp [hl'] at hm | cons _ _ => simp
            have hr0 : r.varCount w = 0 := by omega
            have hreq1 : r.eval (updateEnv env w false) = r.eval env :=
              eval_updateEnv_self_of_varCount_zero w r hr0 false env
            have hreq2 : r.eval (updateEnv env w true) = r.eval env :=
              eval_updateEnv_self_of_varCount_zero w r hr0 true env
            simp only [eval, hreq1, hreq2] at h0 h1
            cases op
            ·
              simp only [GateOp.eval, Bool.and_eq_true, Bool.and_eq_false_iff] at h0 h1
              rcases h1 with ⟨hl1', hr'⟩
              have hl0' : l.eval (updateEnv env w false) = false := by
                rcases h0 with h0 | h0
                · exact h0
                · rw [hr'] at h0; cases h0
              obtain ⟨iha, iho⟩ := ihl q' (by omega) hs hl0' hl1'
              constructor
              · intro x hx hxa; simp only [ancSides, List.mem_cons] at hx
                rcases hx with rfl | hx'
                · exact hr'
                · exact iha x hx' hxa
              · intro x hx hxo; simp only [ancSides, List.mem_cons] at hx
                rcases hx with rfl | hx'
                · cases hxo
                · exact iho x hx' hxo
            ·
              simp only [GateOp.eval, Bool.or_eq_false_iff, Bool.or_eq_true] at h0 h1
              rcases h0 with ⟨hl0', hr'⟩
              have hl1' : l.eval (updateEnv env w true) = true := by
                rcases h1 with h1 | h1
                · exact h1
                · rw [hr'] at h1; cases h1
              obtain ⟨iha, iho⟩ := ihl q' (by omega) hs hl0' hl1'
              constructor
              · intro x hx hxa; simp only [ancSides, List.mem_cons] at hx
                rcases hx with rfl | hx'
                · cases hxa
                · exact iha x hx' hxa
              · intro x hx hxo; simp only [ancSides, List.mem_cons] at hx
                rcases hx with rfl | hx'
                · exact hr'
                · exact iho x hx' hxo
          · simp only [subAt] at hs
            have hr1 : 1 ≤ r.varCount w := by
              have hm : q' ∈ r.leavesOf w := (mem_leavesOf_iff w r q').mpr ⟨true, hs⟩
              rw [← leavesOf_length]; have := List.length_pos_of_mem hm; omega
            have hl0 : l.varCount w = 0 := by omega
            have hleq1 : l.eval (updateEnv env w false) = l.eval env :=
              eval_updateEnv_self_of_varCount_zero w l hl0 false env
            have hleq2 : l.eval (updateEnv env w true) = l.eval env :=
              eval_updateEnv_self_of_varCount_zero w l hl0 true env
            simp only [eval, hleq1, hleq2] at h0 h1
            cases op
            · simp only [GateOp.eval, Bool.and_eq_true, Bool.and_eq_false_iff] at h0 h1
              rcases h1 with ⟨hl', hr1'⟩
              have hr0' : r.eval (updateEnv env w false) = false := by
                rcases h0 with h0 | h0
                · rw [hl'] at h0; cases h0
                · exact h0
              obtain ⟨iha, iho⟩ := ihr q' (by omega) hs hr0' hr1'
              constructor
              · intro x hx hxa; simp only [ancSides, List.mem_cons] at hx
                rcases hx with rfl | hx'
                · exact hl'
                · exact iha x hx' hxa
              · intro x hx hxo; simp only [ancSides, List.mem_cons] at hx
                rcases hx with rfl | hx'
                · cases hxo
                · exact iho x hx' hxo
            · simp only [GateOp.eval, Bool.or_eq_false_iff, Bool.or_eq_true] at h0 h1
              rcases h0 with ⟨hl', hr0'⟩
              have hr1' : r.eval (updateEnv env w true) = true := by
                rcases h1 with h1 | h1
                · rw [hl'] at h1; cases h1
                · exact h1
              obtain ⟨iha, iho⟩ := ihr q' (by omega) hs hr0' hr1'
              constructor
              · intro x hx hxa; simp only [ancSides, List.mem_cons] at hx
                rcases hx with rfl | hx'
                · cases hxa
                · exact iha x hx' hxa
              · intro x hx hxo; simp only [ancSides, List.mem_cons] at hx
                rcases hx with rfl | hx'
                · exact hl'
                · exact iho x hx' hxo
    intro env h0 h1
    obtain ⟨ha, ho⟩ := hD T p env hcnt hsub h0 h1
    dsimp only
    constructor
    · rw [List.all_eq_true]
      intro S hS; rcases List.mem_map.mp hS with ⟨x, hx, rfl⟩
      rcases List.mem_filter.mp hx with ⟨hxm, hxo⟩
      exact ha x hxm (beq_iff_eq.mp hxo)
    · cases hβ : orLs.any (fun S => S.eval env)
      · rfl
      · rcases List.any_eq_true.mp hβ with ⟨S, hS, hSv⟩
        rcases List.mem_map.mp hS with ⟨x, hx, rfl⟩
        rcases List.mem_filter.mp hx with ⟨hxm, hxo⟩
        have := ho x hxm (beq_iff_eq.mp hxo)
        rw [this] at hSv; cases hSv
  ·
    have hZ1 : ∀ (F : Formula α) (q : Pos) (env : α → Bool),
        F.varCount w = 1 → F.subAt q = some (.lit w true) →
        (∀ x ∈ ancSides F q, x.1 = .and → x.2.eval env = true) →
        F.eval (updateEnv env w true) = true := by
      intro F q env
      induction F generalizing q with
      | lit v₀ pol₀ =>
        intro _ hs _
        cases q <;> simp [subAt] at hs
        rcases hs with ⟨rfl, rfl⟩
        simp [eval, updateEnv]
      | node op l r ihl ihr =>
        intro hc hs hall
        cases q with
        | nil => simp [subAt] at hs
        | cons d q' =>
          simp only [varCount] at hc
          cases d
          · simp only [subAt] at hs
            have hl1 : 1 ≤ l.varCount w := by
              have hm : q' ∈ l.leavesOf w := (mem_leavesOf_iff w l q').mpr ⟨true, hs⟩
              rw [← leavesOf_length]; have := List.length_pos_of_mem hm; omega
            have hr0 : r.varCount w = 0 := by omega
            have hreq : r.eval (updateEnv env w true) = r.eval env :=
              eval_updateEnv_self_of_varCount_zero w r hr0 true env
            have ihl' := ihl q' (by omega) hs (fun x hx hxa => hall x (List.mem_cons_of_mem _ hx) hxa)
            simp only [eval, ihl', hreq]
            cases op
            · have hr' := hall (.and, r) (List.mem_cons_self ..) rfl
              simp [GateOp.eval, hr']
            · simp [GateOp.eval]
          · simp only [subAt] at hs
            have hr1 : 1 ≤ r.varCount w := by
              have hm : q' ∈ r.leavesOf w := (mem_leavesOf_iff w r q').mpr ⟨true, hs⟩
              rw [← leavesOf_length]; have := List.length_pos_of_mem hm; omega
            have hl0 : l.varCount w = 0 := by omega
            have hleq : l.eval (updateEnv env w true) = l.eval env :=
              eval_updateEnv_self_of_varCount_zero w l hl0 true env
            have ihr' := ihr q' (by omega) hs (fun x hx hxa => hall x (List.mem_cons_of_mem _ hx) hxa)
            simp only [eval, ihr', hleq]
            cases op
            · have hl' := hall (.and, l) (List.mem_cons_self ..) rfl
              simp [GateOp.eval, hl']
            · simp [GateOp.eval]
    intro env h1
    dsimp only
    cases hα : andLs.all (fun S => S.eval env)
    · rfl
    · exfalso
      have hall : ∀ x ∈ sides, x.1 = .and → x.2.eval env = true := by
        intro x hx hxa
        have hm : x.2 ∈ andLs := List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, by simp [hxa]⟩, rfl⟩
        exact (List.all_eq_true.mp hα) x.2 hm
      have := hZ1 T p env hcnt hsub hall
      rw [h1] at this; cases this
  ·
    have hO0 : ∀ (F : Formula α) (q : Pos) (env : α → Bool),
        F.varCount w = 1 → F.subAt q = some (.lit w true) →
        (∀ x ∈ ancSides F q, x.1 = .or → x.2.eval env = false) →
        F.eval (updateEnv env w false) = false := by
      intro F q env
      induction F generalizing q with
      | lit v₀ pol₀ =>
        intro _ hs _
        cases q <;> simp [subAt] at hs
        rcases hs with ⟨rfl, rfl⟩
        simp [eval, updateEnv]
      | node op l r ihl ihr =>
        intro hc hs hall
        cases q with
        | nil => simp [subAt] at hs
        | cons d q' =>
          simp only [varCount] at hc
          cases d
          · simp only [subAt] at hs
            have hl1 : 1 ≤ l.varCount w := by
              have hm : q' ∈ l.leavesOf w := (mem_leavesOf_iff w l q').mpr ⟨true, hs⟩
              rw [← leavesOf_length]; have := List.length_pos_of_mem hm; omega
            have hr0 : r.varCount w = 0 := by omega
            have hreq : r.eval (updateEnv env w false) = r.eval env :=
              eval_updateEnv_self_of_varCount_zero w r hr0 false env
            have ihl' := ihl q' (by omega) hs (fun x hx hxo => hall x (List.mem_cons_of_mem _ hx) hxo)
            simp only [eval, ihl', hreq]
            cases op
            · simp [GateOp.eval]
            · have hr' := hall (.or, r) (List.mem_cons_self ..) rfl
              simp [GateOp.eval, hr']
          · simp only [subAt] at hs
            have hr1 : 1 ≤ r.varCount w := by
              have hm : q' ∈ r.leavesOf w := (mem_leavesOf_iff w r q').mpr ⟨true, hs⟩
              rw [← leavesOf_length]; have := List.length_pos_of_mem hm; omega
            have hl0 : l.varCount w = 0 := by omega
            have hleq : l.eval (updateEnv env w false) = l.eval env :=
              eval_updateEnv_self_of_varCount_zero w l hl0 false env
            have ihr' := ihr q' (by omega) hs (fun x hx hxo => hall x (List.mem_cons_of_mem _ hx) hxo)
            simp only [eval, ihr', hleq]
            cases op
            · simp [GateOp.eval]
            · have hl' := hall (.or, l) (List.mem_cons_self ..) rfl
              simp [GateOp.eval, hl']
    intro env h0
    dsimp only
    cases hβ : orLs.any (fun S => S.eval env)
    · exfalso
      have hall : ∀ x ∈ sides, x.1 = .or → x.2.eval env = false := by
        intro x hx hxo
        have hm : x.2 ∈ orLs := List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, by simp [hxo]⟩, rfl⟩
        cases hxv : x.2.eval env
        · rfl
        · have : orLs.any (fun S => S.eval env) = true := List.any_eq_true.mpr ⟨x.2, hm, hxv⟩
          rw [this] at hβ; cases hβ
      have := hO0 T p env hcnt hsub hall
      rw [h0] at this; cases this
    · rfl

end Formula
end Maj3FormulaSize
