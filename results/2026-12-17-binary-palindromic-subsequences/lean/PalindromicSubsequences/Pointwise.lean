module

public import PalindromicSubsequences.Main

@[expose] public section

namespace PalindromicSubsequences

open List

def T (r k : Nat) : Nat := F (min k (r - k) + 2)

theorem sum_fib2 (n : Nat) :
    (∑ i ∈ Finset.range n, F (i + 2)) + 2 = F (n + 3) := by
  induction n with
  | zero => norm_num [F, Nat.fib]
  | succ n ih =>
      rw [Finset.sum_range_succ]
      have hf : F (n + 1 + 3) = F (n + 3) + F (n + 2) := by
        simpa [show n + 1 + 3 = n + 2 + 2 by omega, show n + 3 = n + 2 + 1 by omega]
          using fib_ss (n + 2)
      omega

theorem L_even (m : Nat) :
    (∑ k ∈ Finset.range (2 * m + 1), T (2 * m) k) + 4 = F (m + 5) := by
  have hsplit : (∑ k ∈ Finset.range (2 * m + 1), T (2 * m) k)
      = (∑ k ∈ Finset.range (m + 1), T (2 * m) k)
        + (∑ i ∈ Finset.range m, T (2 * m) (m + 1 + i)) := by
    have h := Finset.sum_range_add (fun k => T (2 * m) k) (m + 1) m
    rw [show m + 1 + m = 2 * m + 1 by omega] at h
    exact h
  rw [hsplit]
  have h1 : (∑ k ∈ Finset.range (m + 1), T (2 * m) k)
      = (∑ k ∈ Finset.range (m + 1), F (k + 2)) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k < m + 1 := Finset.mem_range.mp hk
    have hm : min k (2 * m - k) = k := by
      rw [min_eq_left (by omega)]
    simp [T, hm]
  have h2 : (∑ i ∈ Finset.range m, T (2 * m) (m + 1 + i))
      = (∑ i ∈ Finset.range m, F (m + 1 - i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < m := Finset.mem_range.mp hi
    have hle : 2 * m - (m + 1 + i) ≤ m + 1 + i := by omega
    have hm : min (m + 1 + i) (2 * m - (m + 1 + i)) = m - 1 - i := by
      rw [min_eq_right hle]
      omega
    simp [T, hm]
    congr 1
    omega
  rw [h1, h2]
  have h2b : (∑ i ∈ Finset.range m, F (m + 1 - i))
      = (∑ i ∈ Finset.range m, F (m - 1 - i + 2)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < m := Finset.mem_range.mp hi
    congr 1
    omega
  rw [h2b, Finset.sum_range_reflect (fun j => F (j + 2)) m]
  have hb1 := sum_fib2 (m + 1)
  rw [show m + 1 + 3 = m + 4 by omega] at hb1
  have hb2 := sum_fib2 m
  have hf : F (m + 5) = F (m + 4) + F (m + 3) := by
    simpa [show m + 5 = m + 3 + 2 by omega, show m + 4 = m + 3 + 1 by omega]
      using fib_ss (m + 3)
  omega

theorem L_odd (m : Nat) :
    (∑ k ∈ Finset.range (2 * m + 2), T (2 * m + 1) k) + 4 = 2 * F (m + 4) := by
  have hsplit : (∑ k ∈ Finset.range (2 * m + 2), T (2 * m + 1) k)
      = (∑ k ∈ Finset.range (m + 1), T (2 * m + 1) k)
        + (∑ i ∈ Finset.range (m + 1), T (2 * m + 1) (m + 1 + i)) := by
    have h := Finset.sum_range_add (fun k => T (2 * m + 1) k) (m + 1) (m + 1)
    rw [show m + 1 + (m + 1) = 2 * m + 2 by omega] at h
    exact h
  rw [hsplit]
  have h1 : (∑ k ∈ Finset.range (m + 1), T (2 * m + 1) k)
      = (∑ k ∈ Finset.range (m + 1), F (k + 2)) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k < m + 1 := Finset.mem_range.mp hk
    have hm : min k (2 * m + 1 - k) = k := by
      rw [min_eq_left (by omega)]
    simp [T, hm]
  have h2 : (∑ i ∈ Finset.range (m + 1), T (2 * m + 1) (m + 1 + i))
      = (∑ i ∈ Finset.range (m + 1), F (m - i + 2)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < m + 1 := Finset.mem_range.mp hi
    have hle : 2 * m + 1 - (m + 1 + i) ≤ m + 1 + i := by omega
    have hm : min (m + 1 + i) (2 * m + 1 - (m + 1 + i)) = m - i := by
      rw [min_eq_right hle]
      omega
    simp [T, hm]
  rw [h1, h2]
  have h2b : (∑ i ∈ Finset.range (m + 1), F (m - i + 2))
      = (∑ i ∈ Finset.range (m + 1), F (m + 1 - 1 - i + 2)) := by
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
  rw [h2b, Finset.sum_range_reflect (fun j => F (j + 2)) (m + 1)]
  have hb := sum_fib2 (m + 1)
  rw [show m + 1 + 3 = m + 4 by omega] at hb
  omega

theorem T_row_sum (r : Nat) :
    (∑ k ∈ Finset.range (r + 1), T r k) = A r := by
  rcases Nat.even_or_odd r with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [hm]
    have h2m : m + m = 2 * m := by omega
    simp only [h2m]
    have he := L_even m
    have ha := (A_closed m).1
    omega
  · rw [hm]
    have h11 : 2 * m + 1 + 1 = 2 * m + 2 := by omega
    simp only [h11]
    have ho := L_odd m
    have ha := (A_closed m).2
    omega


def firstPos (c : Bool) (w : List Bool) : Nat := w.idxOf c
def lastPos (c : Bool) (w : List Bool) : Nat := w.length - 1 - w.reverse.idxOf c
def innerWin (c : Bool) (w : List Bool) : List Bool :=
  (w.drop (firstPos c w + 1)).take (lastPos c w - firstPos c w - 1)

def anchor (w : List Bool) (p : List Bool) : Nat :=
  match p with
  | [] => 0
  | [c] => firstPos c w
  | [c, _] => lastPos c w
  | c :: d :: e :: t =>
      let q := (d :: e :: t).take ((c :: d :: e :: t).length - 2)
      firstPos c w + 1 + anchor (innerWin c w) q
termination_by p.length
decreasing_by
  simp_wf

def C (w : List Bool) (k : Nat) : Nat :=
  ((PS w).filter (fun p => anchor w p = k)).card

def ClC (w : List Bool) (c : Bool) (k : Nat) : Nat :=
  ((Cl w c).filter (fun p => anchor w p = k)).card

theorem firstPos_decomp {w pre inner suf : List Bool} {c : Bool}
    (heq : w = pre ++ c :: (inner ++ c :: suf)) (hp : c ∉ pre) :
    firstPos c w = pre.length := by
  unfold firstPos
  rw [heq]
  rw [List.idxOf_append_of_notMem hp]
  simp

theorem lastPos_decomp {w pre inner suf : List Bool} {c : Bool}
    (heq : w = pre ++ c :: (inner ++ c :: suf)) (hs : c ∉ suf) :
    lastPos c w = pre.length + inner.length + 1 := by
  unfold lastPos
  have hrev : w.reverse = suf.reverse ++ c :: (inner.reverse ++ c :: pre.reverse) := by
    rw [heq]; simp [List.reverse_append, List.reverse_cons, List.append_assoc]
  have hsrev : c ∉ suf.reverse := by simpa using hs
  rw [hrev, List.idxOf_append_of_notMem hsrev]
  simp only [List.length_reverse, List.idxOf_cons_self]
  have hlen : w.length = pre.length + inner.length + suf.length + 2 := by
    rw [heq]; simp only [List.length_append, List.length_cons]; omega
  omega

theorem innerWin_decomp {w pre inner suf : List Bool} {c : Bool}
    (heq : w = pre ++ c :: (inner ++ c :: suf)) (hp : c ∉ pre) (hs : c ∉ suf) :
    innerWin c w = inner := by
  unfold innerWin
  rw [firstPos_decomp heq hp, lastPos_decomp heq hs]
  have hsub : pre.length + inner.length + 1 - pre.length - 1 = inner.length := by omega
  rw [hsub]
  have hw : w = (pre ++ [c]) ++ (inner ++ c :: suf) := by
    rw [heq]; simp [List.append_assoc]
  rw [hw]
  rw [show pre.length + 1 = (pre ++ [c]).length by simp]
  rw [List.drop_left, List.take_left]

theorem anchor_singleton (w : List Bool) (c : Bool) : anchor w [c] = firstPos c w := by
  simp [anchor]
theorem anchor_double (w : List Bool) (c : Bool) : anchor w [c, c] = lastPos c w := by
  simp [anchor]

theorem anchor_wrap_of_ne_nil (w : List Bool) (c : Bool) (q : List Bool) (hq : q ≠ []) :
    anchor w (wrap c q) = firstPos c w + 1 + anchor (innerWin c w) q := by
  cases q with
  | nil => contradiction
  | cons d t =>
      cases t with
      | nil =>
          simp [wrap, anchor]
      | cons e u =>
          simp [wrap, anchor, List.take_left]

theorem mem_inner_of_wrap {w pre inner suf : List Bool} {c : Bool} {q : List Bool}
    (heq : w = pre ++ c :: (inner ++ c :: suf)) (hp : c ∉ pre) (hs : c ∉ suf)
    (hqne : q ≠ []) (h : wrap c q ∈ PS w) : q ∈ PS inner := by
  obtain ⟨hsub, hpal, hne⟩ := mem_PS.mp h
  refine mem_PS.mpr ⟨?_, ?_, hqne⟩
  · rw [heq] at hsub
    exact (sandwich hp hs).mp hsub
  · exact (wrap_pal c q).mp hpal

theorem firstPos_lt_of_mem {w : List Bool} {c : Bool} (h : c ∈ w) :
    firstPos c w < w.length := by
  unfold firstPos
  exact List.idxOf_lt_length_iff.mpr h

theorem lastPos_lt_of_mem {w : List Bool} {c : Bool} (h : c ∈ w) :
    lastPos c w < w.length := by
  unfold lastPos
  have hrev : c ∈ w.reverse := by simpa using h
  have h1 : w.reverse.idxOf c < w.reverse.length := List.idxOf_lt_length_iff.mpr hrev
  simp only [List.length_reverse] at h1 ⊢
  omega

theorem eq_wrap_of_mem_PS {w p : List Bool} {c : Bool}
    (hp : p ∈ PS w) (hhead : p.head? = some c) (h3 : 3 ≤ p.length) :
    p = wrap c (p.tail.dropLast) := by
  obtain ⟨hsub, hpal, hne⟩ := mem_PS.mp hp
  cases p with
  | nil => exact absurd rfl hne
  | cons c' t =>
      have hc' : c' = c := by simpa using hhead
      subst c'
      have htne : t ≠ [] := by
        intro ht; subst ht; simp at h3
      have hlast : (c :: t).getLast? = some c := by
        simpa using (getLast?_eq_head?_of_pal (p := c :: t) (by simpa using hpal))
      have htlast : t.getLast? = some c := by
        cases t with
        | nil => contradiction
        | cons d u =>
            cases u with
            | nil => simp at h3
            | cons e v => simpa using hlast
      have happ : t.dropLast ++ [c] = t :=
        List.dropLast_append_getLast? (l := t) (a := c) (by rw [htlast]; simp)
      change c :: t = c :: (t.dropLast ++ [c])
      rw [happ]

theorem anchor_lt_of_mem_PS {w p : List Bool} (hp : p ∈ PS w) :
    anchor w p < w.length := by
  classical
  have H : ∀ n, ∀ (w : List Bool), w.length = n → ∀ p ∈ PS w, anchor w p < w.length := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro w hw p hp
      obtain ⟨hsub, hpal, hne⟩ := mem_PS.mp hp
      cases p with
      | nil => exact absurd rfl hne
      | cons c t =>
        cases t with
        | nil =>
            have hc : c ∈ w := by
              exact List.singleton_sublist.mp hsub
            simpa [anchor] using firstPos_lt_of_mem (w := w) hc
        | cons d t' =>
          cases t' with
          | nil =>
              have hcd : c = d := by
                have h := hpal
                simp at h
                exact h.2
              subst hcd
              have hc : c ∈ w := by
                have hmem : c ∈ (c :: c :: []) := by simp
                exact hsub.subset hmem
              simpa [anchor] using lastPos_lt_of_mem (w := w) hc
          | cons e u =>
              have h3 : 3 ≤ (c :: d :: e :: u).length := by simp
              let q := (d :: e :: u).dropLast
              have hpq : (c :: d :: e :: u) = wrap c q := by
                have := eq_wrap_of_mem_PS hp (c := c) (by simp) h3
                simpa [q] using this
              have hsubw : wrap c q <+ w := by
                rw [hpq] at hsub
                exact hsub
              have hpqps : wrap c q ∈ PS w := by
                rw [← hpq]
                exact hp
              have hqne : q ≠ [] := by
                intro hq0
                have hlen := congrArg List.length hpq
                simp [hq0, wrap] at hlen
              obtain ⟨pre, suf, hw1, hqsub, hcp⟩ := first_occ (by
                simpa [wrap] using hsubw)
              obtain ⟨inner, suf', hsuf, hqinner_sub, hcs⟩ := last_occ hqsub
              have heq : w = pre ++ c :: (inner ++ c :: suf') := by
                rw [hw1, hsuf]
              have hqinner : q ∈ PS inner := by
                exact mem_inner_of_wrap heq hcp hcs hqne hpqps
              have hlenw : w.length = pre.length + inner.length + suf'.length + 2 :=
                length_decomp heq
              have hltn : (innerWin c w).length < n := by
                rw [innerWin_decomp heq hcp hcs]
                omega
              have hiw : innerWin c w = inner := innerWin_decomp heq hcp hcs
              have hqinner' : q ∈ PS (innerWin c w) := by rw [hiw]; exact hqinner
              have hrec : anchor (innerWin c w) q < (innerWin c w).length :=
                ih (innerWin c w).length hltn (innerWin c w) rfl q hqinner'
              have hf : firstPos c w = pre.length := firstPos_decomp heq hcp
              have ha : anchor w (c :: d :: e :: u) = firstPos c w + 1 + anchor (innerWin c w) q := by
                rw [hpq]
                exact anchor_wrap_of_ne_nil w c q hqne
              have hrec' : anchor inner q < inner.length := by simpa [hiw] using hrec
              rw [ha, hf, hiw]
              omega
  exact H w.length w rfl p hp

theorem C_sum_eq_SP (w : List Bool) :
    (∑ k ∈ Finset.range w.length, C w k) = SP w := by
  have H : (PS w : Set (List Bool)).MapsTo (anchor w) (Finset.range w.length : Set Nat) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_range]
    exact anchor_lt_of_mem_PS hp
  rw [SP]
  exact (Finset.card_eq_sum_card_fiberwise H).symm

theorem C_eq_ClC_sum (w : List Bool) (k : Nat) :
    C w k = ClC w true k + ClC w false k := by
  unfold C ClC
  rw [PS_eq_union, Finset.filter_union]
  have hdisj : Disjoint
      (((Cl w true).filter (fun p => anchor w p = k)))
      (((Cl w false).filter (fun p => anchor w p = k))) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact Finset.disjoint_left.mp (Cl_disjoint w)
      (Finset.mem_filter.mp hp1).1 (Finset.mem_filter.mp hp2).1
  rw [Finset.card_union_of_disjoint hdisj]

theorem ClC_of_count_zero {w : List Bool} {c : Bool} (h : w.count c = 0) (k : Nat) :
    ClC w c k = 0 := by
  unfold ClC
  have hempty : Cl w c = ∅ := Finset.card_eq_zero.mp (Cl_card_of_count_zero h)
  rw [hempty]; simp

theorem ClC_of_count_one {w : List Bool} {c : Bool} (h : w.count c = 1) (k : Nat) :
    ClC w c k = if k = firstPos c w then 1 else 0 := by
  have hmem : c ∈ w := List.one_le_count_iff.mp (by omega)
  have hset : Cl w c = {[c]} := by
    apply Finset.Subset.antisymm (Cl_subset_singleton h)
    rw [Finset.singleton_subset_iff]
    exact singleton_mem_Cl.mpr hmem
  unfold ClC
  rw [hset, Finset.filter_singleton]
  by_cases hk : k = firstPos c w
  · have ha : anchor w [c] = k := by rw [anchor_singleton, hk]
    rw [if_pos ha, Finset.card_singleton, if_pos hk]
  · have ha : anchor w [c] ≠ k := by
      intro h
      apply hk
      rw [anchor_singleton] at h
      exact h.symm
    rw [if_neg ha, Finset.card_empty, if_neg hk]

theorem ClC_decomp {w pre inner suf : List Bool} {c : Bool} {k : Nat}
    (heq : w = pre ++ c :: (inner ++ c :: suf)) (hp : c ∉ pre) (hs : c ∉ suf) :
    ClC w c k =
      (if k = firstPos c w then 1 else 0)
      + (if k = lastPos c w then 1 else 0)
      + (if firstPos c w < k ∧ k < lastPos c w then
           C inner (k - firstPos c w - 1) else 0) := by
  let S : Finset (List Bool) := insert [] (PS inner)
  have hset := Cl_eq_decomp heq hp hs
  have hf : firstPos c w = pre.length := firstPos_decomp heq hp
  have hl : lastPos c w = pre.length + inner.length + 1 := lastPos_decomp heq hs
  have hiw : innerWin c w = inner := innerWin_decomp heq hp hs
  have hdisj : ([c] : List Bool) ∉ Finset.image (wrap c) S := by
    intro hmem
    obtain ⟨q, -, hq⟩ := Finset.mem_image.mp hmem
    have hlen := wrap_length c q
    rw [hq] at hlen
    simp at hlen
  have himgcard : ((Finset.image (wrap c) S).filter (fun p => anchor w p = k)).card
      = (S.filter (fun q => anchor w (wrap c q) = k)).card := by
    rw [Finset.filter_image]
    exact Finset.card_image_of_injective _ (wrap_inj c)
  have hTnot : ([c] : List Bool) ∉ (Finset.image (wrap c) S).filter (fun p => anchor w p = k) := by
    intro h
    exact hdisj (Finset.mem_filter.mp h).1
  have hstep1 : ClC w c k =
      (if anchor w [c] = k then 1 else 0)
      + (S.filter (fun q => anchor w (wrap c q) = k)).card := by
    unfold ClC
    rw [hset, Finset.filter_insert]
    by_cases hk : anchor w [c] = k
    · rw [if_pos hk, Finset.card_insert_of_notMem hTnot, himgcard]
      simp [hk]
      omega
    · rw [if_neg hk, himgcard]
      simp [hk]
  have hS : (S.filter (fun q => anchor w (wrap c q) = k)).card =
      (if anchor w (wrap c []) = k then 1 else 0)
      + ((PS inner).filter (fun q => anchor w (wrap c q) = k)).card := by
    unfold S
    rw [Finset.filter_insert]
    by_cases h0 : anchor w (wrap c []) = k
    · rw [if_pos h0]
      have hnot : ([] : List Bool) ∉ (PS inner).filter (fun q => anchor w (wrap c q) = k) := by
        intro h
        exact (nil_notMem_PS inner) (Finset.mem_filter.mp h).1
      rw [Finset.card_insert_of_notMem hnot]
      simp [h0]
      omega
    · rw [if_neg h0]
      simp [h0]
  have ha0 : anchor w (wrap c []) = lastPos c w := by
    have hw0 : wrap c [] = [c, c] := by simp [wrap]
    rw [hw0, anchor_double]
  have hinner : ((PS inner).filter (fun q => anchor w (wrap c q) = k)).card =
      if firstPos c w < k ∧ k < lastPos c w then
        C inner (k - firstPos c w - 1) else 0 := by
    by_cases hcond : firstPos c w < k ∧ k < lastPos c w
    · rw [if_pos hcond]
      have hset2 : (PS inner).filter (fun q => anchor w (wrap c q) = k)
          = (PS inner).filter (fun q => anchor inner q = k - firstPos c w - 1) := by
        ext q
        constructor
        · intro hq
          obtain ⟨hqP, hqeq⟩ := Finset.mem_filter.mp hq
          have hqne : q ≠ [] := by
            intro hq0; exact (nil_notMem_PS inner) (hq0 ▸ hqP)
          have hqwrap : anchor w (wrap c q) = firstPos c w + 1 + anchor inner q := by
            have := anchor_wrap_of_ne_nil w c q hqne
            rwa [hiw] at this
          rw [hqwrap] at hqeq
          have hlt : anchor inner q < inner.length := anchor_lt_of_mem_PS hqP
          refine Finset.mem_filter.mpr ⟨hqP, ?_⟩
          omega
        · intro hq
          obtain ⟨hqP, hqain⟩ := Finset.mem_filter.mp hq
          have hqne : q ≠ [] := by
            intro hq0; exact (nil_notMem_PS inner) (hq0 ▸ hqP)
          have hqwrap : anchor w (wrap c q) = firstPos c w + 1 + anchor inner q := by
            have := anchor_wrap_of_ne_nil w c q hqne
            rwa [hiw] at this
          have hlt : anchor inner q < inner.length := anchor_lt_of_mem_PS hqP
          refine Finset.mem_filter.mpr ⟨hqP, ?_⟩
          rw [hqwrap, hqain]
          omega
      rw [hset2]
      rfl
    · rw [if_neg hcond]
      rw [Finset.card_eq_zero]
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      obtain ⟨hqP, hqeq⟩ := Finset.mem_filter.mp hq
      have hqne : q ≠ [] := by
        intro hq0; exact (nil_notMem_PS inner) (hq0 ▸ hqP)
      have hqwrap : anchor w (wrap c q) = firstPos c w + 1 + anchor inner q := by
        have := anchor_wrap_of_ne_nil w c q hqne
        rwa [hiw] at this
      have hlt : anchor inner q < inner.length := anchor_lt_of_mem_PS hqP
      apply hcond
      rw [hqwrap] at hqeq
      constructor <;> omega
  rw [hstep1, hS, hinner, anchor_singleton, ha0]
  simp only [eq_comm]
  omega

theorem ClC_of_count_two_le {w : List Bool} {c : Bool} (h : 2 ≤ w.count c) (k : Nat) :
    ClC w c k =
      (if k = firstPos c w then 1 else 0)
      + (if k = lastPos c w then 1 else 0)
      + (if firstPos c w < k ∧ k < lastPos c w then
           C (innerWin c w) (k - firstPos c w - 1) else 0) := by
  obtain ⟨pre, inner, suf, hp, hs, heq⟩ := exists_decomp c w h
  have hrec := ClC_decomp (w := w) (pre := pre) (inner := inner) (suf := suf)
    (c := c) (k := k) heq hp hs
  rw [hrec, ← innerWin_decomp heq hp hs]

theorem lastPos_pos_of_count_two_le {w : List Bool} {c : Bool} (h : 2 ≤ w.count c) :
    lastPos c w ≠ 0 := by
  obtain ⟨pre, inner, suf, hp, hs, heq⟩ := exists_decomp c w h
  have hl : lastPos c w = pre.length + inner.length + 1 := lastPos_decomp heq hs
  omega

theorem C_zero {w : List Bool} (hw : w ≠ []) : C w 0 = 1 := by
  cases w with
  | nil => exact absurd rfl hw
  | cons c t =>
      have hc_mem : c ∈ (c :: t) := by simp
      have hcnt_pos : 1 ≤ (c :: t).count c := List.one_le_count_iff.mpr hc_mem
      have hf_c : firstPos c (c :: t) = 0 := by simp [firstPos]
      have hcc : ClC (c :: t) c 0 = 1 := by
        by_cases hcnt1 : (c :: t).count c = 1
        · rw [ClC_of_count_one hcnt1]
          simp [hf_c]
        · have hcnt2 : 2 ≤ (c :: t).count c := by omega
          rw [ClC_of_count_two_le hcnt2]
          have hl : lastPos c (c :: t) ≠ 0 := lastPos_pos_of_count_two_le hcnt2
          have hl0 : (0 : Nat) ≠ lastPos c (c :: t) := by omega
          simp [hf_c, hl0]
      have hfz : firstPos (!c) (c :: t) ≠ 0 := by
        unfold firstPos
        rw [List.idxOf_cons_ne (a := !c) (b := c) (l := t) (by cases c <;> simp)]
        simp
      have hzz : ClC (c :: t) (!c) 0 = 0 := by
        by_cases hcnt0 : (c :: t).count (!c) = 0
        · rw [ClC_of_count_zero hcnt0]
        · have hcntpos : 1 ≤ (c :: t).count (!c) := by omega
          by_cases hcnt1 : (c :: t).count (!c) = 1
          · rw [ClC_of_count_one hcnt1]
            have hfz0 : (0 : Nat) ≠ firstPos (!c) (c :: t) := by omega
            simp [hfz0]
          · have hcnt2 : 2 ≤ (c :: t).count (!c) := by omega
            rw [ClC_of_count_two_le hcnt2]
            have hl : lastPos (!c) (c :: t) ≠ 0 := lastPos_pos_of_count_two_le hcnt2
            have hl0 : (0 : Nat) ≠ lastPos (!c) (c :: t) := by omega
            have hfz0 : (0 : Nat) ≠ firstPos (!c) (c :: t) := by omega
            simp [hfz0, hl0]
      rw [C_eq_ClC_sum (w := c :: t) (k := 0)]
      cases c with
      | false =>
          simp only [Bool.not_false] at hzz
          rw [hzz, hcc]
      | true =>
          simp only [Bool.not_true] at hzz
          rw [hcc, hzz]

theorem firstPos_reverse {w : List Bool} {c : Bool} (h : c ∈ w) :
    firstPos c w.reverse = w.length - 1 - lastPos c w := by
  unfold firstPos lastPos
  have hmemrev : c ∈ w.reverse := by simpa using h
  have h1 : w.reverse.idxOf c < w.length := by
    have := List.idxOf_lt_length_iff.mpr hmemrev
    simpa using this
  omega

theorem lastPos_reverse (w : List Bool) (c : Bool) :
    lastPos c w.reverse = w.length - 1 - firstPos c w := by
  unfold lastPos firstPos
  rw [List.reverse_reverse]
  simp

theorem innerWin_reverse {w : List Bool} {c : Bool} (h : 2 ≤ w.count c) :
    innerWin c w.reverse = (innerWin c w).reverse := by
  obtain ⟨pre, inner, suf, hp, hs, heq⟩ := exists_decomp c w h
  have hrev : w.reverse = suf.reverse ++ c :: (inner.reverse ++ c :: pre.reverse) := by
    rw [heq]
    simp [List.reverse_append, List.reverse_cons, List.append_assoc]
  have hcrev : c ∉ suf.reverse := by simpa using hs
  have hprev : c ∉ pre.reverse := by simpa using hp
  rw [innerWin_decomp hrev hcrev hprev, innerWin_decomp heq hp hs]

theorem lastPos_eq_firstPos_of_count_one {w : List Bool} {c : Bool}
    (h : w.count c = 1) : lastPos c w = firstPos c w := by
  have hmem : c ∈ w := List.one_le_count_iff.mp (by omega)
  obtain ⟨X, Y, heq, hX⟩ := exists_first_split c w hmem
  have hY : c ∉ Y := by
    intro hYmem
    have hX0 : X.count c = 0 := List.count_eq_zero.mpr hX
    have hYpos : 0 < Y.count c := List.count_pos_iff.mpr hYmem
    have hcount : w.count c = 1 + Y.count c := by
      rw [heq]
      simp [List.count_append, hX0]
      omega
    omega
  have hlenw : w.length = X.length + Y.length + 1 := by
    rw [heq]; simp; omega
  have hf : firstPos c w = X.length := by
    unfold firstPos
    rw [heq, List.idxOf_append_of_notMem hX]
    simp
  have hl : lastPos c w = X.length := by
    unfold lastPos
    have hrev : w.reverse = Y.reverse ++ c :: X.reverse := by
      rw [heq]; simp [List.reverse_append, List.reverse_cons, List.append_assoc]
    rw [hrev, List.idxOf_append_of_notMem (by simpa using hY)]
    simp only [List.length_reverse, List.idxOf_cons_self]
    omega
  rw [hl, hf]

theorem firstPos_lt_lastPos_of_count_two_le {w : List Bool} {c : Bool}
    (h : 2 ≤ w.count c) : firstPos c w < lastPos c w := by
  obtain ⟨pre, inner, suf, hp, hs, heq⟩ := exists_decomp c w h
  have hf := firstPos_decomp heq hp
  have hl := lastPos_decomp heq hs
  omega

theorem innerWin_length {w : List Bool} {c : Bool} (h : 2 ≤ w.count c) :
    (innerWin c w).length = lastPos c w - firstPos c w - 1 := by
  obtain ⟨pre, inner, suf, hp, hs, heq⟩ := exists_decomp c w h
  have hf := firstPos_decomp heq hp
  have hl := lastPos_decomp heq hs
  rw [innerWin_decomp heq hp hs]
  omega

theorem innerWin_lt_of_count_two_le {w : List Bool} {c : Bool}
    (h : 2 ≤ w.count c) : (innerWin c w).length < w.length := by
  obtain ⟨pre, inner, suf, hp, hs, heq⟩ := exists_decomp c w h
  rw [innerWin_decomp heq hp hs]
  have hlen := length_decomp heq
  omega

theorem reverse_mutual (n : Nat) :
    (∀ (w : List Bool), w.length = n → ∀ k, k < w.length →
        C w.reverse k = C w (w.length - 1 - k)) ∧
    (∀ (w : List Bool), w.length = n → ∀ c k, k < w.length →
        ClC w.reverse c k = ClC w c (w.length - 1 - k)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hClC : ∀ (w : List Bool), w.length = n → ∀ c k, k < w.length →
        ClC w.reverse c k = ClC w c (w.length - 1 - k) := by
      intro w hw c k hk
      by_cases hc0 : w.count c = 0
      · have hc0r : w.reverse.count c = 0 := by simpa using hc0
        rw [ClC_of_count_zero hc0r, ClC_of_count_zero hc0]
      · by_cases hc1 : w.count c = 1
        · have hc1r : w.reverse.count c = 1 := by simpa using hc1
          have hmem : c ∈ w := List.one_le_count_iff.mp (by omega)
          have hf_lt : firstPos c w < w.length := firstPos_lt_of_mem hmem
          have hfre : firstPos c w.reverse = w.length - 1 - firstPos c w := by
            rw [firstPos_reverse hmem, lastPos_eq_firstPos_of_count_one hc1]
          rw [ClC_of_count_one hc1r, ClC_of_count_one hc1, hfre]
          by_cases hkk : k = w.length - 1 - firstPos c w
          · have hkk2 : w.length - 1 - k = firstPos c w := by omega
            rw [if_pos hkk, if_pos hkk2]
          · have hkk2 : w.length - 1 - k ≠ firstPos c w := by
              intro h; apply hkk; omega
            rw [if_neg hkk, if_neg hkk2]
        · have hc2 : 2 ≤ w.count c := by omega
          have hc2r : 2 ≤ w.reverse.count c := by simpa using hc2
          have hmem : c ∈ w := List.one_le_count_iff.mp (by omega)
          have hfl : firstPos c w < lastPos c w := firstPos_lt_lastPos_of_count_two_le hc2
          have hf_lt : firstPos c w < w.length := firstPos_lt_of_mem hmem
          have hl_lt : lastPos c w < w.length := lastPos_lt_of_mem hmem
          have hfre := firstPos_reverse (w := w) (c := c) hmem
          have hlre := lastPos_reverse w c
          have hiwrev := innerWin_reverse hc2
          have hinnerlen := innerWin_length hc2
          have hinnerlt := innerWin_lt_of_count_two_le hc2
          rw [ClC_of_count_two_le hc2r, ClC_of_count_two_le hc2, hfre, hlre, hiwrev]
          have h1 : (if k = w.length - 1 - lastPos c w then 1 else 0)
              = (if w.length - 1 - k = lastPos c w then 1 else 0) := by
            have hiff : (k = w.length - 1 - lastPos c w) ↔
                (w.length - 1 - k = lastPos c w) := by omega
            by_cases hA : k = w.length - 1 - lastPos c w
            · have hB : w.length - 1 - k = lastPos c w := hiff.mp hA
              rw [if_pos hA, if_pos hB]
            · have hB : w.length - 1 - k ≠ lastPos c w :=
                fun h => hA (hiff.mpr h)
              rw [if_neg hA, if_neg hB]
          have h2 : (if k = w.length - 1 - firstPos c w then 1 else 0)
              = (if w.length - 1 - k = firstPos c w then 1 else 0) := by
            have hiff : (k = w.length - 1 - firstPos c w) ↔
                (w.length - 1 - k = firstPos c w) := by omega
            by_cases hA : k = w.length - 1 - firstPos c w
            · have hB : w.length - 1 - k = firstPos c w := hiff.mp hA
              rw [if_pos hA, if_pos hB]
            · have hB : w.length - 1 - k ≠ firstPos c w :=
                fun h => hA (hiff.mpr h)
              rw [if_neg hA, if_neg hB]
          have hiffc : (w.length - 1 - lastPos c w < k ∧
                k < w.length - 1 - firstPos c w)
              ↔ (firstPos c w < w.length - 1 - k ∧
                w.length - 1 - k < lastPos c w) := by omega
          have h3 : (if (w.length - 1 - lastPos c w < k ∧
                k < w.length - 1 - firstPos c w) then
                  C ((innerWin c w).reverse)
                    (k - (w.length - 1 - lastPos c w) - 1) else 0)
              = (if (firstPos c w < w.length - 1 - k ∧
                  w.length - 1 - k < lastPos c w) then
                  C (innerWin c w)
                    ((w.length - 1 - k) - firstPos c w - 1) else 0) := by
            by_cases hA : (w.length - 1 - lastPos c w < k ∧
                k < w.length - 1 - firstPos c w)
            · have hB := hiffc.mp hA
              rw [if_pos hA, if_pos hB]
              have hjlt : k - (w.length - 1 - lastPos c w) - 1
                  < (innerWin c w).length := by omega
              have hltn : (innerWin c w).length < n := by omega
              have hCi := (ih (innerWin c w).length hltn).1 (innerWin c w) rfl
                (k - (w.length - 1 - lastPos c w) - 1) hjlt
              rw [hCi]
              congr 1
              omega
            · have hB : ¬((firstPos c w < w.length - 1 - k ∧
                  w.length - 1 - k < lastPos c w)) := fun h => hA (hiffc.mpr h)
              rw [if_neg hA, if_neg hB]
          rw [h1, h2, h3]
          omega
    have hC : ∀ (w : List Bool), w.length = n → ∀ k, k < w.length →
        C w.reverse k = C w (w.length - 1 - k) := by
      intro w hw k hk
      rw [C_eq_ClC_sum (w := w.reverse) (k := k),
          C_eq_ClC_sum (w := w) (k := w.length - 1 - k),
          hClC w hw true k hk, hClC w hw false k hk]
    exact ⟨hC, hClC⟩

theorem C_reverse {w : List Bool} {k : Nat} (hk : k < w.length) :
    C w.reverse k = C w (w.length - 1 - k) :=
  (reverse_mutual w.length).1 w rfl k hk

theorem ClC_reverse {w : List Bool} {c : Bool} {k : Nat} (hk : k < w.length) :
    ClC w.reverse c k = ClC w c (w.length - 1 - k) :=
  (reverse_mutual w.length).2 w rfl c k hk

theorem C_le_fib_aux (k : Nat) : ∀ (w : List Bool), k < w.length → C w k ≤ F (k + 2) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro w hk
    by_cases hk0 : k = 0
    · subst hk0
      have hw : w ≠ [] := by intro h; subst h; simp at hk
      rw [C_zero hw]
      norm_num [F, Nat.fib]
    · have hk1 : 1 ≤ k := by omega
      cases w with
      | nil => simp at hk
      | cons c t =>
        have hsum : C (c :: t) k = ClC (c :: t) c k + ClC (c :: t) (!c) k := by
          rw [C_eq_ClC_sum]
          cases c with
          | false => simp [Bool.not_false, add_comm]
          | true => simp [Bool.not_true, add_comm]
        have hcb : ClC (c :: t) c k ≤ F (k + 1) := by
          have hc_pos : 1 ≤ (c :: t).count c :=
            List.one_le_count_iff.mpr (by simp)
          have hf0 : firstPos c (c :: t) = 0 := by simp [firstPos]
          by_cases hc1 : (c :: t).count c = 1
          · rw [ClC_of_count_one hc1, hf0]
            rw [if_neg (by omega : k ≠ 0)]
            exact Nat.zero_le _
          · have hc2 : 2 ≤ (c :: t).count c := by omega
            have hrec := ClC_of_count_two_le hc2 (k := k)
            rw [hrec, hf0]
            have hl_lt : lastPos c (c :: t) < (c :: t).length :=
              lastPos_lt_of_mem (by simp)
            have hfl : firstPos c (c :: t) < lastPos c (c :: t) :=
              firstPos_lt_lastPos_of_count_two_le hc2
            have hinnerlen : (innerWin c (c :: t)).length = lastPos c (c :: t) - 1 := by
              have := innerWin_length hc2
              simpa [hf0] using this
            rcases lt_trichotomy k (lastPos c (c :: t)) with hlt | heq | hgt
            · have hcond : 0 < k ∧ k < lastPos c (c :: t) := ⟨by omega, hlt⟩
              have h1 : (if k = 0 then 1 else 0) = 0 := by simp [show k ≠ 0 by omega]
              have h2 : (if k = lastPos c (c :: t) then 1 else 0) = 0 := by
                simp [show k ≠ lastPos c (c :: t) by omega]
              rw [h1, h2, if_pos hcond]
              have hk' : k - 0 - 1 < (innerWin c (c :: t)).length := by omega
              have hIH := ih (k - 0 - 1) (by omega) (innerWin c (c :: t)) hk'
              have hF : k - 0 - 1 + 2 = k + 1 := by omega
              rw [hF] at hIH
              simpa using hIH
            · have h1 : (if k = 0 then 1 else 0) = 0 := by simp [show k ≠ 0 by omega]
              have h2 : (if k = lastPos c (c :: t) then 1 else 0) = 1 := by
                simp [heq]
              have h3 : (if 0 < k ∧ k < lastPos c (c :: t) then
                    C (innerWin c (c :: t)) (k - 0 - 1) else 0) = 0 := by
                have : ¬ (0 < k ∧ k < lastPos c (c :: t)) := by omega
                simp [this]
              rw [h1, h2, h3]
              have hpos : 0 < F (k + 1) := Nat.fib_pos.mpr (by omega)
              omega
            · have h1 : (if k = 0 then 1 else 0) = 0 := by simp [show k ≠ 0 by omega]
              have h2 : (if k = lastPos c (c :: t) then 1 else 0) = 0 := by
                simp [show k ≠ lastPos c (c :: t) by omega]
              have h3 : (if 0 < k ∧ k < lastPos c (c :: t) then
                    C (innerWin c (c :: t)) (k - 0 - 1) else 0) = 0 := by
                have : ¬ (0 < k ∧ k < lastPos c (c :: t)) := by omega
                simp [this]
              rw [h1, h2, h3]
              exact Nat.zero_le _
        have hzb : ClC (c :: t) (!c) k ≤ F k := by
          have hfne : firstPos (!c) (c :: t) ≠ 0 := by
            unfold firstPos
            rw [List.idxOf_cons_ne (a := !c) (b := c) (l := t) (by cases c <;> simp)]
            simp
          by_cases hz0 : (c :: t).count (!c) = 0
          · rw [ClC_of_count_zero hz0]
            exact Nat.zero_le _
          · have hzpos : 1 ≤ (c :: t).count (!c) := by omega
            have hz_mem : (!c) ∈ c :: t := List.one_le_count_iff.mp hzpos
            by_cases hz1 : (c :: t).count (!c) = 1
            · rw [ClC_of_count_one hz1]
              by_cases hkz : k = firstPos (!c) (c :: t)
              · rw [if_pos hkz]
                have hpos : 0 < F k := Nat.fib_pos.mpr (by omega)
                omega
              · rw [if_neg hkz]
                exact Nat.zero_le _
            · have hz2 : 2 ≤ (c :: t).count (!c) := by omega
              have hrec := ClC_of_count_two_le hz2 (k := k)
              rw [hrec]
              have hfpos : 1 ≤ firstPos (!c) (c :: t) := by omega
              have hfl : firstPos (!c) (c :: t) < lastPos (!c) (c :: t) :=
                firstPos_lt_lastPos_of_count_two_le hz2
              rcases lt_trichotomy k (firstPos (!c) (c :: t)) with hlt | heq | hgt
              · have h1 : (if k = firstPos (!c) (c :: t) then 1 else 0) = 0 := by
                  simp [show k ≠ firstPos (!c) (c :: t) by omega]
                have h2 : (if k = lastPos (!c) (c :: t) then 1 else 0) = 0 := by
                  simp [show k ≠ lastPos (!c) (c :: t) by omega]
                have h3 : (if firstPos (!c) (c :: t) < k ∧
                      k < lastPos (!c) (c :: t) then
                    C (innerWin (!c) (c :: t)) (k - firstPos (!c) (c :: t) - 1)
                    else 0) = 0 := by
                  have : ¬ (firstPos (!c) (c :: t) < k ∧
                      k < lastPos (!c) (c :: t)) := by omega
                  simp [this]
                rw [h1, h2, h3]
                exact Nat.zero_le _
              · have h1 : (if k = firstPos (!c) (c :: t) then 1 else 0) = 1 := by
                  simp [heq]
                have h2 : (if k = lastPos (!c) (c :: t) then 1 else 0) = 0 := by
                  simp [show k ≠ lastPos (!c) (c :: t) by omega]
                have h3 : (if firstPos (!c) (c :: t) < k ∧
                      k < lastPos (!c) (c :: t) then
                    C (innerWin (!c) (c :: t)) (k - firstPos (!c) (c :: t) - 1)
                    else 0) = 0 := by
                  have : ¬ (firstPos (!c) (c :: t) < k ∧
                      k < lastPos (!c) (c :: t)) := by omega
                  simp [this]
                rw [h1, h2, h3]
                have hpos : 0 < F k := Nat.fib_pos.mpr (by omega)
                omega
              · by_cases hlt2 : k < lastPos (!c) (c :: t)
                · have hcond : firstPos (!c) (c :: t) < k ∧
                      k < lastPos (!c) (c :: t) := by omega
                  have h1 : (if k = firstPos (!c) (c :: t) then 1 else 0) = 0 := by
                    simp [show k ≠ firstPos (!c) (c :: t) by omega]
                  have h2 : (if k = lastPos (!c) (c :: t) then 1 else 0) = 0 := by
                    simp [show k ≠ lastPos (!c) (c :: t) by omega]
                  rw [h1, h2, if_pos hcond]
                  have hk' : k - firstPos (!c) (c :: t) - 1
                      < (innerWin (!c) (c :: t)).length := by
                    have := innerWin_length hz2
                    omega
                  have hIH := ih (k - firstPos (!c) (c :: t) - 1) (by omega)
                    (innerWin (!c) (c :: t)) hk'
                  have hle : k - firstPos (!c) (c :: t) - 1 + 2 ≤ k := by omega
                  simpa using le_trans hIH (Nat.fib_mono hle)
                · by_cases hkeq : k = lastPos (!c) (c :: t)
                  · have h1 : (if k = firstPos (!c) (c :: t) then 1 else 0) = 0 := by
                      simp [show k ≠ firstPos (!c) (c :: t) by omega]
                    have h2 : (if k = lastPos (!c) (c :: t) then 1 else 0) = 1 := by
                      simp [hkeq]
                    have h3 : (if firstPos (!c) (c :: t) < k ∧
                          k < lastPos (!c) (c :: t) then
                        C (innerWin (!c) (c :: t)) (k - firstPos (!c) (c :: t) - 1)
                        else 0) = 0 := by
                      have : ¬ (firstPos (!c) (c :: t) < k ∧
                          k < lastPos (!c) (c :: t)) := by omega
                      simp [this]
                    rw [h1, h2, h3]
                    have hpos : 0 < F k := Nat.fib_pos.mpr (by omega)
                    omega
                  · have h1 : (if k = firstPos (!c) (c :: t) then 1 else 0) = 0 := by
                      simp [show k ≠ firstPos (!c) (c :: t) by omega]
                    have h2 : (if k = lastPos (!c) (c :: t) then 1 else 0) = 0 := by
                      simp [show k ≠ lastPos (!c) (c :: t) by omega]
                    have h3 : (if firstPos (!c) (c :: t) < k ∧
                          k < lastPos (!c) (c :: t) then
                        C (innerWin (!c) (c :: t)) (k - firstPos (!c) (c :: t) - 1)
                        else 0) = 0 := by
                      have : ¬ (firstPos (!c) (c :: t) < k ∧
                          k < lastPos (!c) (c :: t)) := by omega
                      simp [this]
                    rw [h1, h2, h3]
                    exact Nat.zero_le _
        rw [hsum]
        calc
          ClC (c :: t) c k + ClC (c :: t) (!c) k
              ≤ F (k + 1) + F k := Nat.add_le_add hcb hzb
          _ = F (k + 2) := by rw [fib_ss k]

theorem C_le_fib (w : List Bool) (k : Nat) (hk : k < w.length) :
    C w k ≤ F (k + 2) :=
  C_le_fib_aux k w hk

theorem C_le_triangle (w : List Bool) (k : Nat) (hk : k < w.length) :
    C w k ≤ T (w.length - 1) k := by
  have h1 : C w k ≤ F (k + 2) := C_le_fib w k hk
  have hj : w.length - 1 - k < w.reverse.length := by
    simp; omega
  have h2 := C_le_fib w.reverse (w.length - 1 - k) hj
  have hrev := C_reverse (w := w) (k := w.length - 1 - k) (by omega)
  have hrev' : C w.reverse (w.length - 1 - k) = C w k := by
    rw [hrev]
    congr 1
    omega
  have h2' : C w k ≤ F (w.length - 1 - k + 2) := by
    rw [← hrev']
    exact h2
  unfold T
  by_cases hkj : k ≤ w.length - 1 - k
  · rw [show min k (w.length - 1 - k) + 2 = k + 2 by omega]
    exact h1
  · rw [show min k (w.length - 1 - k) + 2 = w.length - 1 - k + 2 by omega]
    exact h2'

theorem C_eq_triangle_iff {w : List Bool} (hw : w ≠ []) :
    (∀ k < w.length, C w k = T (w.length - 1) k) ↔ Alt w ∨ CDp w := by
  have hn : 0 < w.length := by
    cases w with
    | nil => contradiction
    | cons => simp
  have hle : ∀ k ∈ Finset.range w.length, C w k ≤ T (w.length - 1) k := by
    intro k hk
    exact C_le_triangle w k (Finset.mem_range.mp hk)
  have htr : (∑ k ∈ Finset.range w.length, T (w.length - 1) k) = A (w.length - 1) := by
    have h := T_row_sum (w.length - 1)
    have hlen : (w.length - 1) + 1 = w.length := by omega
    simpa [hlen] using h
  calc
    (∀ k < w.length, C w k = T (w.length - 1) k)
        ↔ (∑ k ∈ Finset.range w.length, C w k)
            = (∑ k ∈ Finset.range w.length, T (w.length - 1) k) := by
          rw [Finset.sum_eq_sum_iff_of_le hle]
          constructor
          · intro h k hk
            exact h k (Finset.mem_range.mp hk)
          · intro h k hk
            exact h k (Finset.mem_range.mpr hk)
    _ ↔ SP w = A (w.length - 1) := by
          rw [C_sum_eq_SP, htr]
    _ ↔ Alt w ∨ CDp w := attain_iff w hw

end PalindromicSubsequences
