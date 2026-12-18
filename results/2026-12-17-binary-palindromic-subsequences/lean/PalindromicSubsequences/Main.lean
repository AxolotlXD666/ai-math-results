/-
Maximum number of distinct palindromic subsequences of a binary word.
Main results: `main_bound`, `M_eq`, and `attain_iff`.
-/

import Mathlib

namespace PalindromicSubsequences

open List

/-! ## Fibonacci sums and the sequence A -/

abbrev F (k : Nat) : Nat := Nat.fib k

def N (k : Nat) : Nat := F (k / 2 + 2)

def A (K : Nat) : Nat := ∑ t ∈ Finset.range (K + 1), N t

@[simp] theorem A_zero : A 0 = 1 := by simp [A, N]

theorem A_succ (K : Nat) : A (K + 1) = A K + N (K + 1) := by
  simp [A, Finset.sum_range_succ]

theorem N_pos (k : Nat) : 0 < N k := by
  simp only [N]; exact Nat.fib_pos.mpr (by omega)

theorem N_mono : Monotone N := by
  intro a b h; simp only [N]; exact Nat.fib_mono (by omega)

theorem A_lt_succ (K : Nat) : A K < A (K + 1) := by
  rw [A_succ]; exact Nat.lt_add_of_pos_right (N_pos (K + 1))

theorem A_strictMono : StrictMono A := strictMono_nat_of_lt_succ A_lt_succ

theorem A_mono : Monotone A := A_strictMono.monotone

theorem fib_ss (n : Nat) : F (n + 2) = F (n + 1) + F n := by
  simp only [F]; rw [Nat.fib_add_two]; omega

theorem A_closed : ∀ m, A (2 * m) + 4 = F (m + 5) ∧ A (2 * m + 1) + 4 = 2 * F (m + 4)
  | 0 => by decide
  | (m + 1) => by
      obtain ⟨h1, h2⟩ := A_closed m
      have step2 : A (2 * (m + 1)) = A (2 * m + 1) + N (2 * m + 2) := by
        have : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [this, A_succ]
      have step3 : A (2 * (m + 1) + 1) = A (2 * (m + 1)) + N (2 * (m + 1) + 1) := by
        rw [A_succ]
      have n2 : N (2 * m + 2) = F (m + 3) := by simp only [N]; congr 1; omega
      have n3 : N (2 * (m + 1) + 1) = F (m + 3) := by simp only [N]; congr 1; omega
      have f1 : F (m + 5) = F (m + 4) + F (m + 3) := fib_ss (m + 3)
      have f2 : F (m + 6) = F (m + 5) + F (m + 4) := fib_ss (m + 4)
      constructor
      · have e0 : m + 1 + 5 = m + 6 := by omega
        rw [e0, step2, n2]; omega
      · have e0 : m + 1 + 4 = m + 5 := by omega
        rw [e0, step3, step2, n2, n3]; omega

theorem A_even_int (m : Nat) : (A (2 * m) : Int) = (F (m + 5) : Int) - 4 := by
  have := (A_closed m).1; omega

theorem A_odd_int (m : Nat) : (A (2 * m + 1) : Int) = 2 * (F (m + 4) : Int) - 4 := by
  have := (A_closed m).2; omega

theorem fib_ss_int (n : Nat) : (F (n + 2) : Int) = (F (n + 1) : Int) + (F n : Int) := by
  have := fib_ss n; omega

theorem lem_a (n : Nat) (h : 3 ≤ n) : A (n - 1) = A (n - 3) + (N (n - 1) + N (n - 2)) := by
  have e1 : n - 1 = (n - 2) + 1 := by omega
  have e2 : n - 2 = (n - 3) + 1 := by omega
  rw [e1, A_succ, e2, A_succ]; omega

theorem lem_b (n : Nat) (h : 5 ≤ n) : A (n - 1) = A (n - 3) + A (n - 5) + 4 := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · subst hm
    have hm3 : 3 ≤ m := by omega
    have key : ((A (2 * m - 1) : Int)) = (A (2 * m - 3) : Int) + (A (2 * m - 5) : Int) + 4 := by
      have p1 : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
      have p2 : 2 * m - 3 = 2 * (m - 2) + 1 := by omega
      have p3 : 2 * m - 5 = 2 * (m - 3) + 1 := by omega
      rw [p1, p2, p3, A_odd_int, A_odd_int, A_odd_int]
      have i1 : m - 1 + 4 = m - 3 + 4 + 2 := by omega
      have i2 : m - 2 + 4 = m - 3 + 4 + 1 := by omega
      rw [i1, i2, fib_ss_int (m - 3 + 4)]
      ring
    have hmm : m + m = 2 * m := by omega
    rw [hmm]
    exact_mod_cast key
  · subst hm
    have hm2 : 2 ≤ m := by omega
    have key : ((A (2 * m + 1 - 1) : Int)) = (A (2 * m + 1 - 3) : Int) + (A (2 * m + 1 - 5) : Int) + 4 := by
      have p1 : 2 * m + 1 - 1 = 2 * m := by omega
      have p2 : 2 * m + 1 - 3 = 2 * (m - 1) := by omega
      have p3 : 2 * m + 1 - 5 = 2 * (m - 2) := by omega
      rw [p1, p2, p3, A_even_int, A_even_int, A_even_int]
      have i1 : m + 5 = m - 2 + 5 + 2 := by omega
      have i2 : m - 1 + 5 = m - 2 + 5 + 1 := by omega
      rw [i1, i2, fib_ss_int (m - 2 + 5)]
      ring
    exact_mod_cast key

theorem lem_c (n : Nat) (h : 5 ≤ n) : 2 * A (n - 4) + 4 ≤ A (n - 1) := by
  have hb := lem_b n h
  have e1 : n - 4 = (n - 5) + 1 := by omega
  have e2 : n - 3 = (n - 4) + 1 := by omega
  have hA4 : A (n - 4) = A (n - 5) + N (n - 4) := by rw [e1, A_succ]
  have hA3 : A (n - 3) = A (n - 4) + N (n - 3) := by rw [e2, A_succ]
  have hN : N (n - 4) ≤ N (n - 3) := N_mono (by omega)
  omega

def IsPal (p : List Bool) : Bool := decide (p.reverse = p)

theorem isPal_iff (p : List Bool) : IsPal p = true ↔ p.reverse = p := by
  simp [IsPal]

def isPalPred (p : List Bool) : Bool := IsPal p && !p.isEmpty

theorem isPalPred_iff (p : List Bool) :
    isPalPred p = true ↔ p.reverse = p ∧ p ≠ [] := by
  simp [isPalPred, isPal_iff, Bool.and_eq_true]

/-! ## Palindromic subsequences -/

def PS (w : List Bool) : Finset (List Bool) :=
  (w.sublists.filter isPalPred).toFinset

def SP (w : List Bool) : Nat := (PS w).card

theorem mem_PS {w p : List Bool} :
    p ∈ PS w ↔ p <+ w ∧ p.reverse = p ∧ p ≠ [] := by
  simp only [PS, List.mem_toFinset, List.mem_filter, List.mem_sublists, isPalPred_iff]

def Cl (w : List Bool) (c : Bool) : Finset (List Bool) :=
  (PS w).filter (fun p => p.head? == some c)

theorem mem_Cl {w p : List Bool} {c : Bool} :
    p ∈ Cl w c ↔ (p ∈ PS w ∧ p.head? = some c) := by
  simp [Cl]

theorem PS_eq_union (w : List Bool) : PS w = Cl w true ∪ Cl w false := by
  ext p
  simp only [mem_PS, mem_Cl, Finset.mem_union]
  constructor
  · intro h
    obtain ⟨hs, hp, hne⟩ := h
    cases p with
    | nil => exact absurd rfl hne
    | cons b t =>
        cases b
        · exact Or.inr ⟨⟨hs, hp, hne⟩, rfl⟩
        · exact Or.inl ⟨⟨hs, hp, hne⟩, rfl⟩
  · intro h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h

theorem Cl_disjoint (w : List Bool) : Disjoint (Cl w true) (Cl w false) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  simp only [mem_Cl] at hp hq
  rw [hp.2] at hq
  simp at hq

theorem SP_eq (w : List Bool) : SP w = (Cl w true).card + (Cl w false).card := by
  rw [SP, PS_eq_union]
  rw [Finset.card_union_of_disjoint (Cl_disjoint w)]

theorem first_occ {α : Type*} [DecidableEq α] {c : α} {t v : List α}
    (h : c :: t <+ v) : ∃ pre suf, v = pre ++ c :: suf ∧ t <+ suf ∧ c ∉ pre := by
  induction v generalizing t with
  | nil => simp at h
  | cons b bs ih =>
      rw [sublist_cons_iff] at h
      rcases h with h' | ⟨r, heq, hr⟩
      · by_cases hbc : b = c
        · subst hbc
          exact ⟨[], bs, rfl, (Sublist.cons b (Sublist.refl t)).trans h', by simp⟩
        · obtain ⟨pre, suf, hv, ht, hc⟩ := ih h'
          refine ⟨b :: pre, suf, by rw [hv]; rfl, ht, ?_⟩
          rw [List.mem_cons]
          intro hor
          rcases hor with h1 | h1
          · exact hbc h1.symm
          · exact hc h1
      · have hcb : c = b := (List.cons.inj heq).1
        have htr : t = r := (List.cons.inj heq).2
        subst hcb htr
        exact ⟨[], bs, rfl, hr, by simp⟩

theorem last_occ {α : Type*} [DecidableEq α] {c : α} {t v : List α}
    (h : t ++ [c] <+ v) : ∃ inner suf, v = inner ++ c :: suf ∧ t <+ inner ∧ c ∉ suf := by
  have hrev : (c :: t.reverse) <+ v.reverse := by
    have := h.reverse
    simpa [List.reverse_append] using this
  obtain ⟨pre, rest, hv, ht, hc⟩ := first_occ hrev
  refine ⟨rest.reverse, pre.reverse, ?_, ?_, ?_⟩
  · have : v.reverse.reverse = (pre ++ c :: rest).reverse := by rw [hv]
    simpa [List.reverse_append] using this
  · simpa using ht.reverse
  · simpa using hc

theorem prefix_unique {α : Type*} [DecidableEq α] {c : α} :
    ∀ (pre pre' X Y : List α), c ∉ pre → c ∉ pre' →
      pre ++ c :: X = pre' ++ c :: Y → pre = pre' := by
  intro pre
  induction pre with
  | nil =>
      intro pre' X Y _ hp' heq
      cases pre' with
      | nil => rfl
      | cons b bs =>
          simp only [nil_append, cons_append, cons.injEq] at heq
          obtain ⟨hbc, _⟩ := heq
          subst hbc
          exact absurd List.mem_cons_self hp'
  | cons a as ih =>
      intro pre' X Y hp hp' heq
      have ha : c ≠ a := by
        intro h; subst h; exact hp List.mem_cons_self
      cases pre' with
      | nil =>
          simp only [nil_append, cons_append, cons.injEq] at heq
          obtain ⟨h1, _⟩ := heq
          exact absurd h1.symm ha
      | cons b bs =>
          simp only [cons_append, cons.injEq] at heq
          obtain ⟨hab, heq2⟩ := heq
          subst hab
          have hp2 : c ∉ as := fun h => hp (List.mem_cons_of_mem _ h)
          have hp2' : c ∉ bs := fun h => hp' (List.mem_cons_of_mem _ h)
          rw [ih bs X Y hp2 hp2' heq2]

theorem suffix_unique {α : Type*} [DecidableEq α] {c : α}
    (X Y suf suf' : List α) (hs : c ∉ suf) (hs' : c ∉ suf')
    (h : X ++ c :: suf = Y ++ c :: suf') : suf = suf' := by
  have hsrev : c ∉ suf.reverse := by simpa using hs
  have hsrev' : c ∉ suf'.reverse := by simpa using hs'
  have hrev : suf.reverse ++ c :: X.reverse = suf'.reverse ++ c :: Y.reverse := by
    have := congrArg List.reverse h
    simpa [List.reverse_append] using this
  have h2 := prefix_unique suf.reverse suf'.reverse X.reverse Y.reverse hsrev hsrev' hrev
  have h3 : suf.reverse.reverse = suf'.reverse.reverse := by rw [h2]
  simpa using h3

theorem sandwich {α : Type*} [DecidableEq α] {c : α} {pre inner suf q : List α}
    (hp : c ∉ pre) (hs : c ∉ suf) :
    (c :: (q ++ [c]) <+ pre ++ c :: (inner ++ c :: suf)) ↔ (q <+ inner) := by
  constructor
  · intro h
    obtain ⟨pre', suf', heq, ht, hc'⟩ := first_occ h
    have hpp : pre = pre' := prefix_unique pre pre' (inner ++ c :: suf) suf' hp hc' heq
    subst hpp
    have hsuf : suf' = inner ++ c :: suf := by
      have := congrArg (List.drop pre.length) heq
      simpa using this.symm
    rw [hsuf] at ht
    obtain ⟨inner', suf'', heq2, ht2, hc''⟩ := last_occ ht
    have hsn : suf = suf'' := suffix_unique inner inner' suf suf'' hs hc'' heq2
    subst hsn
    have hii : inner = inner' := List.append_cancel_right heq2
    rw [hii]
    exact ht2
  · intro h
    have hIns : (c :: (q ++ [c])) <+ (c :: (inner ++ (c :: suf))) := by
      apply Sublist.cons_cons
      apply Sublist.append h
      exact Sublist.cons_cons c (nil_sublist suf)
    exact Sublist.append (nil_sublist pre) hIns

def wrap (c : Bool) (q : List Bool) : List Bool := c :: (q ++ [c])

theorem wrap_rev (c : Bool) (q : List Bool) :
    (wrap c q).reverse = c :: (q.reverse ++ [c]) := by
  simp [wrap, List.reverse_append]

theorem wrap_pal (c : Bool) (q : List Bool) : (wrap c q).reverse = wrap c q ↔ q.reverse = q := by
  rw [wrap_rev, show wrap c q = c :: (q ++ [c]) from rfl]
  constructor
  · intro h
    exact List.append_cancel_right (List.cons.inj h).2
  · intro h; rw [h]

theorem wrap_ne_nil (c : Bool) (q : List Bool) : wrap c q ≠ [] := by simp [wrap]

theorem wrap_inj (c : Bool) : Function.Injective (wrap c) := by
  intro a b h
  simp only [wrap, List.cons.injEq] at h
  exact List.append_cancel_right h.2

def wordOf (n c : Nat) : List Bool := (List.range n).map (fun i => (c / 2 ^ i) % 2 == 1)

def allWords (n : Nat) : List (List Bool) := (List.range (2 ^ n)).map (wordOf n)

/-! ## First and last occurrences -/

theorem exists_first_split {α : Type*} [DecidableEq α] :
    ∀ (c : α) (w : List α), c ∈ w → ∃ X Y, w = X ++ c :: Y ∧ c ∉ X
  | c, [], h => by simp at h
  | c, b :: bs, h => by
      by_cases hbc : b = c
      · subst hbc; exact ⟨[], bs, rfl, by simp⟩
      · have h' : c ∈ bs := by
          rcases List.mem_cons.mp h with h' | h'
          · exact absurd h'.symm hbc
          · exact h'
        obtain ⟨X, Y, heq, hX⟩ := exists_first_split c bs h'
        refine ⟨b :: X, Y, by rw [heq]; rfl, ?_⟩
        intro hc
        rcases List.mem_cons.mp hc with h1 | h1
        · exact hbc h1.symm
        · exact hX h1

theorem exists_last_split {α : Type*} [DecidableEq α] (c : α) (w : List α) (h : c ∈ w) :
    ∃ X Y, w = X ++ [c] ++ Y ∧ c ∉ Y := by
  obtain ⟨X, Y, heq, hX⟩ := exists_first_split c w.reverse (by simpa using h)
  refine ⟨Y.reverse, X.reverse, ?_, ?_⟩
  · have := congrArg List.reverse heq; simpa [List.reverse_append] using this
  · simpa using hX

theorem exists_decomp {α : Type*} [DecidableEq α] :
    ∀ (c : α) (w : List α), 2 ≤ w.count c →
      ∃ pre inner suf, c ∉ pre ∧ c ∉ suf ∧ w = pre ++ c :: (inner ++ c :: suf)
  | c, [], h => by simp at h
  | c, b :: bs, h => by
      by_cases hbc : b = c
      · subst hbc
        have h1 : 1 ≤ bs.count b := by rw [List.count_cons_self] at h; omega
        obtain ⟨X, Y, heq, hY⟩ := exists_last_split b bs (List.one_le_count_iff.mp h1)
        refine ⟨[], X, Y, by simp, hY, ?_⟩
        rw [heq]; simp
      · have hcount : (b :: bs).count c = bs.count c := List.count_cons_of_ne hbc
        obtain ⟨pre, inner, suf, hp, hs, heq⟩ := exists_decomp c bs (by omega)
        refine ⟨b :: pre, inner, suf, ?_, hs, ?_⟩
        · intro hc
          rcases List.mem_cons.mp hc with h1 | h1
          · exact hbc h1.symm
          · exact hp h1
        · rw [heq]; simp

theorem length_decomp {w : List Bool} {c : Bool} {pre inner suf : List Bool}
    (heq : w = pre ++ c :: (inner ++ c :: suf)) :
    w.length = pre.length + inner.length + suf.length + 2 := by
  rw [heq]; simp only [List.length_append, List.length_cons]; omega

theorem getLast?_cons_of_ne_nil {α : Type*} (a : α) {l : List α} (h : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  rcases l with _ | ⟨b, bs⟩
  · exact absurd rfl h
  · rfl

theorem pre_eq_nil_of_head {w pre X : List Bool} {a : Bool}
    (heq : w = pre ++ a :: X) (hhead : w.head? = some a) (hp : a ∉ pre) : pre = [] := by
  rcases pre with _ | ⟨p, ps⟩
  · rfl
  · exfalso
    have h1 : w.head? = some p := by rw [heq]; rfl
    rw [h1] at hhead
    have hpa : p = a := Option.some.inj hhead
    subst hpa
    exact hp List.mem_cons_self

theorem pre_ne_nil_of_head_ne {w pre X : List Bool} {a : Bool}
    (heq : w = pre ++ a :: X) (hhead : w.head? ≠ some a) : pre ≠ [] := by
  rcases pre with _ | ⟨p, ps⟩
  · exfalso; exact hhead (by rw [heq]; rfl)
  · simp

theorem suf_eq_nil_of_last {w pre inner suf : List Bool} {a : Bool}
    (heq : w = pre ++ a :: (inner ++ a :: suf)) (hlast : w.getLast? = some a)
    (hs : a ∉ suf) : suf = [] := by
  rcases suf with _ | ⟨s, ss⟩
  · rfl
  · exfalso
    have hw2 : w = (pre ++ a :: inner) ++ a :: (s :: ss) := by rw [heq]; simp
    have h1 : w.getLast? = (a :: s :: ss).getLast? := by
      rw [hw2]; exact List.getLast?_append_cons _ a (s :: ss)
    rw [h1, List.getLast?_cons_cons] at hlast
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hlast
    exact hs (by rw [hys]; simp)

theorem suf_ne_nil_of_last_ne {w pre inner suf : List Bool} {a : Bool}
    (heq : w = pre ++ a :: (inner ++ a :: suf)) (hlast : w.getLast? ≠ some a) :
    suf ≠ [] := by
  rcases suf with _ | ⟨s, ss⟩
  · exfalso
    have h2 : w.getLast? = some a := by
      have hw : w = (pre ++ a :: inner) ++ [a] := by rw [heq]; simp
      rw [hw]; exact List.getLast?_concat
    exact hlast h2
  · simp

theorem getLast?_eq_head?_of_pal {p : List Bool} (hp : p.reverse = p) :
    p.getLast? = p.head? := by
  rw [← List.head?_reverse, hp]

theorem nil_notMem_PS (w : List Bool) : ([] : List Bool) ∉ PS w := by
  rw [mem_PS]; intro h; exact h.2.2 rfl

theorem wrap_length (c : Bool) (q : List Bool) : (wrap c q).length = q.length + 2 := by
  simp [wrap]

theorem exists_wrap_of_head_last {p : List Bool} {c : Bool}
    (hlen : 2 ≤ p.length)
    (hhead : p.head? = some c) (hlast : p.getLast? = some c) :
    ∃ q, p = wrap c q := by
  cases p with
  | nil => simp at hlen
  | cons a t =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      have ha : a = c := hhead
      rw [ha] at hlast
      cases t with
      | nil => simp at hlen
      | cons b bs =>
          have hlast2 : (b :: bs).getLast? = some c := by
            have h1 : (c :: b :: bs).getLast? = (b :: bs).getLast? := rfl
            rw [h1] at hlast; exact hlast
          have hdrop : (b :: bs).dropLast ++ [c] = (b :: bs) :=
            List.dropLast_append_getLast? c (by rw [hlast2]; exact Option.mem_some.mpr rfl)
          refine ⟨(b :: bs).dropLast, ?_⟩
          rw [wrap, hdrop, ha]

theorem length_two_le {p : List Bool} (hne : p ≠ []) (h1 : p.length ≠ 1) : 2 ≤ p.length := by
  rcases Nat.eq_zero_or_pos p.length with h0 | h0
  · exact absurd (List.length_eq_zero_iff.mp h0) hne
  · omega

theorem mem_Cl_iff {w p : List Bool} {c : Bool} :
    p ∈ Cl w c ↔ (p <+ w ∧ p.reverse = p ∧ p ≠ [] ∧ p.head? = some c) := by
  rw [mem_Cl, mem_PS]
  exact ⟨fun ⟨⟨a, b, cc⟩, d⟩ => ⟨a, b, cc, d⟩, fun ⟨a, b, cc, d⟩ => ⟨⟨a, b, cc⟩, d⟩⟩

theorem mem_PS_wrap_of {w : List Bool} {c : Bool} {pre inner suf p : List Bool}
    (heq : w = pre ++ c :: (inner ++ c :: suf)) (hp : c ∉ pre) (hs : c ∉ suf)
    (hpi : p ∈ PS inner) : wrap c p ∈ PS w := by
  obtain ⟨hsub, hpal, hne⟩ := mem_PS.mp hpi
  refine mem_PS.mpr ⟨?_, (wrap_pal c p).mpr hpal, wrap_ne_nil c p⟩
  rw [heq]
  exact (sandwich hp hs).mpr hsub

theorem mem_PS_cc {w : List Bool} {c : Bool} {pre inner suf : List Bool}
    (heq : w = pre ++ c :: (inner ++ c :: suf)) (hp : c ∉ pre) (hs : c ∉ suf) :
    wrap c [] ∈ PS w := by
  refine mem_PS.mpr ⟨?_, ?_, wrap_ne_nil c []⟩
  · rw [heq]; exact (sandwich hp hs).mpr (List.nil_sublist inner)
  · simp [wrap]

theorem Cl_eq_decomp {w : List Bool} {c : Bool} {pre inner suf : List Bool}
    (heq : w = pre ++ c :: (inner ++ c :: suf)) (hp : c ∉ pre) (hs : c ∉ suf) :
    Cl w c = insert [c] (Finset.image (wrap c) (insert [] (PS inner))) := by
  ext p
  constructor
  · intro hpc
    obtain ⟨hps, hhead⟩ := mem_Cl.mp hpc
    obtain ⟨hsub, hpal, hne⟩ := mem_PS.mp hps
    have hlast : p.getLast? = some c := by rw [getLast?_eq_head?_of_pal hpal]; exact hhead
    by_cases h1 : p.length = 1
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
      have hac : a = c := by simpa using hhead
      subst hac
      exact Finset.mem_insert_self _ _
    · have hlen2 : 2 ≤ p.length := length_two_le hne h1
      obtain ⟨q, hq⟩ := exists_wrap_of_head_last hlen2 hhead hlast
      have hsubq : q <+ inner := by
        have hw' : wrap c q <+ w := hq ▸ hsub
        rw [heq] at hw'
        exact (sandwich hp hs).mp hw'
      have hpalq : q.reverse = q := by
        have hwq : (wrap c q).reverse = wrap c q := by rw [← hq]; exact hpal
        exact (wrap_pal c q).mp hwq
      have hqmem : q ∈ insert [] (PS inner) := by
        by_cases hq0 : q = []
        · rw [hq0]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (mem_PS.mpr ⟨hsubq, hpalq, hq0⟩)
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q, hqmem, hq.symm⟩)
  · intro hmem
    rw [Finset.mem_insert] at hmem
    rcases hmem with hc | hmem
    · rw [hc]
      refine mem_Cl.mpr ⟨mem_PS.mpr ⟨?_, by simp, by simp⟩, by simp⟩
      rw [List.singleton_sublist, heq]; simp
    · obtain ⟨q, hq, hqeq⟩ := Finset.mem_image.mp hmem
      refine mem_Cl.mpr ⟨?_, ?_⟩
      · rw [← hqeq]
        rcases Finset.mem_insert.mp hq with hq0 | hq?
        · subst hq0; exact mem_PS_cc heq hp hs
        · exact mem_PS_wrap_of heq hp hs hq?
      · rw [← hqeq]; simp [wrap]

theorem Cl_card_decomp {w : List Bool} {c : Bool} {pre inner suf : List Bool}
    (heq : w = pre ++ c :: (inner ++ c :: suf)) (hp : c ∉ pre) (hs : c ∉ suf) :
    (Cl w c).card = SP inner + 2 := by
  have hset := Cl_eq_decomp heq hp hs
  have h1 : ([c] : List Bool) ∉ Finset.image (wrap c) (insert [] (PS inner)) := by
    intro hmem
    obtain ⟨q, -, hq⟩ := Finset.mem_image.mp hmem
    have hlen := wrap_length c q
    rw [hq] at hlen
    simp at hlen
  have h2 : ([] : List Bool) ∉ PS inner := nil_notMem_PS inner
  have h3 : (Finset.image (wrap c) (insert [] (PS inner))).card
      = (insert [] (PS inner)).card := Finset.card_image_of_injective _ (wrap_inj c)
  have h4 : (insert ([] : List Bool) (PS inner)).card = (PS inner).card + 1 :=
    Finset.card_insert_of_notMem h2
  rw [hset, Finset.card_insert_of_notMem h1, h3, h4, SP]

theorem count_ge_one_of_mem_Cl {w : List Bool} {c : Bool} {p : List Bool}
    (hpc : p ∈ Cl w c) : 1 ≤ p.count c := by
  obtain ⟨-, -, -, hhead⟩ := mem_Cl_iff.mp hpc
  have hmem : c ∈ p := List.mem_of_mem_head? (by rw [hhead]; exact Option.mem_some.mpr rfl)
  exact List.one_le_count_iff.mpr hmem

theorem Cl_card_of_count_zero {w : List Bool} {c : Bool} (h : w.count c = 0) :
    (Cl w c).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hpc
  obtain ⟨hsub, -, -, -⟩ := mem_Cl_iff.mp hpc
  have hle : p.count c ≤ w.count c := List.Sublist.count_le c hsub
  have hge := count_ge_one_of_mem_Cl hpc
  omega

theorem singleton_mem_Cl {w : List Bool} {c : Bool} : [c] ∈ Cl w c ↔ c ∈ w := by
  rw [mem_Cl_iff]
  constructor
  · rintro ⟨hsub, -, -, -⟩
    exact List.singleton_sublist.mp hsub
  · intro h
    refine ⟨List.singleton_sublist.mpr h, ?_, ?_, ?_⟩ <;> simp

theorem Cl_subset_singleton {w : List Bool} {c : Bool} (h : w.count c = 1) :
    Cl w c ⊆ {[c]} := by
  intro p hpc
  obtain ⟨hsub, hpal, hne, hhead⟩ := mem_Cl_iff.mp hpc
  rw [Finset.mem_singleton]
  have hlast : p.getLast? = some c := by rw [getLast?_eq_head?_of_pal hpal]; exact hhead
  have hcnt : p.count c ≤ 1 := by
    have := List.Sublist.count_le c hsub; omega
  cases p with
  | nil => exact absurd rfl hne
  | cons a t =>
      have ha : a = c := by simpa using hhead
      rw [ha, List.count_cons_self] at hcnt
      have htcnt : t.count c = 0 := by omega
      by_cases ht : t = []
      · subst ht; rw [ha]
      · exfalso
        have hlast2 : t.getLast? = some c := by
          have h1 : (a :: t).getLast? = t.getLast? := getLast?_cons_of_ne_nil a ht
          rw [h1] at hlast; exact hlast
        obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hlast2
        rw [hys, List.count_append] at htcnt
        simp at htcnt

theorem Cl_card_of_count_one {w : List Bool} {c : Bool} (h : w.count c = 1) :
    (Cl w c).card = 1 := by
  have hsub := Cl_subset_singleton h
  have hle : (Cl w c).card ≤ 1 := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_singleton] at this
  have hmem : c ∈ w := List.one_le_count_iff.mp (by omega)
  have hne : (Cl w c).Nonempty := ⟨[c], singleton_mem_Cl.mpr hmem⟩
  have hpos : 0 < (Cl w c).card := Finset.card_pos.mpr hne
  omega

theorem Cl_card_le_one {w : List Bool} {c : Bool} (h : w.count c ≤ 1) : (Cl w c).card ≤ 1 := by
  rcases Nat.eq_zero_or_pos (w.count c) with h0 | hpos
  · rw [Cl_card_of_count_zero h0]; omega
  · rw [Cl_card_of_count_one (by omega)]

theorem bound_small : ∀ (w : List Bool), w.length ≤ 4 → SP w ≤ A (w.length - 1) := by
  intro w h
  match w with
  | [] => decide
  | [a] => cases a <;> decide
  | [a, b] => cases a <;> cases b <;> decide
  | [a, b, c] => cases a <;> cases b <;> cases c <;> decide
  | [a, b, c, d] => cases a <;> cases b <;> cases c <;> cases d <;> decide
  | _ :: _ :: _ :: _ :: _ :: _ => simp only [List.length_cons] at h; omega

theorem Cl_card_le_of_decomp {w : List Bool} {c : Bool} {pre inner suf : List Bool} {M n : Nat}
    (hw : w.length = n)
    (heq : w = pre ++ c :: (inner ++ c :: suf)) (hp : c ∉ pre) (hs : c ∉ suf)
    (hM : inner.length ≤ M)
    (ih : ∀ m, m < n → ∀ v : List Bool, v.length = m → SP v ≤ A (m - 1)) :
    (Cl w c).card ≤ A (M - 1) + 2 := by
  have hcard := Cl_card_decomp heq hp hs
  have hlen := length_decomp heq
  have hlt : inner.length < n := by omega
  have hSP := ih inner.length hlt inner rfl
  have hmono : A (inner.length - 1) ≤ A (M - 1) := A_mono (by omega)
  omega

theorem Cl_left {w : List Bool} {c : Bool} {n : Nat} (hw : w.length = n) (hn : 5 ≤ n)
    (ih : ∀ m, m < n → ∀ v : List Bool, v.length = m → SP v ≤ A (m - 1))
    (hhead : w.head? = some c) (hlast : w.getLast? ≠ some c) :
    (Cl w c).card ≤ A (n - 4) + 2 := by
  by_cases hcnt : 2 ≤ w.count c
  · obtain ⟨pre, inner, suf, hp, hs, heq⟩ := exists_decomp c w hcnt
    have hpre : pre = [] := pre_eq_nil_of_head heq hhead hp
    have hsuf : suf ≠ [] := suf_ne_nil_of_last_ne heq hlast
    have hlen := length_decomp heq
    have hsuflen : 1 ≤ suf.length := by
      rcases suf with _ | ⟨s, ss⟩
      · exact absurd rfl hsuf
      · simp
    have hinn : inner.length ≤ n - 3 := by omega
    have hbound := Cl_card_le_of_decomp hw heq hp hs hinn ih
    have he : n - 3 - 1 = n - 4 := by omega
    rwa [he] at hbound
  · have h1 : (Cl w c).card ≤ 1 := Cl_card_le_one (by omega)
    omega

theorem Cl_right {w : List Bool} {c : Bool} {n : Nat} (hw : w.length = n) (hn : 5 ≤ n)
    (ih : ∀ m, m < n → ∀ v : List Bool, v.length = m → SP v ≤ A (m - 1))
    (hlast : w.getLast? = some c) (hhead : w.head? ≠ some c) :
    (Cl w c).card ≤ A (n - 4) + 2 := by
  by_cases hcnt : 2 ≤ w.count c
  · obtain ⟨pre, inner, suf, hp, hs, heq⟩ := exists_decomp c w hcnt
    have hsuf : suf = [] := suf_eq_nil_of_last heq hlast hs
    have hpre : pre ≠ [] := pre_ne_nil_of_head_ne heq hhead
    have hlen := length_decomp heq
    have hprelen : 1 ≤ pre.length := by
      rcases pre with _ | ⟨p, ps⟩
      · exact absurd rfl hpre
      · simp
    have hinn : inner.length ≤ n - 3 := by omega
    have hbound := Cl_card_le_of_decomp hw heq hp hs hinn ih
    have he : n - 3 - 1 = n - 4 := by omega
    rwa [he] at hbound
  · have h1 : (Cl w c).card ≤ 1 := Cl_card_le_one (by omega)
    omega

theorem Cl_both {w : List Bool} {c : Bool} {n : Nat} (hw : w.length = n) (hn : 5 ≤ n)
    (ih : ∀ m, m < n → ∀ v : List Bool, v.length = m → SP v ≤ A (m - 1))
    (_hhead : w.head? = some c) (_hlast : w.getLast? = some c) :
    (Cl w c).card ≤ A (n - 3) + 2 := by
  by_cases hcnt : 2 ≤ w.count c
  · obtain ⟨pre, inner, suf, hp, hs, heq⟩ := exists_decomp c w hcnt
    have hlen := length_decomp heq
    have hinn : inner.length ≤ n - 2 := by omega
    exact Cl_card_le_of_decomp hw heq hp hs hinn ih
  · have h1 : (Cl w c).card ≤ 1 := Cl_card_le_one (by omega)
    omega

theorem Cl_mid {w : List Bool} {c : Bool} {n : Nat} (hw : w.length = n) (hn : 5 ≤ n)
    (ih : ∀ m, m < n → ∀ v : List Bool, v.length = m → SP v ≤ A (m - 1))
    (hhead : w.head? ≠ some c) (hlast : w.getLast? ≠ some c) :
    (Cl w c).card ≤ A (n - 5) + 2 := by
  by_cases hcnt : 2 ≤ w.count c
  · obtain ⟨pre, inner, suf, hp, hs, heq⟩ := exists_decomp c w hcnt
    have hpre : pre ≠ [] := pre_ne_nil_of_head_ne heq hhead
    have hsuf : suf ≠ [] := suf_ne_nil_of_last_ne heq hlast
    have hlen := length_decomp heq
    have hprelen : 1 ≤ pre.length := by
      rcases pre with _ | ⟨p, ps⟩
      · exact absurd rfl hpre
      · simp
    have hsuflen : 1 ≤ suf.length := by
      rcases suf with _ | ⟨s, ss⟩
      · exact absurd rfl hsuf
      · simp
    have hinn : inner.length ≤ n - 4 := by omega
    have hbound := Cl_card_le_of_decomp hw heq hp hs hinn ih
    have he : n - 4 - 1 = n - 5 := by omega
    rwa [he] at hbound
  · have h1 : (Cl w c).card ≤ 1 := Cl_card_le_one (by omega)
    omega

/-! ## Theorem 1: upper bound and maximum -/

theorem main_bound (w : List Bool) : SP w ≤ A (w.length - 1) := by
  suffices H : ∀ n, ∀ w : List Bool, w.length = n → SP w ≤ A (n - 1) from H _ w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw
    rcases Nat.lt_or_ge n 5 with hlt | hge
    · have hsm := bound_small w (by omega)
      rwa [hw] at hsm
    · have hwne : w ≠ [] := by intro h; rw [h] at hw; simp at hw; omega
      rw [SP_eq]
      obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hwne
      have htne : t ≠ [] := by
        intro h; rw [h] at hw; simp at hw; omega
      simp only [List.length_cons] at hw
      have hhead : (a :: t).head? = some a := rfl
      have hlastE : (a :: t).getLast? = some (t.getLast htne) := by
        rw [getLast?_cons_of_ne_nil a htne, List.getLast?_eq_getLast_of_ne_nil htne]
      have hlenE : (a :: t).length = t.length + 1 := rfl
      rcases a with _ | _ <;> rcases hb : t.getLast htne with _ | _ <;>
        simp only [hb] at hlastE
      ·
        have h1 := Cl_both (w := false :: t) (c := false) (n := n) hw hge ih hhead hlastE
        have hheadne : (false :: t).head? ≠ some true := by simp [hhead]
        have h2 := Cl_mid (w := false :: t) (c := true) (n := n) hw hge ih hheadne (by simp [hlastE])
        rw [show (Cl (false :: t) true).card + (Cl (false :: t) false).card
              = (Cl (false :: t) false).card + (Cl (false :: t) true).card from Nat.add_comm _ _]
        have hb' := lem_b n hge
        omega
      ·
        have h1 := Cl_left (w := false :: t) (c := false) (n := n) hw hge ih hhead (by simp [hlastE])
        have h2 := Cl_right (w := false :: t) (c := true) (n := n) hw hge ih (by simp [hlastE]) (by simp [hhead])
        have hc := lem_c n hge
        omega
      ·
        have h1 := Cl_left (w := true :: t) (c := true) (n := n) hw hge ih hhead (by simp [hlastE])
        have h2 := Cl_right (w := true :: t) (c := false) (n := n) hw hge ih (by simp [hlastE]) (by simp [hhead])
        have hc := lem_c n hge
        omega
      ·
        have h1 := Cl_both (w := true :: t) (c := true) (n := n) hw hge ih hhead hlastE
        have hheadne : (true :: t).head? ≠ some false := by simp [hhead]
        have h2 := Cl_mid (w := true :: t) (c := false) (n := n) hw hge ih hheadne (by simp [hlastE])
        have hb' := lem_b n hge
        omega

def M (n : Nat) : Nat := ((allWords n).toFinset).sup SP


theorem length_of_mem_allWords {n : Nat} {w : List Bool} (h : w ∈ allWords n) :
    w.length = n := by
  simp only [allWords, List.mem_map] at h
  obtain ⟨c, -, rfl⟩ := h
  simp [wordOf]

theorem M_le (n : Nat) : M n ≤ A (n - 1) := by
  refine Finset.sup_le (fun w hw => ?_)
  have hlen : w.length = n := length_of_mem_allWords (List.mem_toFinset.mp hw)
  have h := main_bound w
  rw [hlen] at h
  exact h

abbrev compl (w : List Bool) : List Bool := w.map (fun b => !b)
theorem compl_invol (w : List Bool) : compl (compl w) = w := by
  simp [List.map_map, Function.comp_def, Bool.not_not]
theorem compl_inj : Function.Injective compl := by
  intro a b h; have := congrArg compl h
  simpa [List.map_map, Function.comp_def, Bool.not_not] using this
theorem compl_mem (p w : List Bool) : compl p <+ w ↔ p <+ compl w := by
  constructor
  · intro h
    have h1 : compl (compl p) <+ compl w := by
      simpa only [compl] using List.Sublist.map (fun b : Bool => !b) h
    rwa [compl_invol] at h1
  · intro h
    have h1 : compl p <+ compl (compl w) := by
      simpa only [compl] using List.Sublist.map (fun b : Bool => !b) h
    rwa [compl_invol] at h1
theorem compl_rev (w : List Bool) : (compl w).reverse = compl w.reverse := by simp [List.map_reverse]
theorem compl_pal (p : List Bool) : (compl p).reverse = compl p ↔ p.reverse = p := by
  rw [compl_rev]; exact ⟨fun h => compl_inj h, fun h => congrArg compl h⟩
theorem SP_compl (w : List Bool) : SP (compl w) = SP w := by
  have key : ∀ p, p ∈ PS (compl w) ↔ compl p ∈ PS w := by
    intro p; rw [mem_PS, mem_PS, compl_mem, compl_pal]; simp
  have hcard : (PS (compl w)).card = (PS w).card := by
    rw [show PS (compl w) = (PS w).image compl from ?_, Finset.card_image_of_injective _ compl_inj]
    ext p; rw [key p, Finset.mem_image]
    exact ⟨fun h => ⟨compl p, h, compl_invol p⟩, fun ⟨q, hq, hqp⟩ => by rw [← hqp]; rwa [compl_invol]⟩
  rw [SP, SP]; exact hcard

theorem compl_cons (a : Bool) (l : List Bool) : compl (a :: l) = (!a) :: compl l := rfl

def alt : Nat → List Bool
  | 0 => []
  | 1 => [false]
  | (n + 2) => false :: true :: alt n

@[simp] theorem alt_zero : alt 0 = [] := rfl
@[simp] theorem alt_one : alt 1 = [false] := rfl
@[simp] theorem alt_ss (n : Nat) : alt (n + 2) = false :: true :: alt n := rfl
@[simp] theorem alt_two : alt 2 = [false, true] := rfl
@[simp] theorem alt_three : alt 3 = [false, true, false] := rfl
@[simp] theorem alt_four : alt 4 = [false, true, false, true] := rfl

theorem alt_even_false (k : Nat) :
    alt (2*k + 4) = false :: (compl (alt (2*k + 1)) ++ [false, true]) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e1 : 2*(k+1) + 4 = (2*k + 4) + 2 := by omega
    have h3 : alt (2*(k+1)+1) = false :: true :: alt (2*k+1) := by
      rw [show 2*(k+1)+1 = (2*k+1)+2 from by omega, alt_ss]
    rw [e1, alt_ss, ih, h3, compl_cons, compl_cons]
    simp

theorem alt_even_true (k : Nat) :
    alt (2*k + 4) = false :: true :: (alt (2*k + 1) ++ [true]) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e1 : 2*(k+1) + 4 = (2*k + 4) + 2 := by omega
    have h3 : alt (2*(k+1)+1) = false :: true :: alt (2*k+1) := by
      rw [show 2*(k+1)+1 = (2*k+1)+2 from by omega, alt_ss]
    rw [e1, alt_ss, ih, h3]
    simp

theorem alt_odd_false (k : Nat) :
    alt (2*k + 5) = false :: (compl (alt (2*k + 3)) ++ [false]) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e1 : 2*(k+1) + 5 = (2*k + 5) + 2 := by omega
    have h3 : alt (2*(k+1)+3) = false :: true :: alt (2*k+3) := by
      rw [show 2*(k+1)+3 = (2*k+3)+2 from by omega, alt_ss]
    rw [e1, alt_ss, ih, h3, compl_cons, compl_cons]
    simp

theorem alt_odd_true (k : Nat) :
    alt (2*k + 5) = false :: true :: (alt (2*k + 1) ++ [true, false]) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e1 : 2*(k+1) + 5 = (2*k + 5) + 2 := by omega
    have h3 : alt (2*(k+1)+1) = false :: true :: alt (2*k+1) := by
      rw [show 2*(k+1)+1 = (2*k+1)+2 from by omega, alt_ss]
    rw [e1, alt_ss, ih, h3]
    simp

section Counts
theorem alt_length (n : Nat) : (alt n).length = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | (k+2) => rw [alt_ss, List.length_cons, List.length_cons, ih k (by omega)]

end Counts

theorem A_even_step (k : Nat) : A (2*k+3) = 2 * A (2*k) + 4 := by
  have key : ((A (2*k+3) : Int)) = 2 * (A (2*k) : Int) + 4 := by
    have p1 : 2*k+3 = 2*(k+1)+1 := by omega
    rw [p1, A_odd_int, A_even_int]
    have i1 : k+1+4 = k+5 := by omega
    rw [i1]; ring
  exact_mod_cast key

theorem SP_alt (n : Nat) (h : 1 ≤ n) : SP (alt n) = A (n - 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 4 with hlt | hge
    · interval_cases n <;> decide
    · rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · subst hk
        have hk2 : 2 ≤ k := by omega
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
        have hw : j + 2 + (j + 2) = 2*j + 4 := by omega
        have hidx : 2*j + 4 - 1 = 2*j + 3 := by omega
        rw [hw, hidx, SP_eq]
        have he_f : alt (2*j+4) = ([] : List Bool) ++ false :: (compl (alt (2*j+1)) ++ false :: [true]) := by
          rw [alt_even_false j]; simp
        have he_t : alt (2*j+4) = [false] ++ true :: (alt (2*j+1) ++ true :: ([] : List Bool)) := by
          rw [alt_even_true j]; simp
        have hcf : (Cl (alt (2*j+4)) false).card = SP (compl (alt (2*j+1))) + 2 :=
          Cl_card_decomp he_f (by simp) (by simp)
        have hct : (Cl (alt (2*j+4)) true).card = SP (alt (2*j+1)) + 2 :=
          Cl_card_decomp he_t (by simp) (by simp)
        have ih1 : SP (alt (2*j+1)) = A (2*j) := by
          have h := ih (2*j+1) (by omega) (by omega)
          rwa [show 2*j+1-1 = 2*j from by omega] at h
        have hsc : SP (compl (alt (2*j+1))) = SP (alt (2*j+1)) := SP_compl _
        have hAs := A_even_step j
        rw [hcf, hct, hsc, ih1, hAs]
        omega
      · subst hk
        have hk2 : 2 ≤ k := by omega
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
        have hw : 2 * (j + 2) + 1 = 2*j + 5 := by omega
        have hidx : 2*j + 5 - 1 = 2*j + 4 := by omega
        rw [hw, hidx, SP_eq]
        have he_f : alt (2*j+5) = ([] : List Bool) ++ false :: (compl (alt (2*j+3)) ++ false :: ([] : List Bool)) := by
          rw [alt_odd_false j]; simp
        have he_t : alt (2*j+5) = [false] ++ true :: (alt (2*j+1) ++ true :: [false]) := by
          rw [alt_odd_true j]; simp
        have hcf : (Cl (alt (2*j+5)) false).card = SP (compl (alt (2*j+3))) + 2 :=
          Cl_card_decomp he_f (by simp) (by simp)
        have hct : (Cl (alt (2*j+5)) true).card = SP (alt (2*j+1)) + 2 :=
          Cl_card_decomp he_t (by simp) (by simp)
        have ih1 : SP (alt (2*j+1)) = A (2*j) := by
          have h := ih (2*j+1) (by omega) (by omega)
          rwa [show 2*j+1-1 = 2*j from by omega] at h
        have ih3 : SP (alt (2*j+3)) = A (2*j+2) := by
          have h := ih (2*j+3) (by omega) (by omega)
          rwa [show 2*j+3-1 = 2*j+2 from by omega] at h
        have hsc : SP (compl (alt (2*j+3))) = SP (alt (2*j+3)) := SP_compl _
        have hb := lem_b (2*j+5) (by omega)
        rw [show 2*j+5-3 = 2*j+2 from by omega, show 2*j+5-5 = 2*j from by omega,
            show 2*j+5-1 = 2*j+4 from by omega] at hb
        rw [hcf, hct, hsc, ih1, ih3, hb]
        omega

theorem wordOf_getElem? (n c i : Nat) :
    (wordOf n c)[i]? = if i < n then some ((c / 2^i) % 2 == 1) else none := by
  simp only [wordOf, List.getElem?_map]
  by_cases h : i < n
  · rw [List.getElem?_range h]; simp [h]
  · have hle : (List.range n).length ≤ i := by simpa using Nat.le_of_not_lt h
    rw [List.getElem?_eq_none_iff.mpr hle]; simp [h]

theorem div_pow_bit (j x : Nat) : ((4*x + 2) / 2^(j+2)) % 2 = (x / 2^j) % 2 := by
  have e : (2:Nat)^(j+2) = 4 * 2^j := by rw [Nat.pow_add]; ring
  rw [e, show (4:Nat) * 2^j = 4 * 2^j from rfl, ← Nat.div_div_eq_div_mul]
  rw [show (4*x + 2) / 4 = x from by omega]

theorem shift_wordOf (n c : Nat) : wordOf (n+2) (4*c+2) = false :: true :: wordOf n c := by
  apply List.ext_getElem?
  intro i
  rw [wordOf_getElem?]
  match i with
  | 0 =>
    simp only [List.getElem?_cons_zero]
    rw [ite_eq_left (show 0 < n+2 by omega)]
    have hc : (4*c+2) % 2 = 0 := by omega
    simp [hc]
  | 1 =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
    rw [ite_eq_left (show 1 < n+2 by omega)]
    have e1 : (2:Nat)^1 = 2 := rfl
    rw [e1]
    have h2 : (4*c+2)/2 = 2*c+1 := by omega
    rw [h2]
    have h3 : (2*c+1)%2 = 1 := by omega
    simp [h3]
  | (j+2) =>
    rw [List.getElem?_cons_succ, List.getElem?_cons_succ, wordOf_getElem?, div_pow_bit]
    by_cases h : j < n
    · rw [ite_eq_left (by omega), ite_eq_left h]
    · rw [ite_eq_right (by omega), ite_eq_right h]

def code : Nat → Nat
  | 0 => 0
  | 1 => 0
  | (n + 2) => 4 * code n + 2

theorem alt_eq_wordOf_code : ∀ n, alt n = wordOf n (code n)
  | 0 => rfl
  | 1 => rfl
  | (n+2) => by
      rw [alt_ss, alt_eq_wordOf_code n]
      rw [show code (n+2) = 4 * code n + 2 from rfl]
      exact (shift_wordOf n (code n)).symm

theorem code_lt : ∀ n, code n < 2^n
  | 0 => by decide
  | 1 => by decide
  | (n+2) => by
      have ih := code_lt n
      have hc : code (n+2) = 4 * code n + 2 := rfl
      have h2 : (2:Nat)^(n+2) = 2^n * 4 := by rw [Nat.pow_add]
      rw [hc, h2]
      nlinarith

theorem alt_mem_allWords (n : Nat) : alt n ∈ allWords n := by
  simp only [allWords, List.mem_map, List.mem_range]
  exact ⟨code n, code_lt n, (alt_eq_wordOf_code n).symm⟩

theorem M_ge (n : Nat) (h : 1 ≤ n) : A (n - 1) ≤ M n := by
  have hmem : alt n ∈ (allWords n).toFinset := List.mem_toFinset.mpr (alt_mem_allWords n)
  have h1 : SP (alt n) ≤ M n := Finset.le_sup (f := SP) hmem
  rw [SP_alt n h] at h1; exact h1

theorem M_eq (n : Nat) (h : 1 ≤ n) : M n = A (n - 1) := by
  have h1 := M_le n
  have h2 := M_ge n h
  omega

/-! ## Theorem 2: extremal words -/

def Alt : List Bool → Prop
  | [] => True
  | [_] => True
  | (a :: b :: t) => (a ≠ b ∧ Alt (b :: t))

def altOf : Bool → Nat → List Bool
  | _, 0 => []
  | c, (n+1) => c :: altOf (!c) n

@[simp] theorem altOf_zero (c : Bool) : altOf c 0 = [] := rfl
@[simp] theorem altOf_succ (c : Bool) (n : Nat) : altOf c (n+1) = c :: altOf (!c) n := rfl

theorem altOf_length (c : Bool) (n : Nat) : (altOf c n).length = n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp [altOf_succ, ih]

theorem altOf_head (c : Bool) (n : Nat) (hn : 1 ≤ n) : (altOf c n).head? = some c := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rfl

theorem alt_eq_altOf_false (n : Nat) : alt n = altOf false n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | (k+2) =>
        rw [alt_ss, show k+2 = k+1+1 from rfl, altOf_succ]
        simp only [Bool.not_false]
        rw [ih k (by omega)]
        rfl

theorem compl_altOf (c : Bool) (n : Nat) : compl (altOf c n) = altOf (!c) n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
      rw [altOf_succ, compl_cons, ih, altOf_succ, Bool.not_not]

theorem altOf_alt (n : Nat) : altOf false n = alt n := (alt_eq_altOf_false n).symm

theorem compl_length (w : List Bool) : (compl w).length = w.length := by simp [compl]

theorem altOf_true_eq_compl (n : Nat) : altOf true n = compl (alt n) := by
  have h := compl_altOf false n
  simp only [Bool.not_false] at h
  rw [← h, altOf_alt]

theorem alt_cons_iff (a : Bool) (l : List Bool) :
    Alt (a :: l) ↔ (∀ b, l.head? = some b → a ≠ b) ∧ Alt l := by
  cases l with
  | nil => simp [Alt]
  | cons b t =>
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        intro b' hb
        simp only [List.head?_cons, Option.some.injEq] at hb
        subst hb; exact h1
      · rintro ⟨h1, h2⟩
        exact ⟨h1 b rfl, h2⟩

theorem alt_canonical : ∀ (w : List Bool), Alt w → ∀ c, w.head? = some c → w = altOf c w.length
  | [], h, c, hh => by simp at hh
  | [a], h, c, hh => by
      simp only [List.head?_singleton, Option.some.injEq] at hh
      subst hh; simp
  | (a :: b :: u), h, c, hh => by
      have hhead : a = c := by simpa using hh
      subst hhead
      have hbn : b = !a := by
        have hne : a ≠ b := h.1
        cases a <;> cases b <;> simp_all
      subst hbn
      have ih : ((!a) :: u) = altOf (!a) ((!a) :: u).length :=
        alt_canonical ((!a) :: u) h.2 (!a) rfl
      show a :: (!a) :: u = altOf a (a :: (!a) :: u).length
      rw [show (a :: (!a) :: u).length = ((!a) :: u).length + 1 from rfl, altOf_succ]
      rw [ih]
      simp only [altOf_length]

theorem altOf_Alt_all (c : Bool) (n : Nat) : Alt (altOf c n) := by
  induction n generalizing c with
  | zero => trivial
  | succ n ih =>
      rw [altOf_succ, alt_cons_iff]
      refine ⟨?_, ih (!c)⟩
      intro b hb
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp at hb
      · rw [altOf_head (!c) n h0] at hb
        simp only [Option.some.injEq] at hb
        subst hb
        cases c <;> decide

theorem alt_Alt (n : Nat) : Alt (alt n) := by
  rw [alt_eq_altOf_false]; exact altOf_Alt_all false n

theorem SP_eq_of_Alt (w : List Bool) (hne : w ≠ []) (h : Alt w) :
    SP w = A (w.length - 1) := by
  have hpos : 1 ≤ w.length := List.length_pos_iff.mpr hne
  cases hh : w.head? with
  | none => cases w with
    | nil => exact absurd rfl hne
    | cons a t => simp at hh
  | some c =>
      have hcanon : w = altOf c w.length := alt_canonical w h c (by rw [hh])
      rw [hcanon]
      cases c
      · rw [altOf_alt, alt_length]; exact SP_alt _ hpos
      · rw [altOf_true_eq_compl, SP_compl, compl_length, alt_length]; exact SP_alt _ hpos

def cdWord (c : Bool) (m : Nat) : List Bool := altOf c m ++ (altOf c m).reverse

def CDp (w : List Bool) : Prop := ∃ h, Alt h ∧ h ≠ [] ∧ w = h ++ h.reverse

theorem Alt_compl : ∀ {w : List Bool}, Alt w → Alt (compl w)
  | [], _ => trivial
  | [_], _ => trivial
  | (_ :: _ :: _), h => by
      refine ⟨?_, Alt_compl h.2⟩
      intro he
      exact h.1 (by simpa using congrArg Bool.not he)

theorem altOf_Alt (c : Bool) (n : Nat) : Alt (altOf c n) := by
  cases c
  · rw [altOf_alt]; exact alt_Alt n
  · rw [altOf_true_eq_compl]; exact Alt_compl (alt_Alt n)

theorem cdWord_CDp (c : Bool) (m : Nat) (hm : 1 ≤ m) : CDp (cdWord c m) := by
  refine ⟨altOf c m, altOf_Alt c m, ?_, rfl⟩
  intro h
  have := altOf_length c m
  rw [h] at this; simp at this; omega

theorem CDp_iff_exists (w : List Bool) : CDp w ↔ ∃ c m, 1 ≤ m ∧ w = cdWord c m := by
  constructor
  · rintro ⟨h, halt, hne, rfl⟩
    rcases h with _ | ⟨c, h'⟩
    · exact absurd rfl hne
    · refine ⟨c, (c :: h').length, by simp, ?_⟩
      have hcanon := alt_canonical (c :: h') halt c rfl
      rw [hcanon, cdWord, altOf_length]
  · rintro ⟨c, m, hm, rfl⟩
    exact cdWord_CDp c m hm

theorem cdWord_step1 (c : Bool) (m : Nat) (hm : 1 ≤ m) :
    cdWord c m = c :: (cdWord (!c) (m - 1) ++ [c]) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  show altOf c (k+1) ++ (altOf c (k+1)).reverse = c :: (cdWord (!c) k ++ [c])
  rw [altOf_succ, cdWord, List.reverse_cons]
  simp only [List.cons_append, List.append_assoc]

theorem cdWord_step2 (c : Bool) (m : Nat) (hm : 2 ≤ m) :
    cdWord c m = c :: (!c) :: (cdWord c (m - 2) ++ [(!c), c]) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  show altOf c (k+2) ++ (altOf c (k+2)).reverse = c :: (!c) :: (cdWord c k ++ [(!c), c])
  rw [cdWord, altOf_succ, altOf_succ, List.reverse_cons, List.reverse_cons]
  simp only [List.cons_append, List.append_assoc, Bool.not_not]
  simp

theorem cdWord_form1 (c : Bool) (m : Nat) (hm : 1 ≤ m) :
    cdWord c m = ([] : List Bool) ++ c :: (cdWord (!c) (m - 1) ++ c :: ([] : List Bool)) := by
  rw [cdWord_step1 c m hm]; simp

theorem cdWord_form2 (c : Bool) (m : Nat) (hm : 2 ≤ m) :
    cdWord c m = [c] ++ (!c) :: (cdWord c (m - 2) ++ (!c) :: [c]) := by
  rw [cdWord_step2 c m hm]; rfl

theorem SP_cdWord (m : Nat) : ∀ c : Bool, 1 ≤ m → SP (cdWord c m) = A (2*m - 1) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro c hm
    rcases Nat.lt_or_ge m 3 with hlt | hge
    · interval_cases m
      · have e : cdWord c 1 = [c, c] := by cases c <;> rfl
        rw [e]; cases c <;> decide
      · have e : cdWord c 2 = [c, !c, !c, c] := by cases c <;> rfl
        rw [e]; cases c <;> decide
    · rw [SP_eq]
      have h1 := cdWord_form1 c m (by omega)
      have h2 := cdWord_form2 c m (by omega)
      have hc : c ∉ ([] : List Bool) := by simp
      have hnc : (!c) ∉ ([c] : List Bool) := by simp
      have hcl1 := Cl_card_decomp (w := cdWord c m) (c := c) (pre := []) (inner := cdWord (!c) (m-1)) (suf := []) h1 hc hc
      have hcl2 := Cl_card_decomp (w := cdWord c m) (c := !c) (pre := [c]) (inner := cdWord c (m-2)) (suf := [c]) h2 hnc hnc
      have ih1 : SP (cdWord (!c) (m-1)) = A (2*(m-1) - 1) := ih (m-1) (by omega) (!c) (by omega)
      have ih2 : SP (cdWord c (m-2)) = A (2*(m-2) - 1) := ih (m-2) (by omega) c (by omega)
      have hb := lem_b (2*m) (by omega)
      rw [show 2*m-3 = 2*(m-1)-1 from by omega, show 2*m-5 = 2*(m-2)-1 from by omega] at hb
      cases c
      · simp only [Bool.not_false] at hcl1 hcl2 ih1 ih2
        rw [hcl2, hcl1, ih2, ih1]; omega
      · simp only [Bool.not_true] at hcl1 hcl2 ih1 ih2
        rw [hcl1, hcl2, ih1, ih2]; omega

theorem fib_id5 : ∀ k, (F (k+5) : Int) = 3*(F (k+2):Int) + 2*(F (k+1):Int)
  | 0 => by decide
  | 1 => by decide
  | (k+2) => by
      have ih := fib_id5 k
      have ih2 := fib_id5 (k+1)
      have h1 : (F ((k+2)+5) : Int) = (F ((k+2)+4):Int) + (F ((k+2)+3):Int) := by
        have := fib_ss_int ((k+2)+3); simpa using this
      have ih2' : (F ((k+2)+4) : Int) = 3*(F ((k+2)+1):Int) + 2*(F ((k+2)):Int) := by
        have := fib_id5 (k+1); simpa using this
      have ih' : (F ((k+2)+3) : Int) = 3*(F (k+2):Int) + 2*(F (k+1):Int) := by
        have := fib_id5 k; simpa using this
      have hs : (F ((k+2)+1) : Int) = (F (k+2):Int) + (F (k+1):Int) := by
        have := fib_ss_int (k+1); simpa using this
      have ht : (F ((k+2)+2) : Int) = (F ((k+2)+1):Int) + (F (k+2):Int) := by
        have := fib_ss_int (k+2); simpa using this
      linarith

theorem attain_of_alt_or_cd (w : List Bool) (hne : w ≠ []) (h : Alt w ∨ CDp w) :
    SP w = A (w.length - 1) := by
  rcases h with h | h
  · exact SP_eq_of_Alt w hne h
  · obtain ⟨c, m, hm, rfl⟩ := (CDp_iff_exists w).mp h
    have hlen : (cdWord c m).length = 2*m := by
      rw [cdWord, List.length_append, List.length_reverse, altOf_length]; ring
    rw [hlen]
    exact SP_cdWord m c hm

theorem A_slack_b0 (n : Nat) (hn : 4 ≤ n) : 2 + A (n-3) < A (n-1) := by
  have ha := lem_a n (by omega)
  have h2 : N 2 ≤ N (n-1) := N_mono (by omega)
  have h1 : N 2 ≤ N (n-2) := N_mono (by omega)
  have e : N 2 = 2 := by decide
  omega

theorem A_slack_b1 (n : Nat) (hn : 4 ≤ n) : 3 + A (n-3) < A (n-1) := by
  have ha := lem_a n (by omega)
  have h2 : N 2 ≤ N (n-1) := N_mono (by omega)
  have h1 : N 2 ≤ N (n-2) := N_mono (by omega)
  have e : N 2 = 2 := by decide
  omega

theorem altOf_succ2 (c : Bool) (n : Nat) : altOf c (n+2) = c :: (!c) :: altOf c n := by
  rw [altOf_succ, altOf_succ, Bool.not_not]

theorem altOf_getLast_shift (c : Bool) (n : Nat) (hn : 1 ≤ n) :
    (altOf c (n+2)).getLast? = (altOf c n).getLast? := by
  have hne : altOf c n ≠ [] := by
    intro h; have := altOf_length c n; rw [h] at this; simp at this; omega
  rw [altOf_succ2, List.getLast?_cons_cons, List.getLast?_cons_of_ne_nil (x := !c) hne]

theorem altOf_getLast_odd (c : Bool) (k : Nat) : (altOf c (2*k+1)).getLast? = some c := by
  induction k with
  | zero => simp [altOf_succ, altOf_zero]
  | succ k ih =>
      rw [show 2*(k+1)+1 = (2*k+1)+2 from by ring]
      rw [altOf_getLast_shift c (2*k+1) (by omega), ih]

theorem altOf_getLast_even (c : Bool) (k : Nat) : (altOf c (2*k+2)).getLast? = some (!c) := by
  induction k with
  | zero => simp [altOf_succ, altOf_zero]
  | succ k ih =>
      rw [show 2*(k+1)+2 = (2*k+2)+2 from by ring]
      rw [altOf_getLast_shift c (2*k+2) (by omega), ih]

theorem Alt.head?_eq_getLast?_odd {w : List Bool} (h : Alt w) (hne : w ≠ [])
    (hodd : w.length % 2 = 1) : w.getLast? = w.head? := by
  cases hh : w.head? with
  | none => cases w with
    | nil => exact absurd rfl hne
    | cons a t => simp at hh
  | some c =>
      have hcanon : w = altOf c w.length := alt_canonical w h c (by rw [hh])
      obtain ⟨k, hk⟩ : ∃ k, w.length = 2*k+1 := ⟨w.length/2, by omega⟩
      rw [hcanon, hk, altOf_getLast_odd]

theorem Alt.head?_ne_getLast?_even {w : List Bool} (h : Alt w) (hne : w ≠ [])
    (hlen : 2 ≤ w.length) (heven : w.length % 2 = 0) : w.head? ≠ w.getLast? := by
  cases hh : w.head? with
  | none => cases w with
    | nil => exact absurd rfl hne
    | cons a t => simp at hh
  | some c =>
      have hcanon : w = altOf c w.length := alt_canonical w h c (by rw [hh])
      obtain ⟨k, hk⟩ : ∃ k, w.length = 2*k+2 := ⟨w.length/2 - 1, by omega⟩
      rw [hcanon, hk, altOf_getLast_even]
      simp only [Option.some.injEq, ne_eq]
      cases c <;> simp

def mid (w : List Bool) : List Bool := (w.drop 1).dropLast

theorem eq_cons_mid_append {w : List Bool} {c d : Bool}
    (hh : w.head? = some c) (hl : w.getLast? = some d) (hlen : 2 ≤ w.length) :
    w = c :: (mid w ++ [d]) := by
  match w, hh, hl, hlen with
  | [], hh, _, hlen => simp at hh
  | [a], hh, _, hlen => simp at hlen
  | (a :: b :: bs), hh, hl, _ =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      have hl2 : (b :: bs).getLast? = some d := by simpa using hl
      obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hl2
      rw [mid, show drop 1 (a :: b :: bs) = b :: bs from rfl, hys]
      simp

theorem SP_nil : SP ([] : List Bool) = 0 := by decide
theorem A_ge_one (k : Nat) : 1 ≤ A (k - 1) := by
  have h := A_mono (show 0 ≤ k - 1 from by omega); simpa [A_zero] using h

theorem Alt.append_single' {l : List Bool} (h : Alt l) (a : Bool)
    (hna : l.getLast? ≠ some a) : Alt (l ++ [a]) := by
  induction l using Alt.induct with
  | case1 => exact trivial
  | case2 b =>
      rw [List.singleton_append]
      refine ⟨?_, trivial⟩
      intro hab
      exact hna (by rw [List.getLast?_singleton]; exact congrArg some hab)
  | case3 b c t ih =>
      rw [List.cons_append, alt_cons_iff]
      refine ⟨?_, ?_⟩
      · intro d hd
        rw [List.cons_append, List.head?_cons, Option.some.injEq] at hd
        subst hd
        exact h.1
      · apply ih h.2
        intro hcontra
        apply hna
        rw [List.getLast?_cons_cons]
        exact hcontra

theorem Alt.cons_single' {l : List Bool} (h : Alt l) (a : Bool)
    (hna : l.head? ≠ some a) : Alt (a :: l) := by
  rw [alt_cons_iff]
  exact ⟨fun b hb hab => hna (by rw [hb, congrArg some hab]), h⟩

theorem fib_lt_of_two_le {n : Nat} (h : 2 ≤ n) : F n < F (n+1) := by
  obtain ⟨k, hk⟩ : ∃ k, n = k + 2 := ⟨n-2, by omega⟩
  subst hk
  show F (k+2) < F (k+2+1)
  induction k with
  | zero => decide
  | succ j ih =>
      show F (j+1+2) < F (j+1+2+1)
      have e1 := fib_ss (j+2)
      rw [show j+1+2+1 = j+4 from rfl] at e1 ⊢
      rw [show j+1+2 = j+3 from rfl] at e1 ⊢
      have h2 : 0 < F (j+2) := Nat.fib_pos.mpr (by omega)
      omega

theorem caseA_tight_iff (n : Nat) (hn : 5 ≤ n)
    (h : 4 + 2 * A (n - 4) = A (n - 1)) : n % 2 = 0 := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [hm]; omega
  · exfalso
    have hm2 : 2 ≤ m := by omega
    subst hm
    have e1 : (2*m+1-1 : Nat) = 2*m := by omega
    have e2 : (2*m+1-4 : Nat) = 2*(m-2)+1 := by omega
    rw [e1, e2] at h
    have hA1 : (A (2*m) : Int) = (F (m + 5) : Int) - 4 := A_even_int m
    have hA2 : (A (2*(m-2)+1) : Int) = 2*(F (m+2) : Int) - 4 := by
      have := A_odd_int (m-2); rw [show (m-2)+4 = m+2 from by omega] at this; exact this
    have h' : (A (2*m) : Int) = 4 + 2*(A (2*(m-2)+1) : Int) := by
      have := h; push_cast at this; linarith
    have f1 : (F (m+5) : Int) = 3*(F (m+2):Int) + 2*(F (m+1):Int) := fib_id5 (m)
    have f2 : (F (m+2) : Int) = (F (m+1):Int) + (F m:Int) := by have := fib_ss_int m; simpa using this
    have hfm : (F m : Int) < (F (m+1) : Int) := by
      have := fib_lt_of_two_le (by omega : 2 ≤ m); exact_mod_cast this
    linarith

theorem SP_split (w : List Bool) (c : Bool) : SP w = (Cl w c).card + (Cl w (!c)).card := by
  rw [SP_eq]; cases c <;> simp [Nat.add_comm]

theorem Cl_card_both {w : List Bool} {c : Bool} {m : List Bool}
    (heq : w = c :: (m ++ [c])) : (Cl w c).card = SP m + 2 := by
  subst heq
  have hd : c :: (m ++ [c]) = [] ++ c :: (m ++ c :: ([] : List Bool)) := by simp
  exact Cl_card_decomp hd (by simp) (by simp)

theorem liftB_alt {q : List Bool} {c : Bool} (hq : Alt q) (hhead : q.head? = some (!c))
    (hlast : q.getLast? = some (!c)) : Alt (c :: (q ++ [c])) := by
  rw [alt_cons_iff]
  refine ⟨?_, ?_⟩
  · intro b hb
    rw [List.head?_append, hhead] at hb
    cases c <;> cases b <;> simp_all
  · exact Alt.append_single' hq c (by rw [hlast]; simp)

theorem liftB_cd {q : List Bool} {c : Bool} (hq : CDp q) (hhead : q.head? = some (!c)) :
    CDp (c :: (q ++ [c])) := by
  obtain ⟨h, halt, hne, rfl⟩ := hq
  have hh : h.head? = some (!c) := by
    rw [List.head?_append, List.head?_reverse] at hhead
    rcases hh0 : h.head? with _ | x
    · rw [List.head?_eq_none_iff] at hh0; exact absurd hh0 hne
    · rw [hh0] at hhead; simpa using hhead
  refine ⟨c :: h, ?_, by simp, ?_⟩
  · rw [alt_cons_iff]
    refine ⟨?_, halt⟩
    intro b hb
    cases c <;> cases b <;> simp_all
  · rw [List.cons_append, List.reverse_cons]; simp [List.append_assoc]

theorem caseB_assemble {w inner : List Bool} {c z : Bool} {n : Nat}
    (hw : w = c :: (inner ++ [c])) (hcz : c ≠ z) (hz : z = !c)
    (hinner_head : inner.head? = some z) (hinner_last : inner.getLast? = some z)
    (h : Alt inner ∨ CDp inner) : Alt w ∨ CDp w := by
  rw [hw]
  rcases h with ha | hc
  · exact Or.inl (liftB_alt ha (by rw [hinner_head, hz]) (by rw [hinner_last, hz]))
  · exact Or.inr (liftB_cd hc (by rw [hinner_head, hz]))

theorem getLast?_cons_append_last (iz : List Bool) (z : Bool) :
    (z :: (iz ++ [z])).getLast? = some z := by
  cases iz with
  | nil => rfl
  | cons a t =>
    rw [List.cons_append, List.getLast?_cons_cons]
    rw [show (a :: (t ++ [z])) = ((a :: t) ++ [z]) from rfl, List.getLast?_concat]

theorem getLast?_cons_append' (x a : Bool) (l : List Bool) :
    (x :: (l ++ [a])).getLast? = some a := by
  cases l with
  | nil => rfl
  | cons b t =>
    rw [List.cons_append, List.getLast?_cons_cons]
    rw [show (b :: (t ++ [a])) = ((b :: t) ++ [a]) from rfl, List.getLast?_concat]

theorem bool_ne_not (c : Bool) : c ≠ !c := by cases c <;> simp

theorem not_bool_ne (c : Bool) : (!c) ≠ c := by cases c <;> simp

theorem pre_suf_ne_nil {w pre iz suf inner : List Bool} {c z : Bool} (hz : z = !c)
    (heq : w = c :: (inner ++ [c])) (hd : w = pre ++ z :: (iz ++ z :: suf)) :
    pre ≠ [] ∧ suf ≠ [] := by
  constructor
  · intro h; rw [h] at hd
    rw [heq] at hd
    simp only [List.nil_append] at hd
    exact absurd (List.cons.inj hd).1 (by rw [hz]; cases c <;> simp)
  · intro h; rw [h] at hd
    rw [heq] at hd
    have h1 : (c :: (inner ++ [c])).getLast? = (pre ++ z :: (iz ++ z :: ([] : List Bool))).getLast? := by rw [hd]
    rw [List.getLast?_append_cons] at h1
    rw [getLast?_cons_append_last iz z] at h1
    have h2 : (c :: (inner ++ [c])).getLast? = some c := getLast?_cons_append_last inner c
    rw [h2] at h1
    simp only [Option.some.injEq] at h1
    subst h1
    cases c <;> simp at hz

theorem caseB_structure {w inner : List Bool} {c : Bool} {n : Nat}
    (hw : w.length = n) (hn : 5 ≤ n)
    (heq : w = c :: (inner ++ [c]))
    (hsp : SP w = A (n - 1)) :
    SP inner = A (inner.length - 1) ∧ inner.head? = some (!c) ∧ inner.getLast? = some (!c) := by
  have hinnerlen : inner.length = n - 2 := by
    have hld : w.length = 0 + inner.length + 0 + 2 := length_decomp (w := w) (c := c) (pre := []) (inner := inner) (suf := []) heq
    omega
  have hccard : (Cl w c).card = SP inner + 2 := Cl_card_both heq
  have hsplit := SP_split w c
  have hz2 : 2 ≤ w.count (!c) := by
    by_contra hc
    have hzle : w.count (!c) ≤ 1 := by omega
    have hclz : (Cl w (!c)).card ≤ 1 := Cl_card_le_one hzle
    have hinnerb : SP inner ≤ A (n - 3) := by
      have := main_bound inner; rw [hinnerlen] at this; exact this
    rw [hsplit, hccard] at hsp
    have := A_slack_b1 n (by omega)
    omega
  obtain ⟨pre, iz, suf, hp, hs, hd⟩ := exists_decomp (!c) w hz2
  have hps := pre_suf_ne_nil (z := !c) rfl heq hd
  have hclz : (Cl w (!c)).card = SP iz + 2 := Cl_card_decomp hd hp hs
  have hlen := length_decomp hd
  have hpre1 : 1 ≤ pre.length := by rcases pre with _ | ⟨p, ps⟩ <;> simp_all
  have hsuf1 : 1 ≤ suf.length := by rcases suf with _ | ⟨s, ss⟩ <;> simp_all
  have hinnerb : SP inner ≤ A (n - 3) := by
    have := main_bound inner; rw [hinnerlen] at this; exact this
  have hizb : SP iz ≤ A (iz.length - 1) := main_bound iz
  have hizlen : iz.length ≤ n - 4 := by omega
  have hizb2 : SP iz ≤ A (n - 5) := by
    have : A (iz.length - 1) ≤ A (n - 5) := A_mono (by omega); omega
  rw [hsplit, hccard, hclz] at hsp
  have hbeq := lem_b n hn
  have hinnerA : SP inner = A (n - 3) := by
    by_contra hne; have hlt : SP inner < A (n - 3) := lt_of_le_of_ne hinnerb hne; omega
  have hizA : SP iz = A (n - 5) := by omega
  have hizpos : 1 ≤ iz.length := by
    have h1 : 1 ≤ SP iz := by rw [hizA]; have := A_ge_one (n - 4); omega
    rcases Nat.eq_zero_or_pos iz.length with h0 | h0
    · rw [List.length_eq_zero_iff.mp h0, SP_nil] at h1; omega
    · exact h0
  have hizl4 : iz.length = n - 4 := by
    have hle : A (iz.length - 1) ≤ A (n - 5) := A_mono (by omega)
    have heqA : A (iz.length - 1) = A (n - 5) := le_antisymm hle (by rw [← hizA]; exact hizb)
    have hk : iz.length - 1 = n - 5 := A_strictMono.injective heqA
    omega
  have hprelen : pre.length = 1 := by omega
  have hsufLen : suf.length = 1 := by omega

  have hpre_eq : pre = [c] := by
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hprelen
    subst ha
    have hchead : w.head? = some c := by rw [heq]; rfl
    have hhead : w.head? = some a := by rw [hd]; rfl
    rw [hhead] at hchead
    have : a = c := Option.some.inj hchead
    subst this; rfl
  have hsuf_eq : suf = [c] := by
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hsufLen
    subst ha
    have hclast : w.getLast? = some c := by rw [heq]; exact getLast?_cons_append_last inner c
    have hlast : w.getLast? = some a := by
      rw [hd, List.getLast?_append_cons]
      rw [show ((!c) :: (iz ++ [!c, a])) = (((!c) :: (iz ++ [!c])) ++ [a]) from by simp]
      rw [List.getLast?_concat]
    rw [hlast] at hclast
    have : a = c := Option.some.inj hclast
    subst this; rfl
  rw [hpre_eq, hsuf_eq] at hd
  refine ⟨?_, ?_, ?_⟩
  · rw [hinnerlen, show n - 2 - 1 = n - 3 from by omega]; exact hinnerA
  · have hin : inner = (!c) :: (iz ++ [!c]) := by
      have key : inner ++ [c] = (!c) :: (iz ++ [!c, c]) := by
        have h1 : c :: (inner ++ [c]) = c :: ((!c) :: (iz ++ [!c, c])) := by
          rw [← heq, hd]; simp
        exact (List.cons.inj h1).2
      have key2 : inner ++ [c] = ((!c) :: (iz ++ [!c])) ++ [c] := by
        rw [key]; simp
      exact List.append_cancel_right key2
    rw [hin]; rfl
  · have hin : inner = (!c) :: (iz ++ [!c]) := by
      have key : inner ++ [c] = (!c) :: (iz ++ [!c, c]) := by
        have h1 : c :: (inner ++ [c]) = c :: ((!c) :: (iz ++ [!c, c])) := by
          rw [← heq, hd]; simp
        exact (List.cons.inj h1).2
      have key2 : inner ++ [c] = ((!c) :: (iz ++ [!c])) ++ [c] := by
        rw [key]; simp
      exact List.append_cancel_right key2
    rw [hin]
    exact getLast?_cons_append_last iz (!c)

theorem ic_pos_of_attain {ic : List Bool} {n : Nat} (hspn : SP ic = A (n - 4)) (hn : 5 ≤ n) :
    1 ≤ ic.length := by
  have h1 : 1 ≤ SP ic := by rw [hspn]; have := A_ge_one (n - 3); omega
  rcases Nat.eq_zero_or_pos ic.length with h0 | h0
  · rw [List.length_eq_zero_iff.mp h0, SP_nil] at h1; omega
  · exact h0

theorem caseA_structure {w : List Bool} {c : Bool} {n : Nat}
    (hw : w.length = n) (hn : 5 ≤ n)
    (hh : w.head? = some c) (hl : w.getLast? = some (!c))
    (hsp : SP w = A (n - 1)) :
    n % 2 = 0 ∧ ∃ ic, w = c :: (ic ++ [c, !c]) ∧ ic.length = n - 3 ∧
      SP ic = A (ic.length - 1) ∧ ic.head? = some (!c) := by
  have hc2 : 2 ≤ w.count c := by
    by_contra hlt
    have hle : w.count c ≤ 1 := by omega
    have hclc : (Cl w c).card ≤ 1 := Cl_card_le_one hle
    have hsplit := SP_split w c
    have hz2le : w.count (!c) ≤ 1 ∨ 2 ≤ w.count (!c) := by omega
    rcases hz2le with hz1 | hz2
    · have hclz : (Cl w (!c)).card ≤ 1 := Cl_card_le_one hz1
      rw [hsplit] at hsp
      have := A_slack_b0 n (by omega)
      omega
    · obtain ⟨pz, iz, sz, hpz, hsz, hdz⟩ := exists_decomp (!c) w hz2
      have hzcard : (Cl w (!c)).card = SP iz + 2 := Cl_card_decomp hdz hpz hsz
      have hlenz := length_decomp hdz
      have hprez : pz ≠ [] := pre_ne_nil_of_head_ne hdz (by rw [hh]; intro h; exact (bool_ne_not c) (Option.some.inj h))
      have hprez1 : 1 ≤ pz.length := by rcases pz with _ | ⟨p,ps⟩ <;> simp_all
      have hizl : iz.length ≤ n - 3 := by omega
      have hbiz : SP iz ≤ A (n - 4) := by
        have := main_bound iz; have : A (iz.length - 1) ≤ A (n - 4) := A_mono (by omega); omega
      have hsum : (Cl w c).card + (Cl w (!c)).card = A (n - 1) := by rw [← hsplit]; exact hsp
      rw [hzcard] at hsum
      have hcc : (Cl w c).card ≤ 1 := hclc
      have hslack : 3 + A (n - 4) < A (n - 1) := by
        have h1 := A_slack_b1 n (by omega)
        have h2 : A (n - 4) ≤ A (n - 3) := A_mono (by omega)
        omega
      omega
  obtain ⟨pre, ic, suf, hp, hs, hd⟩ := exists_decomp c w hc2
  have hpre : pre = [] := pre_eq_nil_of_head hd hh hp
  have hsuf : suf ≠ [] := suf_ne_nil_of_last_ne hd (by rw [hl]; intro h; exact (not_bool_ne c) (Option.some.inj h))
  have hz2 : 2 ≤ w.count (!c) := by
    by_contra hlt
    have hzle : w.count (!c) ≤ 1 := by omega
    have hclz : (Cl w (!c)).card ≤ 1 := Cl_card_le_one hzle
    have hccard : (Cl w c).card = SP ic + 2 := Cl_card_decomp hd hp hs
    have hsplit := SP_split w c
    rw [hsplit, hccard] at hsp
    have hlen := length_decomp hd
    have hicb : SP ic ≤ A (ic.length - 1) := main_bound ic
    have : A (ic.length - 1) ≤ A (n - 3) := A_mono (by omega)
    have := A_slack_b1 n (by omega)
    omega
  obtain ⟨prez, iz, sufz, hpz, hsz, hdz⟩ := exists_decomp (!c) w hz2
  have hprez : prez ≠ [] := pre_ne_nil_of_head_ne hdz (by rw [hh]; intro h; exact (bool_ne_not c) (Option.some.inj h))
  have hsufz : sufz = [] := suf_eq_nil_of_last hdz hl hsz
  subst hpre hsufz
  have hccard : (Cl w c).card = SP ic + 2 := Cl_card_decomp hd (by simp) hs
  have hzcard : (Cl w (!c)).card = SP iz + 2 := Cl_card_decomp hdz hpz hsz
  have hsplit := SP_split w c
  rw [hsplit, hccard, hzcard] at hsp
  have hlenc := length_decomp hd
  have hlenz := length_decomp hdz
  simp only [List.length_nil] at hlenc hlenz
  have hprez1 : 1 ≤ prez.length := by rcases prez with _ | ⟨p,ps⟩ <;> simp_all
  have hsuf1 : 1 ≤ suf.length := by rcases suf with _ | ⟨s,ss⟩ <;> simp_all
  have hicl3 : ic.length ≤ n - 3 := by omega
  have hizl3 : iz.length ≤ n - 3 := by omega
  have hicb : SP ic ≤ A (ic.length - 1) := main_bound ic
  have hizb : SP iz ≤ A (iz.length - 1) := main_bound iz
  have hbic : SP ic ≤ A (n - 4) := by
    have : A (ic.length - 1) ≤ A (n - 4) := A_mono (by omega); omega
  have hbiz : SP iz ≤ A (n - 4) := by
    have : A (iz.length - 1) ≤ A (n - 4) := A_mono (by omega); omega
  have hle : 4 + 2 * A (n - 4) ≤ A (n - 1) := by have := lem_c n hn; omega
  have heq : 4 + 2 * A (n - 4) = A (n - 1) := by omega
  have hiceq : A (ic.length - 1) = A (n - 4) := le_antisymm (A_mono (by omega)) (by omega)
  have hizeq : A (iz.length - 1) = A (n - 4) := le_antisymm (A_mono (by omega)) (by omega)
  have hicA : SP ic = A (n - 4) := by omega
  have hicpos : 1 ≤ ic.length := ic_pos_of_attain hicA hn
  have hicl : ic.length = n - 3 := by
    have := A_strictMono.injective hiceq; omega
  have hsufLen : suf.length = 1 := by omega
  have hsufeq : suf = [!c] := by
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hsufLen
    subst ha
    rw [hd, List.nil_append] at hl
    rw [show (c :: (ic ++ c :: [a])) = (c :: (ic ++ [c])) ++ [a] from by simp] at hl
    rw [List.getLast?_concat] at hl
    have : a = !c := Option.some.inj hl
    subst this; rfl
  have hneven : n % 2 = 0 := caseA_tight_iff n hn heq
  refine ⟨hneven, ic, ?_, hicl, ?_, ?_⟩
  · rw [hd, hsufeq]; simp
  · rw [hicl]; omega
  ·
    have hizA : SP iz = A (n - 4) := by omega
    have hizpos : 1 ≤ iz.length := ic_pos_of_attain hizA hn
    have hizl : iz.length = n - 3 := by
      have := A_strictMono.injective hizeq
      omega
    have hprezLen : prez.length = 1 := by omega
    have hprezEq : prez = [c] := by
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hprezLen
      subst ha
      have hwhead : w.head? = some a := by rw [hdz]; rfl
      rw [hh] at hwhead
      have hca : c = a := Option.some.inj hwhead
      subst hca; rfl

    have hdrop1 : (c :: (ic ++ [c, !c])).drop 1 = ic ++ [c, !c] := rfl
    have hdrop2 : (prez ++ (!c) :: (iz ++ [!c])).drop 1 = (!c) :: (iz ++ [!c]) := by
      rw [hprezEq]; simp
    have heqdrop : ic ++ [c, !c] = (!c) :: (iz ++ [!c]) := by
      have hwa : c :: (ic ++ [c, !c]) = w := by rw [hd]; simp [hsufeq]
      have hboth : c :: (ic ++ [c, !c]) = prez ++ (!c) :: (iz ++ [!c]) := hwa.trans hdz
      have := congrArg (fun l => l.drop 1) hboth
      rw [show (prez ++ (!c) :: (iz ++ [!c])) = (prez ++ [!c]) ++ (iz ++ [!c]) from by simp] at this
      rw [hprezEq] at this
      simpa using this

    have hhead : (ic ++ [c, !c]).head? = some (!c) := by rw [heqdrop]; rfl
    rcases ic with _ | ⟨x, xt⟩
    · simp at hhead
    · rw [List.cons_append, List.head?_cons] at hhead
      exact hhead

theorem CDp_odd_false {w : List Bool} (h : w.length % 2 = 1) : ¬ CDp w := by
  intro hcd
  obtain ⟨c, m, hm, heq⟩ := (CDp_iff_exists w).mp hcd
  rw [heq] at h
  rw [cdWord, List.length_append, List.length_reverse, altOf_length] at h
  omega

theorem caseB_concl {w inner : List Bool} {c : Bool} {n : Nat}
    (hw : w.length = n) (hn : 5 ≤ n) (heq : w = c :: (inner ++ [c]))
    (hsp : SP w = A (n - 1))
    (ih : ∀ v : List Bool, v.length < n → SP v = A (v.length - 1) → Alt v ∨ CDp v) :
    Alt w ∨ CDp w := by
  obtain ⟨hinnerA, hhead, hlast⟩ := caseB_structure hw hn heq hsp
  have hinnerlt : inner.length < n := by
    have hld : inner.length = n - 2 := by
      have h := length_decomp (w := w) (c := c) (pre := []) (inner := inner) (suf := []) heq
      simp only [List.length_nil] at h; omega
    omega
  exact caseB_assemble (n := n) heq (by cases c <;> simp) (by cases c <;> simp) hhead hlast
    (ih inner hinnerlt hinnerA)

theorem liftA_alt {ic : List Bool} {c : Bool} (hic : Alt ic) (hne : ic ≠ [])
    (hh : ic.head? = some (!c)) (hodd : ic.length % 2 = 1) :
    Alt (c :: (ic ++ [c, !c])) := by
  have hlast : ic.getLast? = some (!c) := by
    have h := Alt.head?_eq_getLast?_odd hic hne hodd
    rw [hh] at h; exact h
  have hne_c : ic.getLast? ≠ some c := by rw [hlast]; intro h; exact not_bool_ne c (Option.some.inj h)
  have hne_nc : (ic ++ [c]).getLast? ≠ some (!c) := by
    rw [List.getLast?_concat]; intro h; exact bool_ne_not c (Option.some.inj h)
  have hheadc : (ic ++ [c] ++ [!c]).head? ≠ some c := by
    rw [List.append_assoc, List.head?_append, hh]; intro h; exact not_bool_ne c (Option.some.inj h)
  rw [show c :: (ic ++ [c, !c]) = c :: (ic ++ [c] ++ [!c]) from by simp]
  exact Alt.cons_single' (Alt.append_single' (Alt.append_single' hic c hne_c) (!c) hne_nc) c hheadc

theorem caseA_concl {w : List Bool} {c : Bool} {n : Nat}
    (hw : w.length = n) (hn : 5 ≤ n)
    (hh : w.head? = some c) (hl : w.getLast? = some (!c))
    (hsp : SP w = A (n - 1))
    (ih : ∀ v : List Bool, v.length < n → SP v = A (v.length - 1) → Alt v ∨ CDp v) :
    Alt w ∨ CDp w := by
  obtain ⟨hneven, ic, heqw, hiclen, hicA, hichead⟩ := caseA_structure hw hn hh hl hsp
  have hiclt : ic.length < n := by omega
  have hicodd : ic.length % 2 = 1 := by omega
  rcases ih ic hiclt hicA with hicAlt | hicCD
  · rw [heqw]; exact Or.inl (liftA_alt hicAlt (by rintro rfl; simp at hichead) hichead hicodd)
  · exact absurd hicCD (CDp_odd_false hicodd)

theorem attain_base : ∀ (w : List Bool), w.length ≤ 4 → SP w = A (w.length - 1) → Alt w ∨ CDp w := by
  intro w hlen hsp
  match w, hlen, hsp with
  | [], hlen, hsp => exact absurd hsp (by decide)
  | [_], _, _ => exact Or.inl trivial
  | [a, b], _, hsp =>
      cases a <;> cases b
      · exact Or.inr ⟨[false], trivial, by simp, by decide⟩
      · exact Or.inl ⟨by decide, trivial⟩
      · exact Or.inl ⟨by decide, trivial⟩
      · exact Or.inr ⟨[true], trivial, by simp, by decide⟩
  | [a, b, c], _, hsp =>
      cases a <;> cases b <;> cases c
      · exact absurd hsp (by decide)
      · exact absurd hsp (by decide)
      · exact Or.inl ⟨by decide, ⟨by decide, trivial⟩⟩
      · exact absurd hsp (by decide)
      · exact absurd hsp (by decide)
      · exact Or.inl ⟨by decide, ⟨by decide, trivial⟩⟩
      · exact absurd hsp (by decide)
      · exact absurd hsp (by decide)
  | [a, b, c, d], _, hsp =>
      cases a <;> cases b <;> cases c <;> cases d
      · exact absurd hsp (by decide)
      · exact absurd hsp (by decide)
      · exact absurd hsp (by decide)
      · exact absurd hsp (by decide)
      · exact absurd hsp (by decide)
      · exact Or.inl ⟨by decide, ⟨by decide, ⟨by decide, trivial⟩⟩⟩
      · exact Or.inr ⟨[false,true], ⟨by decide, trivial⟩, by simp, by decide⟩
      · exact absurd hsp (by decide)
      · exact absurd hsp (by decide)
      · exact Or.inr ⟨[true,false], ⟨by decide, trivial⟩, by simp, by decide⟩
      · exact Or.inl ⟨by decide, ⟨by decide, ⟨by decide, trivial⟩⟩⟩
      · exact absurd hsp (by decide)
      · exact absurd hsp (by decide)
      · exact absurd hsp (by decide)
      · exact absurd hsp (by decide)
      · exact absurd hsp (by decide)
  | _ :: _ :: _ :: _ :: _ :: _, hlen, _ => simp only [List.length_cons] at hlen; omega

theorem attain_imp : ∀ (w : List Bool), SP w = A (w.length - 1) → Alt w ∨ CDp w := by
  suffices H : ∀ n, ∀ w : List Bool, w.length = n → SP w = A (n - 1) → Alt w ∨ CDp w from
    fun w hw => H w.length w rfl hw
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw hsp
    rcases Nat.lt_or_ge n 5 with hlt | hge
    · rw [← hw] at hsp
      exact attain_base w (by omega) hsp
    ·
      have hwne : w ≠ [] := by intro h; rw [h] at hw; simp at hw; omega
      obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hwne
      have htne : t ≠ [] := by intro h; rw [h] at hw; simp at hw; omega
      simp only [List.length_cons] at hw
      have hhead : (a :: t).head? = some a := rfl
      have hlastE : (a :: t).getLast? = some (t.getLast htne) := by
        rw [getLast?_cons_of_ne_nil a htne, List.getLast?_eq_getLast_of_ne_nil htne]
      rcases a with _ | _ <;> rcases hb : t.getLast htne with _ | _ <;> simp only [hb] at hlastE
      ·
        have heq : (false :: t) = false :: (mid (false :: t) ++ [false]) :=
          eq_cons_mid_append hhead hlastE (by simp only [List.length_cons] at *; omega)
        exact caseB_concl (n := n) (by simp only [List.length_cons] at *; omega) hge heq hsp
          (fun v hv hsv => ih v.length (by omega) v rfl hsv)
      ·
        exact caseA_concl (n := n) (by simp only [List.length_cons] at *; omega) hge hhead hlastE hsp
          (fun v hv hsv => ih v.length (by omega) v rfl hsv)
      ·
        exact caseA_concl (n := n) (by simp only [List.length_cons] at *; omega) hge hhead hlastE hsp
          (fun v hv hsv => ih v.length (by omega) v rfl hsv)
      ·
        have heq : (true :: t) = true :: (mid (true :: t) ++ [true]) :=
          eq_cons_mid_append hhead hlastE (by simp only [List.length_cons] at *; omega)
        exact caseB_concl (n := n) (by simp only [List.length_cons] at *; omega) hge heq hsp
          (fun v hv hsv => ih v.length (by omega) v rfl hsv)

theorem attain_iff (w : List Bool) (hne : w ≠ []) : SP w = A (w.length - 1) ↔ Alt w ∨ CDp w := by
  constructor
  · intro h; exact attain_imp w h
  · intro h; exact attain_of_alt_or_cd w hne h

/-! ## Enumeration completeness -/

theorem wordOf_succ (n c : Nat) :
    wordOf (n + 1) c = ((c % 2 == 1) :: wordOf n (c / 2)) := by
  apply List.ext_getElem?
  intro i
  match i with
  | 0 =>
      rw [List.getElem?_cons_zero, wordOf_getElem?]
      simp [show 0 < n + 1 by omega]
  | (j + 1) =>
      rw [List.getElem?_cons_succ, wordOf_getElem?, wordOf_getElem?]
      have hdiv : c / 2 ^ (j + 1) = (c / 2) / 2 ^ j := by
        rw [pow_succ', Nat.div_div_eq_div_mul]
      rw [hdiv]
      by_cases h : j < n
      · have h1 : j + 1 < n + 1 := by omega
        simp [h, h1]
      · have h1 : ¬ j + 1 < n + 1 := by omega
        simp [h, h1]

theorem mem_allWords_of_length {w : List Bool} : ∀ {n : Nat}, w.length = n → w ∈ allWords n := by
  intro n
  induction n generalizing w with
  | zero =>
      intro h
      have hw : w = [] := List.eq_nil_of_length_eq_zero h
      subst hw
      simp [allWords, wordOf]
  | succ n ih =>
      intro h
      cases w with
      | nil => simp at h
      | cons b rst =>
          have hrst : rst.length = n := by simpa using h
          have hmem : rst ∈ allWords n := ih hrst
          simp only [allWords, List.mem_map, List.mem_range] at hmem ⊢
          obtain ⟨c', hc'lt, hc'eq⟩ := hmem
          refine ⟨2 * c' + (if b then 1 else 0), ?_, ?_⟩
          · rw [pow_succ]
            have hb : (if b then (1 : Nat) else 0) < 2 := by cases b <;> simp
            omega
          · rw [wordOf_succ]
            have hbit : ((2 * c' + (if b then 1 else 0)) % 2 == 1) = b := by
              cases b with
              | false =>
                  have hz : (2 * c' + (if false then (1 : Nat) else 0)) % 2 = 0 := by
                    simp only [Bool.false_eq_true, if_false, add_zero]
                    omega
                  rw [hz]; simp
              | true =>
                  have ho : (2 * c' + (if true then (1 : Nat) else 0)) % 2 = 1 := by
                    simp only [if_true]
                    omega
                  rw [ho]; simp
            have hhalf : (2 * c' + (if b then 1 else 0)) / 2 = c' := by
              cases b <;> simp only [Bool.false_eq_true, if_false, if_true, add_zero] <;> omega
            rw [hbit, hhalf, hc'eq]

theorem mem_allWords_iff {w : List Bool} {n : Nat} :
    w ∈ allWords n ↔ w.length = n :=
  ⟨fun h => length_of_mem_allWords h, fun h => mem_allWords_of_length h⟩

end PalindromicSubsequences
