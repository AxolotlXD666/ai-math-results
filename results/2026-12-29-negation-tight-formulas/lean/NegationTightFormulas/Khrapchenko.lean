module

public import NegationTightFormulas.Hypercube
public import NegationTightFormulas.Formulas

@[expose] public section

/-!
# Pure-`Nat` Khrapchenko Lower Bound for Monotone Threshold Formulas

Proves `r * (n - r + 1) ≤ monoFormulaSize (threshold n r)` for all `1 ≤ r ≤ n`
using direct structural induction on monotone formulas and pure `Nat` arithmetic
(zero rationals, zero real square roots, zero binomial coefficients!).
-/

namespace NegationTightFormulas

/-- Monotone `r`-threshold function `T_r^n(x) = [weight x ≥ r]`. -/
def threshold (n r : Nat) (x : Vert n) : Bool :=
  decide (r ≤ weight x)

theorem isMonotone_threshold (n r : Nat) : IsMonotone (threshold n r) := by
  intro u v hble hu
  simp only [threshold, decide_eq_true_eq] at hu ⊢
  exact Nat.le_trans hu (weight_mono hble)

/-- Critical covering edges between `A` (1-inputs) and `B` (0-inputs): count of `(x, y) ∈ A × B` with `Cover y x`. -/
def critEdges {n : Nat} (A B : List (Vert n)) : Nat :=
  (A.map (fun x => (B.filter (fun y => decide (Cover y x))).length)).sum

theorem filter_length_eq_sum_ite {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length = (l.map (fun x => if p x then 1 else 0)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hpa : p a <;> simp [List.filter, hpa, ih] <;> omega

theorem sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem critEdges_swap {n : Nat} (A B : List (Vert n)) :
    critEdges A B = (B.map (fun y => (A.filter (fun x => decide (Cover y x))).length)).sum := by
  unfold critEdges
  induction A with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction B with
    | nil => rfl
    | cons b t ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_nil, List.length_nil, Nat.zero_add]
      exact ih
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [filter_length_eq_sum_ite (fun y => decide (Cover y a)) B]
    rw [← sum_map_add B]
    congr 1
    apply List.map_congr_left
    intro y _
    cases h : decide (Cover y a) <;> simp [List.filter, h] <;> omega

theorem critEdges_partition_left {n : Nat} (p : Vert n → Bool) (A B : List (Vert n)) :
    critEdges A B = critEdges (A.filter p) B + critEdges (A.filter (fun x => !p x)) B := by
  unfold critEdges
  induction A with
  | nil => simp
  | cons a t ih =>
    cases hpa : p a <;> simp [List.filter, hpa, ih] <;> omega

theorem critEdges_partition_right {n : Nat} (p : Vert n → Bool) (A B : List (Vert n)) :
    critEdges A B = critEdges A (B.filter p) + critEdges A (B.filter (fun y => !p y)) := by
  rw [critEdges_swap A B, critEdges_swap A (B.filter p), critEdges_swap A (B.filter (fun y => !p y))]
  induction B with
  | nil => simp
  | cons b t ih =>
    cases hpb : p b <;> simp [List.filter, hpb, ih] <;> omega

/-- Pure-`Nat` Cauchy–Schwarz merge step for Khrapchenko induction:
    `e1^2 ≤ s1*a1*b` and `e2^2 ≤ s2*a2*b` imply `(e1 + e2)^2 ≤ (s1 + s2)*(a1 + a2)*b`. -/
theorem nat_khrapchenko_merge {e1 e2 s1 s2 a1 a2 b : Nat}
    (h1 : e1 * e1 ≤ s1 * a1 * b) (h2 : e2 * e2 ≤ s2 * a2 * b) :
    (e1 + e2) * (e1 + e2) ≤ (s1 + s2) * (a1 + a2) * b := by
  -- Goal: e1^2 + 2*e1*e2 + e2^2 ≤ s1*a1*b + s2*a2*b + (s1*a2*b + s2*a1*b)
  -- Suffices: 2*e1*e2 ≤ s1*a2*b + s2*a1*b, which follows from comparing squares!
  have hsq : (2 * e1 * e2) * (2 * e1 * e2) ≤ (s1 * a2 * b + s2 * a1 * b) * (s1 * a2 * b + s2 * a1 * b) := by
    have hmul : (e1 * e1) * (e2 * e2) ≤ (s1 * a1 * b) * (s2 * a2 * b) :=
      Nat.mul_le_mul h1 h2
    have h4 : (2 * e1 * e2) * (2 * e1 * e2) = 4 * ((e1 * e1) * (e2 * e2)) := by
      have : ∀ x y : Nat, (2 * x * y) * (2 * x * y) = 4 * ((x * x) * (y * y)) := by
        intro x y
        calc (2 * x * y) * (2 * x * y)
            = 2 * (x * (y * (2 * (x * y)))) := by simp [Nat.mul_assoc]
          _ = 4 * ((x * x) * (y * y)) := by
              rw [Nat.mul_left_comm y 2 (x * y), Nat.mul_left_comm x 2 _]
              simp only [← Nat.mul_assoc]
              have h22 : 2 * 2 = 4 := rfl
              rw [h22]
              simp only [Nat.mul_assoc, Nat.mul_left_comm]
      exact this e1 e2
    -- Compare 4 * (s1*a1*b)*(s2*a2*b) = 4 * X * Y ≤ (X + Y)^2 for X = s1*a2*b, Y = s2*a1*b!
    have h4xy : ∀ x y : Nat, 4 * (x * y) ≤ (x + y) * (x + y) := by
      intro x y
      by_cases hxy : x ≤ y
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
        have hcomm : d * x = x * d := Nat.mul_comm d x
        have hexp : (x + (x + d)) * (x + (x + d)) = 4 * (x * (x + d)) + d * d := by
          simp only [Nat.add_mul, Nat.mul_add]
          omega
        omega
      · have hyx : y ≤ x := by omega
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hyx
        have hcomm : d * y = y * d := Nat.mul_comm d y
        have hexp : ((y + d) + y) * ((y + d) + y) = 4 * ((y + d) * y) + d * d := by
          simp only [Nat.add_mul, Nat.mul_add]
          omega
        omega
    have hrearr : (s1 * a1 * b) * (s2 * a2 * b) = (s1 * a2 * b) * (s2 * a1 * b) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    calc (2 * e1 * e2) * (2 * e1 * e2)
        = 4 * ((e1 * e1) * (e2 * e2)) := h4
      _ ≤ 4 * ((s1 * a1 * b) * (s2 * a2 * b)) := Nat.mul_le_mul_left 4 hmul
      _ = 4 * ((s1 * a2 * b) * (s2 * a1 * b)) := by rw [hrearr]
      _ ≤ (s1 * a2 * b + s2 * a1 * b) * (s1 * a2 * b + s2 * a1 * b) := h4xy _ _
  have hcross : 2 * e1 * e2 ≤ s1 * a2 * b + s2 * a1 * b := by
    apply Classical.byContradiction
    intro hgt
    have hlt : s1 * a2 * b + s2 * a1 * b < 2 * e1 * e2 := by omega
    have hsq_lt : (s1 * a2 * b + s2 * a1 * b) * (s1 * a2 * b + s2 * a1 * b) <
                  (2 * e1 * e2) * (2 * e1 * e2) :=
      Nat.mul_lt_mul_of_lt_of_lt hlt hlt
    omega
  have hlhs : (e1 + e2) * (e1 + e2) = e1 * e1 + 2 * e1 * e2 + e2 * e2 := by
    simp only [Nat.add_mul, Nat.mul_add]
    have hcomm : e2 * e1 = e1 * e2 := Nat.mul_comm e2 e1
    have h2 : 2 * e1 * e2 = e1 * e2 + e1 * e2 := by
      rw [Nat.two_mul, Nat.add_mul]
    omega
  have hrhs : (s1 + s2) * (a1 + a2) * b = s1 * a1 * b + s2 * a2 * b + (s1 * a2 * b + s2 * a1 * b) := by
    simp only [Nat.add_mul, Nat.mul_add]
    omega
  omega

/-- Helper: a nodup list whose elements are all equal has length at most 1. -/
theorem nodup_length_le_one_of_eq {α : Type} {l : List α} (hnd : l.Nodup)
    (heq : ∀ x ∈ l, ∀ y ∈ l, x = y) : l.length ≤ 1 := by
  cases l with
  | nil => simp
  | cons a t =>
    cases t with
    | nil => simp
    | cons b t' =>
      rw [List.nodup_cons] at hnd
      have hab : a = b := heq a (List.mem_cons_self ..) b (List.mem_cons_of_mem a (List.mem_cons_self ..))
      subst hab
      exact absurd (List.mem_cons_self ..) hnd.1

/-- Helper: sum of a list of numbers each `≤ 1` is `≤ list.length`. -/
theorem sum_map_le_length {α : Type} (l : List α) (g : α → Nat) (h : ∀ x ∈ l, g x ≤ 1) :
    (l.map g).sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

/-- **Khrapchenko's Theorem for Monotone Formulas (Pure `Nat` Structural Induction)**:
    For every negation-free formula `F` and duplicate-free `A ⊆ F⁻¹(1)`, `B ⊆ F⁻¹(0)`,
      `critEdges(A, B)^2 ≤ L(F) * |A| * |B|`. -/
theorem khrapchenko_mono_formula {n : Nat} (F : Formula n) (hneg : F.negCount = 0) :
    ∀ (A B : List (Vert n)), A.Nodup → B.Nodup →
      (∀ x ∈ A, F.eval x = true) → (∀ y ∈ B, F.eval y = false) →
      critEdges A B * critEdges A B ≤ F.leafSize * A.length * B.length := by
  induction F with
  | const b =>
    intro A B _ _ hA hB
    cases b
    · have hAnil : A = [] := by
        cases A with
        | nil => rfl
        | cons a _ => have := hA a (List.mem_cons_self ..); simp [Formula.eval] at this
      subst hAnil; simp [critEdges]
    · have hBnil : B = [] := by
        cases B with
        | nil => rfl
        | cons a _ => have := hB a (List.mem_cons_self ..); simp [Formula.eval] at this
      subst hBnil; rw [critEdges_swap]; simp
  | var i =>
    intro A B hndA hndB hA hB
    simp only [Formula.leafSize, Nat.one_mul]
    -- Show critEdges A B ≤ A.length AND critEdges A B ≤ B.length!
    have hleA : critEdges A B ≤ A.length := by
      unfold critEdges
      apply sum_map_le_length A
      intro x hx
      apply nodup_length_le_one_of_eq (hndB.filter _)
      intro y1 hy1 y2 hy2
      rcases List.mem_filter.mp hy1 with ⟨hy1B, hc1⟩
      rcases List.mem_filter.mp hy2 with ⟨hy2B, hc2⟩
      have hcov1 : Cover y1 x := of_decide_eq_true hc1
      have hcov2 : Cover y2 x := of_decide_eq_true hc2
      have hxi : x i = true := hA x hx
      have hy1i : y1 i = false := hB y1 hy1B
      have hy2i : y2 i = false := hB y2 hy2B
      rcases hcov1 with ⟨j1, _, hx1⟩
      rcases hcov2 with ⟨j2, _, hx2⟩
      have hj1 : j1 = i := by
        apply Classical.byContradiction
        intro hne
        have := congrFun hx1 i
        simp [setBit, hxi, hy1i, Ne.symm hne] at this
      have hj2 : j2 = i := by
        apply Classical.byContradiction
        intro hne
        have := congrFun hx2 i
        simp [setBit, hxi, hy2i, Ne.symm hne] at this
      subst j1; subst j2
      funext k
      by_cases hki : k = i
      · subst hki; rw [hy1i, hy2i]
      · have e1 := congrFun hx1 k
        have e2 := congrFun hx2 k
        simp [setBit, hki] at e1 e2
        rw [← e1, ← e2]
    have hleB : critEdges A B ≤ B.length := by
      rw [critEdges_swap]
      apply sum_map_le_length B
      intro y hy
      apply nodup_length_le_one_of_eq (hndA.filter _)
      intro x1 hx1 x2 hx2
      rcases List.mem_filter.mp hx1 with ⟨hx1A, hc1⟩
      rcases List.mem_filter.mp hx2 with ⟨hx2A, hc2⟩
      have hcov1 : Cover y x1 := of_decide_eq_true hc1
      have hcov2 : Cover y x2 := of_decide_eq_true hc2
      have hyi : y i = false := hB y hy
      have hx1i : x1 i = true := hA x1 hx1A
      have hx2i : x2 i = true := hA x2 hx2A
      rcases hcov1 with ⟨j1, _, hx1eq⟩
      rcases hcov2 with ⟨j2, _, hx2eq⟩
      have hj1 : j1 = i := by
        apply Classical.byContradiction
        intro hne
        have := congrFun hx1eq i
        simp [setBit, hx1i, hyi, Ne.symm hne] at this
      have hj2 : j2 = i := by
        apply Classical.byContradiction
        intro hne
        have := congrFun hx2eq i
        simp [setBit, hx2i, hyi, Ne.symm hne] at this
      subst hj1; subst hj2
      rw [hx1eq, hx2eq]
    exact Nat.mul_le_mul hleA hleB
  | or l r ihl ihr =>
    simp only [Formula.negCount] at hneg
    intro A B hndA hndB hA hB
    let A1 := A.filter l.eval
    let A2 := A.filter (fun x => !l.eval x)
    have h1 := ihl (by omega) A1 B (hndA.filter _) hndB
      (fun x hx => (List.mem_filter.mp hx).2)
      (fun y hy => by have := hB y hy; simp only [Formula.eval, Bool.or_eq_false_iff] at this; exact this.1)
    have h2 := ihr (by omega) A2 B (hndA.filter _) hndB
      (fun x hx => by
        rcases List.mem_filter.mp hx with ⟨hxA, hnl⟩
        have hor := hA x hxA
        simp only [Formula.eval, Bool.or_eq_true] at hor
        simp only [Bool.not_eq_true'] at hnl
        rcases hor with hl | hr
        · rw [hnl] at hl; contradiction
        · exact hr)
      (fun y hy => by have := hB y hy; simp only [Formula.eval, Bool.or_eq_false_iff] at this; exact this.2)
    have hE := critEdges_partition_left l.eval A B
    have hAlen : A1.length + A2.length = A.length := filter_length_add_not l.eval A
    rw [hE, ← hAlen]
    exact nat_khrapchenko_merge h1 h2
  | and l r ihl ihr =>
    simp only [Formula.negCount] at hneg
    intro A B hndA hndB hA hB
    let B1 := B.filter (fun y => !l.eval y)
    let B2 := B.filter l.eval
    have h1 := ihl (by omega) A B1 hndA (hndB.filter _)
      (fun x hx => by have := hA x hx; simp only [Formula.eval, Bool.and_eq_true] at this; exact this.1)
      (fun y hy => by have := (List.mem_filter.mp hy).2; simpa using this)
    have h2 := ihr (by omega) A B2 hndA (hndB.filter _)
      (fun x hx => by have := hA x hx; simp only [Formula.eval, Bool.and_eq_true] at this; exact this.2)
      (fun y hy => by
        rcases List.mem_filter.mp hy with ⟨hyB, hly⟩
        have hand := hB y hyB
        simp only [Formula.eval, Bool.and_eq_false_iff] at hand
        rcases hand with hl | hr
        · rw [hly] at hl; contradiction
        · exact hr)
    have hE := critEdges_partition_right (fun y => !l.eval y) A B
    have hB2eq : B.filter (fun y => !(!l.eval y)) = B2 := by
      apply List.filter_congr; intro y _; simp
    rw [hB2eq] at hE
    have hBlen : B1.length + B2.length = B.length := by
      have h := filter_length_add_not (fun y => !l.eval y) B
      rwa [hB2eq] at h
    have h1' : critEdges A B1 * critEdges A B1 ≤ l.leafSize * B1.length * A.length := by
      have hc : l.leafSize * A.length * B1.length = l.leafSize * B1.length * A.length := by
        rw [Nat.mul_assoc, Nat.mul_comm A.length B1.length, ← Nat.mul_assoc]
      exact hc ▸ h1
    have h2' : critEdges A B2 * critEdges A B2 ≤ r.leafSize * B2.length * A.length := by
      have hc : r.leafSize * A.length * B2.length = r.leafSize * B2.length * A.length := by
        rw [Nat.mul_assoc, Nat.mul_comm A.length B2.length, ← Nat.mul_assoc]
      exact hc ▸ h2
    have hm := nat_khrapchenko_merge h1' h2'
    rw [← hE, hBlen] at hm
    have hc : (l.leafSize + r.leafSize) * B.length * A.length = (Formula.and l r).leafSize * A.length * B.length := by
      simp only [Formula.leafSize, Nat.mul_assoc, Nat.mul_comm B.length A.length]
    exact hc ▸ hm
  | not g _ => simp [Formula.negCount] at hneg

/-- Helper: if `g` is an injective surjection from nodup `l1` onto nodup `l2`, then `l1.length = l2.length`. -/
theorem length_eq_of_inj_surj {α β : Type} {l1 : List α} {l2 : List β}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (g : α → β)
    (hmem : ∀ a ∈ l1, g a ∈ l2)
    (hinj : ∀ a ∈ l1, ∀ b ∈ l1, g a = g b → a = b)
    (hsurj : ∀ b ∈ l2, ∃ a ∈ l1, g a = b) :
    l1.length = l2.length := by
  have hlen_sub : ∀ {L1 L2 : List β}, L1.Nodup → (∀ z ∈ L1, z ∈ L2) → L1.length ≤ L2.length := by
    intro L1
    induction L1 with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a t ih =>
      intro L2 hnd1 hsub1
      rw [List.nodup_cons] at hnd1
      have ha2 : a ∈ L2 := hsub1 a (List.mem_cons_self ..)
      rcases List.append_of_mem ha2 with ⟨L2a, L2b, rfl⟩
      have ht_sub : ∀ z ∈ t, z ∈ L2a ++ L2b := by
        intro z hz
        have hz2 := hsub1 z (List.mem_cons_of_mem a hz)
        simp only [List.mem_append, List.mem_cons] at hz2 ⊢
        rcases hz2 with hza | rfl | hzb
        · exact Or.inl hza
        · exact absurd hz hnd1.1
        · exact Or.inr hzb
      have := ih hnd1.2 ht_sub
      simp only [List.length_append, List.length_cons] at this ⊢
      omega
  have hndm : (l1.map g).Nodup := by
    clear hmem hsurj h2
    induction l1 with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons]
      rw [List.nodup_cons] at h1 ⊢
      refine ⟨?_, ih h1.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
      intro hm
      rw [List.mem_map] at hm
      rcases hm with ⟨b, hb, hgab⟩
      have := hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hgab
      subst this
      exact h1.1 hb
  have hle1 : (l1.map g).length ≤ l2.length :=
    hlen_sub hndm (fun z hz => by rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩; exact hmem a ha)
  have hle2 : l2.length ≤ (l1.map g).length :=
    hlen_sub h2 (fun z hz => by rcases hsurj z hz with ⟨a, ha, rfl⟩; exact List.mem_map.mpr ⟨a, ha, rfl⟩)
  simp only [List.length_map] at hle1 hle2
  omega

/-- Helper: sum of a constant `c` over a list `l` equals `c * l.length`. -/
theorem sum_map_const {α : Type} (l : List α) (g : α → Nat) (c : Nat) (h : ∀ x ∈ l, g x = c) :
    (l.map g).sum = c * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]
    rw [Nat.mul_succ, Nat.add_comm]

/-- Explicit vertex of exact Hamming weight `r` (`r ≤ n`): first `r` bits `true`, rest `false`. -/
def prefixVert (n r : Nat) : Vert n :=
  fun i => decide (i.val < r)

theorem weight_prefixVert (n r : Nat) (hr : r ≤ n) : weight (prefixVert n r) = r := by
  unfold weight prefixVert
  induction n with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0; rfl
  | succ n ih =>
    simp only [allFins, List.filter_append, List.length_append, List.filter_map]
    by_cases hrn : r ≤ n
    · have hf_last : ([(Fin.last n)].filter (fun i : Fin (n + 1) => decide (i.val < r))).length = 0 := by
        have hlt : ¬ (n < r) := by omega
        simp [List.filter, Fin.last, hlt]
      have hcomp : ((allFins n).filter (fun i : Fin n => decide (i.castSucc.val < r))).length = r := by
        simpa [Fin.castSucc] using ih hrn
      simp only [List.length_map, hf_last, Nat.add_zero]
      exact hcomp
    · have hreq : r = n + 1 := by omega
      subst hreq
      have hall : ∀ x : Fin (n + 1), decide (x.val < n + 1) = true := fun x => decide_eq_true x.isLt
      have h1 := (filter_length_eq_length_iff (fun i : Fin (n + 1) => decide (i.val < n + 1)) (allFins (n + 1))).mpr
        (fun x _ => hall x)
      rw [length_allFins (n + 1)] at h1
      simpa [allFins, List.filter_append, List.length_append, List.filter_map] using h1

/-- **Theorem (Khrapchenko Lower Bound for Monotone Threshold Formulas)**:
    For every `1 ≤ r ≤ n`, `r * (n - r + 1) ≤ L_m(T_r^n)`. -/
theorem khrapchenko_threshold_mono (n r : Nat) (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    r * (n - r + 1) ≤ monoFormulaSize (threshold n r) := by
  rcases exists_opt_mono_formula (isMonotone_threshold n r) with ⟨F, hev, hneg, hsz⟩
  rw [← hsz]
  let A := (allVerts n).filter (fun x => decide (weight x = r))
  let B := (allVerts n).filter (fun y => decide (weight y = r - 1))
  have hndA : A.Nodup := (nodup_allVerts n).filter _
  have hndB : B.Nodup := (nodup_allVerts n).filter _
  have hA : ∀ x ∈ A, F.eval x = true := by
    intro x hx
    rw [hev]
    have hwx : weight x = r := of_decide_eq_true (List.mem_filter.mp hx).2
    simp [threshold, hwx]
  have hB : ∀ y ∈ B, F.eval y = false := by
    intro y hy
    rw [hev]
    have hwy : weight y = r - 1 := of_decide_eq_true (List.mem_filter.mp hy).2
    simp only [threshold, decide_eq_false_iff_not]
    omega
  have hkhrap := khrapchenko_mono_formula F hneg A B hndA hndB hA hB
  -- Double count 1: critEdges A B = r * A.length
  have hE1 : critEdges A B = r * A.length := by
    unfold critEdges
    apply sum_map_const A _ r
    intro x hx
    have hwx : weight x = r := of_decide_eq_true (List.mem_filter.mp hx).2
    symm
    rw [← hwx]
    unfold weight
    apply length_eq_of_inj_surj ((nodup_allFins n).filter _) (hndB.filter _) (fun i => setBit x i false)
    · intro i hi
      have hxi : x i = true := (List.mem_filter.mp hi).2
      have hw : weight (setBit x i false) = r - 1 := by
        have := weight_setBit_false x i hxi; omega
      have hcov : Cover (setBit x i false) x := ⟨i, by simp, by
        funext k; by_cases hki : k = i
        · subst hki; simp [hxi]
        · simp [setBit, hki]⟩
      refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem_allVerts _, decide_eq_true hw⟩, decide_eq_true hcov⟩
    · intro i hi j hj heq
      have hxi : x i = true := (List.mem_filter.mp hi).2
      apply Classical.byContradiction
      intro hne
      have h1 := congrFun heq i
      simp [setBit, hne, hxi] at h1
    · intro y hy
      have hcov : Cover y x := of_decide_eq_true (List.mem_filter.mp hy).2
      rcases hcov with ⟨i, hyi, rfl⟩
      refine ⟨i, List.mem_filter.mpr ⟨mem_allFins i, by simp⟩, ?_⟩
      funext k
      by_cases hki : k = i
      · subst hki; simp [hyi]
      · simp [setBit, hki]
  -- Double count 2: critEdges A B = (n - r + 1) * B.length
  have hE2 : critEdges A B = (n - r + 1) * B.length := by
    rw [critEdges_swap]
    apply sum_map_const B _ (n - r + 1)
    intro y hy
    have hwy : weight y = r - 1 := of_decide_eq_true (List.mem_filter.mp hy).2
    have hzc : ((allFins n).filter (fun i => !y i)).length = n - r + 1 := by
      have := weight_zero_count y; omega
    symm
    rw [← hzc]
    apply length_eq_of_inj_surj ((nodup_allFins n).filter _) (hndA.filter _) (fun i => setBit y i true)
    · intro i hi
      have hyi : y i = false := by simpa using (List.mem_filter.mp hi).2
      have hw : weight (setBit y i true) = r := by
        have := weight_setBit_true y i hyi; omega
      have hcov : Cover y (setBit y i true) := ⟨i, hyi, rfl⟩
      refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem_allVerts _, decide_eq_true hw⟩, decide_eq_true hcov⟩
    · intro i hi j hj heq
      have hyi : y i = false := by simpa using (List.mem_filter.mp hi).2
      apply Classical.byContradiction
      intro hne
      have h1 := congrFun heq i
      simp [setBit, hne, hyi] at h1
    · intro x hx
      have hcov : Cover y x := of_decide_eq_true (List.mem_filter.mp hx).2
      rcases hcov with ⟨i, hyi, rfl⟩
      exact ⟨i, List.mem_filter.mpr ⟨mem_allFins i, by simp [hyi]⟩, rfl⟩
  -- Both A and B are non-empty (witnessed by prefixVert n r and prefixVert n (r - 1))
  have hApos : 0 < A.length := by
    have hmem : prefixVert n r ∈ A :=
      List.mem_filter.mpr ⟨mem_allVerts _, decide_eq_true (weight_prefixVert n r hrn)⟩
    cases hAeq : A with
    | nil => rw [hAeq] at hmem; cases hmem
    | cons _ _ => simp
  have hBpos : 0 < B.length := by
    have hmem : prefixVert n (r - 1) ∈ B :=
      List.mem_filter.mpr ⟨mem_allVerts _, decide_eq_true (weight_prefixVert n (r - 1) (by omega))⟩
    cases hBeq : B with
    | nil => rw [hBeq] at hmem; cases hmem
    | cons _ _ => simp
  have hABpos : 0 < A.length * B.length := Nat.mul_pos hApos hBpos
  have hprod : (r * (n - r + 1)) * (A.length * B.length) ≤ F.leafSize * (A.length * B.length) := by
    have h1 : (r * (n - r + 1)) * (A.length * B.length) = critEdges A B * critEdges A B := by
      have hm : critEdges A B * critEdges A B = (r * A.length) * ((n - r + 1) * B.length) :=
        calc critEdges A B * critEdges A B
            = (r * A.length) * critEdges A B := by rw [hE1]
          _ = (r * A.length) * ((n - r + 1) * B.length) := by rw [hE2]
      rw [hm]
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    rw [h1]
    simpa [Nat.mul_assoc] using hkhrap
  exact Nat.le_of_mul_le_mul_right hprod hABpos

end NegationTightFormulas
