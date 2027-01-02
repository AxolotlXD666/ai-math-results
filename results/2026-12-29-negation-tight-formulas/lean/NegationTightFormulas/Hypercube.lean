module

@[expose] public section

/-!
# Hypercube Foundations (`Q_n = {0,1}^n`)

Pure Lean 4 (zero external dependencies) formalization of the Boolean hypercube `Q_n`,
Hamming weight, coordinatewise order, covering edges, Hamming distance, monotone chains
`MPath`, and drop/rise counting.
-/

namespace NegationTightFormulas

/-- Vertices of the `n`-dimensional Boolean hypercube `Q_n = {0,1}^n`. -/
abbrev Vert (n : Nat) := Fin n → Bool

/-- Canonical enumeration of `Fin n` in increasing order `0, 1, ..., n - 1`. -/
def allFins : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => (allFins n).map Fin.castSucc ++ [Fin.last n]

theorem length_allFins (n : Nat) : (allFins n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [allFins, ih]

theorem mem_allFins {n : Nat} (i : Fin n) : i ∈ allFins n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [allFins, List.mem_append, List.mem_map, List.mem_singleton]
    by_cases h : i.val < n
    · left
      refine ⟨⟨i.val, h⟩, ih _, ?_⟩
      ext
      simp [Fin.castSucc]
    · right
      ext
      simp only [Fin.last]
      omega

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons]
    rw [List.nodup_cons] at h ⊢
    refine ⟨?_, ih h.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, hfab⟩
    have hab := hinj b a hfab
    subst hab
    exact h.1 hb

theorem nodup_allFins (n : Nat) : (allFins n).Nodup := by
  induction n with
  | zero => simp [allFins]
  | succ n ih =>
    simp only [allFins]
    rw [List.nodup_append]
    refine ⟨?_, by simp, ?_⟩
    · exact nodup_map_of_inj (fun _ _ h => Fin.castSucc_inj.mp h) ih
    · intro a ha b hb hab
      rw [List.mem_map] at ha
      rw [List.mem_singleton] at hb
      rcases ha with ⟨x, _, rfl⟩
      subst hb
      have hval : x.val = n := congrArg Fin.val hab
      omega

/-- Decidable equality on `Vert n = Fin n → Bool`. -/
instance instDecidableEqVert {n : Nat} : DecidableEq (Vert n) := fun u v =>
  if h : (allFins n).all (fun i => u i == v i) then
    isTrue (by
      funext i
      have hmem := mem_allFins i
      have hall := List.all_eq_true.mp h i hmem
      exact beq_iff_eq.mp hall)
  else
    isFalse (by
      intro heq
      apply h
      rw [List.all_eq_true]
      intro i _
      simp [heq])

/-- Append a last bit to a vertex of `Q_n` to form a vertex of `Q_{n+1}`. -/
def snocVert {n : Nat} (v : Vert n) (b : Bool) : Vert (n + 1) :=
  fun i => if h : i.val < n then v ⟨i.val, h⟩ else b

theorem snocVert_castSucc {n : Nat} (v : Vert n) (b : Bool) (i : Fin n) :
    snocVert v b i.castSucc = v i := by
  simp [snocVert, i.isLt]

theorem snocVert_last {n : Nat} (v : Vert n) (b : Bool) :
    snocVert v b (Fin.last n) = b := by
  simp [snocVert]

theorem snocVert_inj {n : Nat} {u v : Vert n} {a b : Bool}
    (h : snocVert u a = snocVert v b) : u = v ∧ a = b := by
  constructor
  · funext i
    have hi := congrFun h i.castSucc
    simpa [snocVert_castSucc] using hi
  · have hl := congrFun h (Fin.last n)
    simpa [snocVert_last] using hl

/-- Canonical duplicate-free enumeration of all `2^n` vertices of `Q_n`. -/
def allVerts : (n : Nat) → List (Vert n)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => (allVerts n).map (fun v => snocVert v false) ++
             (allVerts n).map (fun v => snocVert v true)

theorem mem_allVerts {n : Nat} (v : Vert n) : v ∈ allVerts n := by
  induction n with
  | zero =>
    simp only [allVerts, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    simp only [allVerts, List.mem_append, List.mem_map]
    let v0 : Vert n := fun i => v i.castSucc
    have hv : snocVert v0 (v (Fin.last n)) = v := by
      funext i
      by_cases h : i.val < n
      · simp [snocVert, h, v0]
      · have hlast : i = Fin.last n := by
          ext; simp only [Fin.last]; omega
        subst hlast
        simp [snocVert]
    cases hb : v (Fin.last n)
    · left
      exact ⟨v0, ih v0, by rw [← hb]; exact hv⟩
    · right
      exact ⟨v0, ih v0, by rw [← hb]; exact hv⟩

theorem nodup_allVerts (n : Nat) : (allVerts n).Nodup := by
  induction n with
  | zero => simp [allVerts]
  | succ n ih =>
    simp only [allVerts]
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact nodup_map_of_inj (fun _ _ h => (snocVert_inj h).1) ih
    · exact nodup_map_of_inj (fun _ _ h => (snocVert_inj h).1) ih
    · intro a ha b hb hab
      rw [List.mem_map] at ha hb
      rcases ha with ⟨u, _, rfl⟩
      rcases hb with ⟨v, _, rfl⟩
      have := (snocVert_inj hab).2
      contradiction

/-- All-zeros vertex `0^n` and all-ones vertex `1^n`. -/
def zeroVert (n : Nat) : Vert n := fun _ => false
def oneVert (n : Nat) : Vert n := fun _ => true

/-- Set coordinate `i` of vertex `v` to Boolean value `b`. -/
def setBit {n : Nat} (v : Vert n) (i : Fin n) (b : Bool) : Vert n :=
  fun j => if j = i then b else v j

@[simp] theorem setBit_self {n : Nat} (v : Vert n) (i : Fin n) (b : Bool) :
    setBit v i b i = b := by
  simp [setBit]

@[simp] theorem setBit_ne {n : Nat} (v : Vert n) {i j : Fin n} (b : Bool) (h : j ≠ i) :
    setBit v i b j = v j := by
  simp [setBit, h]

theorem setBit_idem {n : Nat} (v : Vert n) (i : Fin n) (b : Bool)
    (h : v i = b) : setBit v i b = v := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [h]
  · simp [setBit, hj]

theorem setBit_setBit_self {n : Nat} (v : Vert n) (i : Fin n) (a b : Bool) :
    setBit (setBit v i a) i b = setBit v i b := by
  funext j
  by_cases hj : j = i <;> simp [setBit, hj]

theorem setBit_comm {n : Nat} (v : Vert n) {i j : Fin n} (hij : i ≠ j) (a b : Bool) :
    setBit (setBit v i a) j b = setBit (setBit v j b) i a := by
  funext k
  by_cases hki : k = i <;> by_cases hkj : k = j
  · subst hki; exact absurd hkj hij
  · simp [setBit, hki, hij]
  · simp [setBit, hkj, hij.symm]
  · simp [setBit, hki, hkj]

/-- Helper: counting predicate matches over a list when modifying one element's Boolean value. -/
theorem filter_length_le_length {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length ≤ l.length :=
  List.length_filter_le p l

theorem filter_length_eq_zero_iff {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length = 0 ↔ ∀ x ∈ l, p x = false := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hpa : p a <;> simp [List.filter, hpa, ih]

theorem filter_length_eq_length_iff {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length = l.length ↔ ∀ x ∈ l, p x = true := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hpa : p a
    · simp only [List.filter, hpa, List.length_cons]
      constructor
      · intro h
        have := List.length_filter_le p t
        omega
      · intro h
        have := h a (by simp)
        rw [hpa] at this
        contradiction
    · simp [List.filter, hpa, ih]

theorem filter_length_add_not {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hpa : p a <;> simp [List.filter, hpa] <;> omega

theorem filter_length_mono {α : Type} {p q : α → Bool} (l : List α)
    (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have iht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases hpa : p a
    · cases hqa : q a <;> simp [List.filter, hpa, hqa] <;> omega
    · have hqa := h a (List.mem_cons_self ..) hpa
      simp [List.filter, hpa, hqa]
      omega

theorem filter_length_eq_imp_forall {α : Type} {p q : α → Bool} (l : List α)
    (h : ∀ x ∈ l, p x = true → q x = true)
    (heq : (l.filter p).length = (l.filter q).length) :
    ∀ x ∈ l, p x = q x := by
  induction l with
  | nil => intro _ hx; cases hx
  | cons a t ih =>
    have hle := filter_length_mono t (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases hpa : p a
    · cases hqa : q a
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxt
        · rw [hpa, hqa]
        · exact ih (fun y hy => h y (List.mem_cons_of_mem a hy)) (by simpa [List.filter, hpa, hqa] using heq) x hxt
      · simp [List.filter, hpa, hqa] at heq
        omega
    · have hqa := h a (List.mem_cons_self ..) hpa
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxt
      · rw [hpa, hqa]
      · exact ih (fun y hy => h y (List.mem_cons_of_mem a hy)) (by simpa [List.filter, hpa, hqa] using heq) x hxt

theorem filter_length_update_point {α : Type} [DecidableEq α] {l : List α}
    (hnodup : l.Nodup) {a : α} (ha : a ∈ l) (p q : α → Bool)
    (hother : ∀ x ∈ l, x ≠ a → p x = q x)
    (hpa : p a = false) (hqa : q a = true) :
    (l.filter q).length = (l.filter p).length + 1 := by
  induction l with
  | nil => cases ha
  | cons hd tl ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hnotmem, hnodup_tl⟩
    rcases List.mem_cons.mp ha with rfl | hmem_tl
    · have hfl : tl.filter p = tl.filter q := by
        apply List.filter_congr
        intro x hx
        have hne : x ≠ a := fun h => hnotmem (h ▸ hx)
        exact hother x (List.mem_cons_of_mem a hx) hne
      simp [List.filter, hpa, hqa, hfl]
    · have hne : hd ≠ a := fun h => hnotmem (h ▸ hmem_tl)
      have hhd : p hd = q hd := hother hd (List.mem_cons_self ..) hne
      have iht := ih hnodup_tl hmem_tl (fun x hx hxa => hother x (List.mem_cons_of_mem hd hx) hxa)
      cases hph : p hd
      · have hqh : q hd = false := by rw [← hhd, hph]
        simp [List.filter, hph, hqh, iht]
      · have hqh : q hd = true := by rw [← hhd, hph]
        simp [List.filter, hph, hqh, iht]

/-- Hamming weight `|v|` of a vertex `v ∈ Q_n`. -/
def weight {n : Nat} (v : Vert n) : Nat :=
  ((allFins n).filter v).length

theorem weight_le {n : Nat} (v : Vert n) : weight v ≤ n := by
  unfold weight
  calc ((allFins n).filter v).length ≤ (allFins n).length := List.length_filter_le ..
    _ = n := length_allFins n

@[simp] theorem weight_zeroVert (n : Nat) : weight (zeroVert n) = 0 := by
  unfold weight
  exact (filter_length_eq_zero_iff (zeroVert n) (allFins n)).mpr (fun _ _ => rfl)

@[simp] theorem weight_oneVert (n : Nat) : weight (oneVert n) = n := by
  unfold weight
  have h := (filter_length_eq_length_iff (oneVert n) (allFins n)).mpr (fun _ _ => rfl)
  rw [length_allFins n] at h
  exact h

theorem weight_eq_zero_iff {n : Nat} (v : Vert n) : weight v = 0 ↔ v = zeroVert n := by
  unfold weight
  rw [filter_length_eq_zero_iff]
  constructor
  · intro h
    funext i
    exact h i (mem_allFins i)
  · intro h i _
    rw [h]; rfl

theorem weight_eq_n_iff {n : Nat} (v : Vert n) : weight v = n ↔ v = oneVert n := by
  unfold weight
  have h1 := filter_length_eq_length_iff v (allFins n)
  rw [length_allFins n] at h1
  rw [h1]
  constructor
  · intro h
    funext i
    exact h i (mem_allFins i)
  · intro h i _
    rw [h]; rfl

theorem weight_setBit_true {n : Nat} (v : Vert n) (i : Fin n) (h : v i = false) :
    weight (setBit v i true) = weight v + 1 := by
  unfold weight
  exact filter_length_update_point (nodup_allFins n) (mem_allFins i) v (setBit v i true)
    (fun x _ hx => by simp [setBit, hx]) h (by simp)

theorem weight_setBit_false {n : Nat} (v : Vert n) (i : Fin n) (h : v i = true) :
    weight v = weight (setBit v i false) + 1 := by
  have h1 : setBit (setBit v i false) i true = v := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [h]
    · simp [setBit, hj]
  have h2 := weight_setBit_true (setBit v i false) i (by simp)
  rwa [h1] at h2

theorem weight_zero_count {n : Nat} (v : Vert n) :
    weight v + ((allFins n).filter (fun i => !v i)).length = n := by
  unfold weight
  have h := filter_length_add_not v (allFins n)
  rwa [length_allFins n] at h

/-- Coordinatewise inclusion `u ≤ v` on `Q_n`. -/
def Ble {n : Nat} (u v : Vert n) : Prop :=
  ∀ i : Fin n, u i = true → v i = true

instance instDecidableBle {n : Nat} (u v : Vert n) : Decidable (Ble u v) :=
  if h : (allFins n).all (fun i => !u i || v i) then
    isTrue (by
      intro i hui
      have ha := List.all_eq_true.mp h i (mem_allFins i)
      simp [hui] at ha
      exact ha)
  else
    isFalse (by
      intro hble
      apply h
      rw [List.all_eq_true]
      intro i _
      cases hui : u i
      · simp
      · simp [hble i hui])

theorem ble_refl {n : Nat} (u : Vert n) : Ble u u := fun _ h => h

theorem ble_trans {n : Nat} {u v w : Vert n} (h1 : Ble u v) (h2 : Ble v w) : Ble u w :=
  fun i hu => h2 i (h1 i hu)

theorem ble_antisymm {n : Nat} {u v : Vert n} (h1 : Ble u v) (h2 : Ble v u) : u = v := by
  funext i
  cases hui : u i <;> cases hvi : v i
  · rfl
  · have := h2 i hvi; rw [hui] at this; contradiction
  · have := h1 i hui; rw [hvi] at this; contradiction
  · rfl

theorem ble_zero {n : Nat} (v : Vert n) : Ble (zeroVert n) v := by
  intro i h; simp [zeroVert] at h

theorem ble_one {n : Nat} (v : Vert n) : Ble v (oneVert n) := by
  intro i _; rfl

theorem ble_setBit_true {n : Nat} (v : Vert n) (i : Fin n) : Ble v (setBit v i true) := by
  intro j hj
  by_cases hji : j = i
  · subst hji; simp
  · simp [setBit, hji, hj]

theorem ble_setBit_false {n : Nat} (v : Vert n) (i : Fin n) : Ble (setBit v i false) v := by
  intro j hj
  by_cases hji : j = i
  · subst hji; simp at hj
  · simpa [setBit, hji] using hj

theorem weight_mono {n : Nat} {u v : Vert n} (h : Ble u v) : weight u ≤ weight v := by
  unfold weight
  exact filter_length_mono (allFins n) (fun i _ => h i)

theorem ble_eq_of_weight_eq {n : Nat} {u v : Vert n} (h : Ble u v) (hw : weight u = weight v) :
    u = v := by
  funext i
  exact filter_length_eq_imp_forall (allFins n) (fun j _ => h j) hw i (mem_allFins i)

theorem exists_diff_of_ble_ne {n : Nat} {u v : Vert n} (h : Ble u v) (hne : u ≠ v) :
    ∃ i : Fin n, u i = false ∧ v i = true := by
  have hex : ∃ i ∈ allFins n, u i ≠ v i := by
    apply Classical.byContradiction
    intro hnone
    apply hne
    funext i
    apply Classical.byContradiction
    intro hdi
    exact hnone ⟨i, mem_allFins i, hdi⟩
  rcases hex with ⟨i, _, hdi⟩
  cases hui : u i <;> cases hvi : v i
  · exact absurd (by rw [hui, hvi]) hdi
  · exact ⟨i, hui, hvi⟩
  · have := h i hui; rw [hvi] at this; contradiction
  · exact absurd (by rw [hui, hvi]) hdi

/-- Directed hypercube covering edge `u lessdot v`: `v` flips a single `false` bit of `u` to `true`. -/
def Cover {n : Nat} (u v : Vert n) : Prop :=
  ∃ i : Fin n, u i = false ∧ v = setBit u i true

theorem cover_ble {n : Nat} {u v : Vert n} (h : Cover u v) : Ble u v := by
  rcases h with ⟨i, _, rfl⟩
  exact ble_setBit_true u i

theorem cover_weight {n : Nat} {u v : Vert n} (h : Cover u v) : weight v = weight u + 1 := by
  rcases h with ⟨i, hui, rfl⟩
  exact weight_setBit_true u i hui

theorem cover_iff_ble_weight {n : Nat} (u v : Vert n) :
    Cover u v ↔ Ble u v ∧ weight v = weight u + 1 := by
  constructor
  · intro h; exact ⟨cover_ble h, cover_weight h⟩
  · rintro ⟨hble, hw⟩
    have hne : u ≠ v := by intro heq; subst heq; omega
    rcases exists_diff_of_ble_ne hble hne with ⟨i, hui, hvi⟩
    refine ⟨i, hui, ?_⟩
    have hble2 : Ble (setBit u i true) v := by
      intro j hj
      by_cases hji : j = i
      · subst hji; exact hvi
      · simp [setBit, hji] at hj
        exact hble j hj
    have hw2 : weight (setBit u i true) = weight v := by
      rw [weight_setBit_true u i hui, hw]
    exact (ble_eq_of_weight_eq hble2 hw2).symm

instance instDecidableCover {n : Nat} (u v : Vert n) : Decidable (Cover u v) :=
  decidable_of_iff (Ble u v ∧ weight v = weight u + 1) (cover_iff_ble_weight u v).symm

/-- Undirected hypercube adjacency `u ~ v`. -/
def Adj {n : Nat} (u v : Vert n) : Prop :=
  Cover u v ∨ Cover v u

theorem adj_symm {n : Nat} {u v : Vert n} (h : Adj u v) : Adj v u :=
  h.symm

/-- Hamming distance `d_H(u, v)` on `Q_n`. -/
def hammingDist {n : Nat} (u v : Vert n) : Nat :=
  ((allFins n).filter (fun i => u i != v i)).length

theorem hammingDist_eq_zero_iff {n : Nat} (u v : Vert n) :
    hammingDist u v = 0 ↔ u = v := by
  unfold hammingDist
  rw [filter_length_eq_zero_iff]
  constructor
  · intro h
    funext i
    have hi := h i (mem_allFins i)
    cases hui : u i <;> cases hvi : v i <;> simp [hui, hvi] at hi ⊢
  · intro h i _
    rw [h]; simp

theorem hammingDist_setBit_dec {n : Nat} (u v : Vert n) (i : Fin n)
    (hdiff : u i ≠ v i) :
    hammingDist u v = hammingDist (setBit u i (v i)) v + 1 := by
  unfold hammingDist
  exact filter_length_update_point (nodup_allFins n) (mem_allFins i)
    (fun j => setBit u i (v i) j != v j)
    (fun j => u j != v j)
    (fun x _ hx => by simp [setBit, hx])
    (by simp)
    (by cases hui : u i <;> cases hvi : v i <;> simp_all)

theorem hammingDist_of_ble {n : Nat} {u v : Vert n} (h : Ble u v) :
    weight u + hammingDist u v = weight v := by
  unfold weight hammingDist
  have hsum : ∀ l : List (Fin n),
      (∀ i ∈ l, u i = true → v i = true) →
      (l.filter u).length + (l.filter (fun i => u i != v i)).length = (l.filter v).length := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      have iht := ih (fun i hi => hl i (List.mem_cons_of_mem a hi))
      cases hua : u a <;> cases hva : v a
      · simp [List.filter, hua, hva]; exact iht
      · simp [List.filter, hua, hva]; omega
      · have := hl a (List.mem_cons_self ..) hua; rw [hva] at this; contradiction
      · simp [List.filter, hua, hva]; omega
  exact hsum (allFins n) (fun i _ => h i)

/-- Monotone directed path in `Q_n` from `u` to `v`. -/
inductive MPath {n : Nat} : Vert n → Vert n → Type where
  | nil (u : Vert n) : MPath u u
  | cons {u v w : Vert n} (h : Cover u v) (p : MPath v w) : MPath u w

/-- A maximal chain in `Q_n` is a monotone path from `0^n` to `1^n`. -/
abbrev MaxChain (n : Nat) := MPath (zeroVert n) (oneVert n)

def MPath.append {n : Nat} {u v w : Vert n} : MPath u v → MPath v w → MPath u w
  | .nil _, q => q
  | .cons h p, q => .cons h (p.append q)

/-- Single-step drop indicator (`1` iff `a = true` and `b = false`, else `0`). -/
def dropStep (a b : Bool) : Nat :=
  match a, b with
  | true, false => 1
  | _, _ => 0

/-- Single-step rise indicator (`1` iff `a = false` and `b = true`, else `0`). -/
def riseStep (a b : Bool) : Nat :=
  match a, b with
  | false, true => 1
  | _, _ => 0

/-- Number of `1 → 0` drops of `f` along a monotone path `p`. -/
def MPath.drops {n : Nat} (f : Vert n → Bool) {u v : Vert n} : MPath u v → Nat
  | .nil _ => 0
  | .cons (u := u) (v := v) _ p => dropStep (f u) (f v) + p.drops f

/-- Number of `0 → 1` rises of `f` along a monotone path `p`. -/
def MPath.rises {n : Nat} (f : Vert n → Bool) {u v : Vert n} : MPath u v → Nat
  | .nil _ => 0
  | .cons (u := u) (v := v) _ p => riseStep (f u) (f v) + p.rises f

theorem MPath.drops_append {n : Nat} (f : Vert n → Bool) {u v w : Vert n}
    (p : MPath u v) (q : MPath v w) :
    (p.append q).drops f = p.drops f + q.drops f := by
  induction p with
  | nil _ => simp [MPath.append, MPath.drops]
  | cons h p ih =>
    simp only [MPath.append, MPath.drops, ih]
    omega

/-- Exact telescoping identity: `rises(p) + f(u) = drops(p) + f(v)`. -/
theorem MPath.rises_add_start {n : Nat} (f : Vert n → Bool) {u v : Vert n} (p : MPath u v) :
    p.rises f + (if f u then 1 else 0) =
    p.drops f + (if f v then 1 else 0) := by
  induction p with
  | nil u => simp [MPath.rises, MPath.drops]
  | @cons a b c _ p ih =>
    simp only [MPath.rises, MPath.drops]
    cases hfa : f a <;> cases hfb : f b <;> simp [hfb, dropStep, riseStep] at ih ⊢ <;> omega

theorem MPath.drops_not {n : Nat} (f : Vert n → Bool) {u v : Vert n} (p : MPath u v) :
    p.drops (fun x => !f x) = p.rises f := by
  induction p with
  | nil _ => rfl
  | @cons a b c _ p ih =>
    simp only [MPath.drops, MPath.rises, ih]
    cases f a <;> cases f b <;> rfl

theorem MPath.drops_eq_zero_imp_le {n : Nat} (f : Vert n → Bool) {u v : Vert n}
    (p : MPath u v) (h0 : p.drops f = 0) (hfu : f u = true) : f v = true := by
  induction p with
  | nil _ => exact hfu
  | @cons a b c _ p ih =>
    simp only [MPath.drops] at h0
    have hstep : dropStep (f a) (f b) = 0 := by omega
    have hrest : p.drops f = 0 := by omega
    cases hfb : f b
    · rw [hfu, hfb] at hstep; simp [dropStep] at hstep
    · exact ih hrest hfb

theorem MPath.drops_le_one_of_two_steps {n : Nat} (f : Vert n → Bool)
    {x w b : Vert n} (h1 : Cover x w) (h2 : Cover w b) :
    (MPath.cons h1 (MPath.cons h2 (MPath.nil b))).drops f ≤ 1 := by
  simp only [MPath.drops]
  cases f x <;> cases f w <;> cases f b <;> decide

/-- Any `u ≤ v` in `Q_n` is joined by a monotone path. -/
theorem exists_mpath_of_ble {n : Nat} {u v : Vert n} (h : Ble u v) : Nonempty (MPath u v) := by
  suffices ∀ d : Nat, ∀ u : Vert n, Ble u v → weight v - weight u = d → Nonempty (MPath u v) by
    exact this (weight v - weight u) u h rfl
  intro d
  induction d with
  | zero =>
    intro u hble hdiff
    have hwle := weight_mono hble
    have hweq : weight u = weight v := by omega
    have heq := ble_eq_of_weight_eq hble hweq
    subst heq
    exact ⟨MPath.nil u⟩
  | succ d ih =>
    intro u hble hdiff
    have hwle := weight_mono hble
    have hne : u ≠ v := by intro heq; subst heq; omega
    rcases exists_diff_of_ble_ne hble hne with ⟨i, hui, hvi⟩
    let u' := setBit u i true
    have hcov : Cover u u' := ⟨i, hui, rfl⟩
    have hble' : Ble u' v := by
      intro j hj
      by_cases hji : j = i
      · subst hji; exact hvi
      · simp [u', hji] at hj
        exact hble j hj
    have hw' : weight u' = weight u + 1 := weight_setBit_true u i hui
    have hdiff' : weight v - weight u' = d := by omega
    rcases ih u' hble' hdiff' with ⟨p⟩
    exact ⟨MPath.cons hcov p⟩

theorem exists_mpath_from_zero {n : Nat} (v : Vert n) : Nonempty (MPath (zeroVert n) v) :=
  exists_mpath_of_ble (ble_zero v)

theorem exists_mpath_to_one {n : Nat} (v : Vert n) : Nonempty (MPath v (oneVert n)) :=
  exists_mpath_of_ble (ble_one v)

theorem exists_maxChain (n : Nat) : Nonempty (MaxChain n) :=
  exists_mpath_of_ble (ble_zero (oneVert n))

end NegationTightFormulas
