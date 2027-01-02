module

public import NegationTightFormulas.Hypercube

@[expose] public section

/-!
# Boolean Formulas over `{AND, OR, NOT}` with Negation Budgets

Defines formulas over `{∧, ∨, ¬}` (with constants `0, 1` of leaf cost 0 and positive
variable leaves of cost 1), proves constant elimination preserves size and negation count
for all non-constant functions, defines exact minimum formula size `L^(t)(f)` and monotone
formula size `L_m*(g)`, and proves the fundamental drop bound `drops_C(F) ≤ neg(F)` and
tightness inheritance.
-/

namespace NegationTightFormulas

/-- Boolean formulas over `{∧, ∨, ¬}` with optional constants `0, 1` (zero leaf cost). -/
inductive Formula (n : Nat) where
  | const (b : Bool)
  | var (i : Fin n)
  | and (l r : Formula n)
  | or (l r : Formula n)
  | not (g : Formula n)

/-- Semantic evaluation of a formula on `x ∈ Q_n`. -/
def Formula.eval {n : Nat} : Formula n → Vert n → Bool
  | .const b, _ => b
  | .var i, x => x i
  | .and l r, x => l.eval x && r.eval x
  | .or l r, x => l.eval x || r.eval x
  | .not g, x => !(g.eval x)

/-- Number of variable leaves (`const` has weight 0, `var` has weight 1). -/
def Formula.leafSize {n : Nat} : Formula n → Nat
  | .const _ => 0
  | .var _ => 1
  | .and l r => l.leafSize + r.leafSize
  | .or l r => l.leafSize + r.leafSize
  | .not g => g.leafSize

/-- Number of `NOT` gates in a formula. -/
def Formula.negCount {n : Nat} : Formula n → Nat
  | .const _ => 0
  | .var _ => 0
  | .and l r => l.negCount + r.negCount
  | .or l r => l.negCount + r.negCount
  | .not g => g.negCount + 1

/-- Predicate stating a formula contains no constant leaves. -/
def Formula.constFree {n : Nat} : Formula n → Prop
  | .const _ => False
  | .var _ => True
  | .and l r => l.constFree ∧ r.constFree
  | .or l r => l.constFree ∧ r.constFree
  | .not g => g.constFree

/-- Pure syntactic constant propagation: reduces any formula either to a constant `Bool`
    or to an equivalent constant-free formula with no larger `leafSize` or `negCount`. -/
def Formula.elimConst {n : Nat} : Formula n → Sum Bool (Formula n)
  | .const b => .inl b
  | .var i => .inr (.var i)
  | .not g =>
    match g.elimConst with
    | .inl b => .inl (!b)
    | .inr g' => .inr (.not g')
  | .and l r =>
    match l.elimConst, r.elimConst with
    | .inl false, _ => .inl false
    | _, .inl false => .inl false
    | .inl true, res => res
    | res, .inl true => res
    | .inr l', .inr r' => .inr (.and l' r')
  | .or l r =>
    match l.elimConst, r.elimConst with
    | .inl true, _ => .inl true
    | _, .inl true => .inl true
    | .inl false, res => res
    | res, .inl false => res
    | .inr l', .inr r' => .inr (.or l' r')

theorem Formula.elimConst_spec {n : Nat} (F : Formula n) :
    match F.elimConst with
    | .inl b => ∀ x, F.eval x = b
    | .inr F' => F'.constFree ∧ F'.eval = F.eval ∧
                 F'.leafSize ≤ F.leafSize ∧ F'.negCount ≤ F.negCount := by
  induction F with
  | const b => simp [Formula.elimConst, Formula.eval]
  | var i => exact ⟨trivial, rfl, Nat.le_refl 1, Nat.le_refl 0⟩
  | not g ih =>
    simp only [Formula.elimConst]
    cases hg : g.elimConst with
    | inl b =>
      rw [hg] at ih
      intro x; simp [Formula.eval, ih x]
    | inr g' =>
      rw [hg] at ih
      rcases ih with ⟨hcf, hev, hls, hng⟩
      refine ⟨hcf, ?_, hls, by simp [Formula.negCount]; omega⟩
      funext x; simp [Formula.eval, hev]
  | and l r ihl ihr =>
    simp only [Formula.elimConst]
    cases hl : l.elimConst with
    | inl bl =>
      rw [hl] at ihl
      cases bl
      · intro x; simp [Formula.eval, ihl x]
      · cases hr : r.elimConst with
        | inl br =>
          rw [hr] at ihr
          cases br <;> (intro x; simp [Formula.eval, ihl x, ihr x])
        | inr r' =>
          rw [hr] at ihr
          rcases ihr with ⟨hcf, hev, hls, hng⟩
          refine ⟨hcf, ?_, by simp [Formula.leafSize]; omega, by simp [Formula.negCount]; omega⟩
          funext x; simp [Formula.eval, ihl x, hev]
    | inr l' =>
      rw [hl] at ihl
      rcases ihl with ⟨hcfL, hevL, hlsL, hngL⟩
      cases hr : r.elimConst with
      | inl br =>
        rw [hr] at ihr
        cases br
        · intro x; simp [Formula.eval, ihr x]
        · refine ⟨hcfL, ?_, by simp [Formula.leafSize]; omega, by simp [Formula.negCount]; omega⟩
          funext x; simp [Formula.eval, ihr x, hevL]
      | inr r' =>
        rw [hr] at ihr
        rcases ihr with ⟨hcfR, hevR, hlsR, hngR⟩
        refine ⟨⟨hcfL, hcfR⟩, ?_, by simp [Formula.leafSize]; omega, by simp [Formula.negCount]; omega⟩
        funext x; simp [Formula.eval, hevL, hevR]
  | or l r ihl ihr =>
    simp only [Formula.elimConst]
    cases hl : l.elimConst with
    | inl bl =>
      rw [hl] at ihl
      cases bl
      · cases hr : r.elimConst with
        | inl br =>
          rw [hr] at ihr
          cases br <;> (intro x; simp [Formula.eval, ihl x, ihr x])
        | inr r' =>
          rw [hr] at ihr
          rcases ihr with ⟨hcf, hev, hls, hng⟩
          refine ⟨hcf, ?_, by simp [Formula.leafSize]; omega, by simp [Formula.negCount]; omega⟩
          funext x; simp [Formula.eval, ihl x, hev]
      · intro x; simp [Formula.eval, ihl x]
    | inr l' =>
      rw [hl] at ihl
      rcases ihl with ⟨hcfL, hevL, hlsL, hngL⟩
      cases hr : r.elimConst with
      | inl br =>
        rw [hr] at ihr
        cases br
        · refine ⟨hcfL, ?_, by simp [Formula.leafSize]; omega, by simp [Formula.negCount]; omega⟩
          funext x; simp [Formula.eval, ihr x, hevL]
        · intro x; simp [Formula.eval, ihr x]
      | inr r' =>
        rw [hr] at ihr
        rcases ihr with ⟨hcfR, hevR, hlsR, hngR⟩
        refine ⟨⟨hcfL, hcfR⟩, ?_, by simp [Formula.leafSize]; omega, by simp [Formula.negCount]; omega⟩
        funext x; simp [Formula.eval, hevL, hevR]

/-- For every non-constant Boolean function, constant-free formulas achieve the exact same
    size and negation count as formulas with constants. -/
theorem exists_constFree_of_nonconst {n : Nat} (F : Formula n)
    (hnc : ¬ (∃ b : Bool, ∀ x, F.eval x = b)) :
    ∃ F' : Formula n, F'.constFree ∧ F'.eval = F.eval ∧
      F'.leafSize ≤ F.leafSize ∧ F'.negCount ≤ F.negCount := by
  have h := F.elimConst_spec
  cases hc : F.elimConst with
  | inl b =>
    rw [hc] at h
    exact absurd ⟨b, h⟩ hnc
  | inr F' =>
    rw [hc] at h
    exact ⟨F', h⟩

/-- Monotonicity of a Boolean function `g : Q_n → Bool`. -/
def IsMonotone {n : Nat} (g : Vert n → Bool) : Prop :=
  ∀ u v : Vert n, Ble u v → g u = true → g v = true

/-- Every negation-free formula computes a monotone Boolean function. -/
theorem isMonotone_of_negCount_zero {n : Nat} (F : Formula n) (h0 : F.negCount = 0) :
    IsMonotone F.eval := by
  induction F with
  | const b => intro _ _ _ h; exact h
  | var i => intro u v hble hu; exact hble i hu
  | and l r ihl ihr =>
    simp only [Formula.negCount] at h0
    have hl := ihl (by omega)
    have hr := ihr (by omega)
    intro u v hble hu
    simp only [Formula.eval, Bool.and_eq_true] at hu ⊢
    exact ⟨hl u v hble hu.1, hr u v hble hu.2⟩
  | or l r ihl ihr =>
    simp only [Formula.negCount] at h0
    have hl := ihl (by omega)
    have hr := ihr (by omega)
    intro u v hble hu
    simp only [Formula.eval, Bool.or_eq_true] at hu ⊢
    rcases hu with h1 | h2
    · exact Or.inl (hl u v hble h1)
    · exact Or.inr (hr u v hble h2)
  | not g _ => simp [Formula.negCount] at h0

/-- Conjunction of positive variables in the support of vertex `u`. -/
def mintermFormula {n : Nat} (u : Vert n) : Formula n :=
  ((allFins n).filter u).foldr (fun i acc => Formula.and (.var i) acc) (.const true)

theorem mintermFormula_negCount {n : Nat} (u : Vert n) :
    (mintermFormula u).negCount = 0 := by
  unfold mintermFormula
  suffices ∀ l : List (Fin n),
      (l.foldr (fun i acc => Formula.and (.var i) acc) (.const true)).negCount = 0 from this _
  intro l
  induction l with
  | nil => rfl
  | cons a t ih => simp [Formula.negCount, ih]

theorem mintermFormula_eval {n : Nat} (u x : Vert n) :
    (mintermFormula u).eval x = true ↔ Ble u x := by
  unfold mintermFormula
  have hgen : ∀ l : List (Fin n),
      (l.foldr (fun i acc => Formula.and (.var i) acc) (.const true)).eval x = true ↔
      ∀ i ∈ l, x i = true := by
    intro l
    induction l with
    | nil => simp [Formula.eval]
    | cons a t ih =>
      simp [Formula.eval, Bool.and_eq_true, ih]
  rw [hgen]
  constructor
  · intro h i hui
    exact h i (List.mem_filter.mpr ⟨mem_allFins i, hui⟩)
  · intro h i hi
    exact h i (List.mem_filter.mp hi).2

/-- Every monotone Boolean function is computed by a negation-free (monotone) formula (monotone DNF). -/
theorem exists_mono_formula {n : Nat} {g : Vert n → Bool} (hg : IsMonotone g) :
    ∃ F : Formula n, F.eval = g ∧ F.negCount = 0 := by
  let F : Formula n :=
    ((allVerts n).filter g).foldr (fun u acc => Formula.or (mintermFormula u) acc) (.const false)
  have hneg : ∀ l : List (Vert n),
      (l.foldr (fun u acc => Formula.or (mintermFormula u) acc) (.const false)).negCount = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih => simp [Formula.negCount, mintermFormula_negCount, ih]
  have hev : ∀ (l : List (Vert n)) (x : Vert n),
      (l.foldr (fun u acc => Formula.or (mintermFormula u) acc) (.const false)).eval x = true ↔
      ∃ u ∈ l, Ble u x := by
    intro l x
    induction l with
    | nil => simp [Formula.eval]
    | cons a t ih =>
      simp only [List.foldr, Formula.eval, Bool.or_eq_true, mintermFormula_eval, ih, List.mem_cons]
      constructor
      · rintro (h | ⟨u, hu, hble⟩)
        · exact ⟨a, Or.inl rfl, h⟩
        · exact ⟨u, Or.inr hu, hble⟩
      · rintro ⟨u, rfl | hu, hble⟩
        · exact Or.inl hble
        · exact Or.inr ⟨u, hu, hble⟩
  refine ⟨F, ?_, hneg _⟩
  funext x
  cases hgx : g x
  · apply Classical.byContradiction
    intro hne
    have ht : F.eval x = true := by cases hfx : F.eval x <;> simp_all
    rw [hev] at ht
    rcases ht with ⟨u, hu, hble⟩
    have hgu := (List.mem_filter.mp hu).2
    have := hg u x hble hgu
    rw [hgx] at this
    contradiction
  · exact (hev _ x).mpr ⟨x, List.mem_filter.mpr ⟨mem_allVerts x, hgx⟩, ble_refl x⟩

/-- Pure well-founded minimal natural number existence (no Mathlib). -/
theorem exists_min_nat {P : Nat → Prop} (h : ∃ m, P m) :
    ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  classical
  rcases h with ⟨m, hm⟩
  suffices ∀ bound, (∃ k ≤ bound, P k) → ∃ r, P r ∧ ∀ j, P j → r ≤ j from
    this m ⟨m, Nat.le_refl m, hm⟩
  intro bound
  induction bound with
  | zero =>
    rintro ⟨k, hk, hpk⟩
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨0, hpk, fun j _ => Nat.zero_le j⟩
  | succ b ih =>
    intro hex
    by_cases hprev : ∃ k ≤ b, P k
    · exact ih hprev
    · rcases hex with ⟨k, hk, hpk⟩
      have hkeq : k = b + 1 := by
        apply Classical.byContradiction
        intro hne
        exact hprev ⟨k, by omega, hpk⟩
      subst hkeq
      refine ⟨b + 1, hpk, fun j hpj => ?_⟩
      apply Classical.byContradiction
      intro hlt
      exact hprev ⟨j, by omega, hpj⟩

/-- Exact minimum leaf size `L^(t)(f)` of a formula over `{∧, ∨, ¬}` computing `f` with `≤ t` `NOT` gates. -/
noncomputable def formulaSizeNegBudget {n : Nat} (f : Vert n → Bool) (t : Nat) : Nat :=
  open Classical in
  if h : ∃ s, ∃ F : Formula n, F.eval = f ∧ F.negCount ≤ t ∧ F.leafSize = s then
    Classical.choose (exists_min_nat h)
  else 0

/-- Exact monotone formula size `L_m*(g) := L^(0)(g)` (equals `0` on constants, `L_m(g)` on non-constant monotone `g`). -/
noncomputable def monoFormulaSize {n : Nat} (g : Vert n → Bool) : Nat :=
  formulaSizeNegBudget g 0

theorem formulaSizeNegBudget_le {n : Nat} {f : Vert n → Bool} {t : Nat}
    (F : Formula n) (hev : F.eval = f) (hneg : F.negCount ≤ t) :
    formulaSizeNegBudget f t ≤ F.leafSize := by
  classical
  have hex : ∃ s, ∃ G : Formula n, G.eval = f ∧ G.negCount ≤ t ∧ G.leafSize = s :=
    ⟨F.leafSize, F, hev, hneg, rfl⟩
  unfold formulaSizeNegBudget
  rw [dite_eq_left hex]
  exact (Classical.choose_spec (exists_min_nat hex)).2 F.leafSize ⟨F, hev, hneg, rfl⟩

theorem exists_opt_formula {n : Nat} {f : Vert n → Bool} {t : Nat}
    (hex : ∃ F : Formula n, F.eval = f ∧ F.negCount ≤ t) :
    ∃ F : Formula n, F.eval = f ∧ F.negCount ≤ t ∧ F.leafSize = formulaSizeNegBudget f t := by
  classical
  have hexS : ∃ s, ∃ G : Formula n, G.eval = f ∧ G.negCount ≤ t ∧ G.leafSize = s := by
    rcases hex with ⟨F, h1, h2⟩
    exact ⟨F.leafSize, F, h1, h2, rfl⟩
  unfold formulaSizeNegBudget
  rw [dite_eq_left hexS]
  rcases (Classical.choose_spec (exists_min_nat hexS)).1 with ⟨F, h1, h2, h3⟩
  exact ⟨F, h1, h2, h3⟩

theorem formulaSizeNegBudget_ge {n : Nat} {f : Vert n → Bool} {t lb : Nat}
    (hex : ∃ F : Formula n, F.eval = f ∧ F.negCount ≤ t)
    (hge : ∀ F : Formula n, F.eval = f → F.negCount ≤ t → lb ≤ F.leafSize) :
    lb ≤ formulaSizeNegBudget f t := by
  rcases exists_opt_formula hex with ⟨F, h1, h2, h3⟩
  rw [← h3]
  exact hge F h1 h2

theorem monoFormulaSize_le {n : Nat} {g : Vert n → Bool}
    (F : Formula n) (hev : F.eval = g) (hneg : F.negCount = 0) :
    monoFormulaSize g ≤ F.leafSize :=
  formulaSizeNegBudget_le F hev (by omega)

theorem exists_opt_mono_formula {n : Nat} {g : Vert n → Bool} (hg : IsMonotone g) :
    ∃ F : Formula n, F.eval = g ∧ F.negCount = 0 ∧ F.leafSize = monoFormulaSize g := by
  rcases exists_mono_formula hg with ⟨F0, h1, h2⟩
  rcases exists_opt_formula (t := 0) ⟨F0, h1, by omega⟩ with ⟨F, hf1, hf2, hf3⟩
  exact ⟨F, hf1, by omega, hf3⟩

theorem monoFormulaSize_const (n : Nat) (b : Bool) :
    monoFormulaSize (fun _ : Vert n => b) = 0 := by
  have hle := monoFormulaSize_le (n := n) (g := fun _ => b) (Formula.const b) rfl rfl
  simp [Formula.leafSize] at hle
  omega

theorem monoFormulaSize_var {n : Nat} (i : Fin n) :
    monoFormulaSize (fun x : Vert n => x i) = 1 := by
  have hle := monoFormulaSize_le (g := fun x => x i) (Formula.var i) rfl rfl
  simp [Formula.leafSize] at hle
  have hmono : IsMonotone (fun x : Vert n => x i) := fun u v hble hu => hble i hu
  rcases exists_opt_mono_formula hmono with ⟨F, hev, _, hls⟩
  have hpos : 1 ≤ F.leafSize := by
    apply Classical.byContradiction
    intro h0
    have hfz : F.leafSize = 0 := by omega
    have hconst : ∀ G : Formula n, G.leafSize = 0 → ∃ b : Bool, ∀ x, G.eval x = b := by
      intro G
      induction G with
      | const b => intro _; exact ⟨b, fun _ => rfl⟩
      | var _ => intro h; simp [Formula.leafSize] at h
      | and l r ihl ihr =>
        intro h; simp [Formula.leafSize] at h
        rcases ihl h.1 with ⟨b1, hb1⟩
        rcases ihr h.2 with ⟨b2, hb2⟩
        exact ⟨b1 && b2, fun x => by simp [Formula.eval, hb1 x, hb2 x]⟩
      | or l r ihl ihr =>
        intro h; simp [Formula.leafSize] at h
        rcases ihl h.1 with ⟨b1, hb1⟩
        rcases ihr h.2 with ⟨b2, hb2⟩
        exact ⟨b1 || b2, fun x => by simp [Formula.eval, hb1 x, hb2 x]⟩
      | not g ih =>
        intro h; simp [Formula.leafSize] at h
        rcases ih h with ⟨b, hb⟩
        exact ⟨!b, fun x => by simp [Formula.eval, hb x]⟩
    rcases hconst F hfz with ⟨b, hb⟩
    have h0' := congrFun hev (zeroVert n)
    have h1' := congrFun hev (oneVert n)
    rw [hb (zeroVert n)] at h0'
    rw [hb (oneVert n)] at h1'
    simp [zeroVert, oneVert] at h0' h1'
    rw [h0'] at h1'
    contradiction
  omega

theorem monoFormulaSize_or_le {n : Nat} {g1 g2 : Vert n → Bool}
    (h1 : IsMonotone g1) (h2 : IsMonotone g2) :
    monoFormulaSize (fun x => g1 x || g2 x) ≤ monoFormulaSize g1 + monoFormulaSize g2 := by
  rcases exists_opt_mono_formula h1 with ⟨F1, hev1, hn1, hs1⟩
  rcases exists_opt_mono_formula h2 with ⟨F2, hev2, hn2, hs2⟩
  have hle := monoFormulaSize_le (g := fun x => g1 x || g2 x) (Formula.or F1 F2)
    (by funext x; simp [Formula.eval, hev1, hev2]) (by simp [Formula.negCount, hn1, hn2])
  simpa [Formula.leafSize, hs1, hs2] using hle

theorem monoFormulaSize_and_le {n : Nat} {g1 g2 : Vert n → Bool}
    (h1 : IsMonotone g1) (h2 : IsMonotone g2) :
    monoFormulaSize (fun x => g1 x && g2 x) ≤ monoFormulaSize g1 + monoFormulaSize g2 := by
  rcases exists_opt_mono_formula h1 with ⟨F1, hev1, hn1, hs1⟩
  rcases exists_opt_mono_formula h2 with ⟨F2, hev2, hn2, hs2⟩
  have hle := monoFormulaSize_le (g := fun x => g1 x && g2 x) (Formula.and F1 F2)
    (by funext x; simp [Formula.eval, hev1, hev2]) (by simp [Formula.negCount, hn1, hn2])
  simpa [Formula.leafSize, hs1, hs2] using hle

/-- Drop subadditivity along any monotone path for conjunction and disjunction. -/
theorem MPath.drops_and_le {n : Nat} (f1 f2 : Vert n → Bool) {u v : Vert n} (p : MPath u v) :
    p.drops (fun x => f1 x && f2 x) ≤ p.drops f1 + p.drops f2 := by
  induction p with
  | nil _ => simp [MPath.drops]
  | @cons a b c _ p ih =>
    simp only [MPath.drops]
    cases f1 a <;> cases f2 a <;> cases f1 b <;> cases f2 b <;> simp [dropStep] <;> omega

theorem MPath.drops_or_le {n : Nat} (f1 f2 : Vert n → Bool) {u v : Vert n} (p : MPath u v) :
    p.drops (fun x => f1 x || f2 x) ≤ p.drops f1 + p.drops f2 := by
  induction p with
  | nil _ => simp [MPath.drops]
  | @cons a b c _ p ih =>
    simp only [MPath.drops]
    cases f1 a <;> cases f2 a <;> cases f1 b <;> cases f2 b <;> simp [dropStep] <;> omega

/-- **Lemma 2.1 (Fundamental Formula Drop Bound)**:
    Every formula `F` has at most `neg(F)` drops `1 → 0` along every monotone path in `Q_n`. -/
theorem drops_le_negCount {n : Nat} (F : Formula n) {u v : Vert n} (p : MPath u v) :
    p.drops F.eval ≤ F.negCount := by
  induction F with
  | const b =>
    induction p with
    | nil _ => simp [MPath.drops, Formula.negCount]
    | cons _ p ih =>
      simp only [MPath.drops, Formula.eval, Formula.negCount] at ih ⊢
      cases b <;> simp [dropStep] <;> omega
  | var i =>
    induction p with
    | nil _ => simp [MPath.drops, Formula.negCount]
    | @cons a b c hcov p ih =>
      simp only [MPath.drops, Formula.eval, Formula.negCount] at ih ⊢
      have hble := cover_ble hcov
      cases hai : a i
      · simp [dropStep]; omega
      · have hbi := hble i hai
        simp [hbi, dropStep]; omega
  | and l r ihl ihr =>
    have hev : (Formula.and l r).eval = fun x => l.eval x && r.eval x := rfl
    rw [hev]
    calc p.drops (fun x => l.eval x && r.eval x)
        ≤ p.drops l.eval + p.drops r.eval := p.drops_and_le l.eval r.eval
      _ ≤ l.negCount + r.negCount := Nat.add_le_add ihl ihr
      _ = (Formula.and l r).negCount := rfl
  | or l r ihl ihr =>
    have hev : (Formula.or l r).eval = fun x => l.eval x || r.eval x := rfl
    rw [hev]
    calc p.drops (fun x => l.eval x || r.eval x)
        ≤ p.drops l.eval + p.drops r.eval := p.drops_or_le l.eval r.eval
      _ ≤ l.negCount + r.negCount := Nat.add_le_add ihl ihr
      _ = (Formula.or l r).negCount := rfl
  | not g ih =>
    have hev : (Formula.not g).eval = fun x => !(g.eval x) := rfl
    rw [hev, p.drops_not g.eval]
    have htel := p.rises_add_start g.eval
    simp only [Formula.negCount]
    cases hu : g.eval u <;> cases hv : g.eval v <;> simp [hu, hv] at htel <;> omega

/-- A Boolean function `f : Q_n → Bool` is **chain-tight** with decrease count `k`
    if every maximal chain from `0^n` to `1^n` experiences exactly `k` drops `1 → 0`. -/
def ChainTight {n : Nat} (f : Vert n → Bool) (k : Nat) : Prop :=
  ∀ C : MaxChain n, C.drops f = k

/-- **Morizumi Lower Bound for Chain-Tight Functions**:
    Any formula computing a chain-tight function with decrease count `k` uses at least `k` `NOT` gates. -/
theorem chainTight_negCount_ge {n : Nat} {f : Vert n → Bool} {k : Nat}
    (hf : ChainTight f k) {F : Formula n} (hev : F.eval = f) : k ≤ F.negCount := by
  rcases exists_maxChain n with ⟨C⟩
  have h1 := hf C
  have h2 := drops_le_negCount F C
  rw [hev] at h2
  omega

/-- Tightness inheritance to children of `and`, `or`, and `not` when `neg(F) = k`. -/
theorem chainTight_and_children {n : Nat} {l r : Formula n}
    (h : ChainTight (Formula.and l r).eval (Formula.and l r).negCount) :
    ChainTight l.eval l.negCount ∧ ChainTight r.eval r.negCount := by
  have hev : (Formula.and l r).eval = fun x => l.eval x && r.eval x := rfl
  constructor <;> intro C
  · have hC := h C; rw [hev] at hC
    have hle := C.drops_and_le l.eval r.eval
    have h1 := drops_le_negCount l C
    have h2 := drops_le_negCount r C
    simp only [Formula.negCount] at hC
    omega
  · have hC := h C; rw [hev] at hC
    have hle := C.drops_and_le l.eval r.eval
    have h1 := drops_le_negCount l C
    have h2 := drops_le_negCount r C
    simp only [Formula.negCount] at hC
    omega

theorem chainTight_or_children {n : Nat} {l r : Formula n}
    (h : ChainTight (Formula.or l r).eval (Formula.or l r).negCount) :
    ChainTight l.eval l.negCount ∧ ChainTight r.eval r.negCount := by
  have hev : (Formula.or l r).eval = fun x => l.eval x || r.eval x := rfl
  constructor <;> intro C
  · have hC := h C; rw [hev] at hC
    have hle := C.drops_or_le l.eval r.eval
    have h1 := drops_le_negCount l C
    have h2 := drops_le_negCount r C
    simp only [Formula.negCount] at hC
    omega
  · have hC := h C; rw [hev] at hC
    have hle := C.drops_or_le l.eval r.eval
    have h1 := drops_le_negCount l C
    have h2 := drops_le_negCount r C
    simp only [Formula.negCount] at hC
    omega

theorem chainTight_not_child {n : Nat} {g : Formula n}
    (h : ChainTight (Formula.not g).eval (Formula.not g).negCount) :
    ChainTight g.eval g.negCount ∧ g.eval (zeroVert n) = false ∧ g.eval (oneVert n) = true := by
  have hev : (Formula.not g).eval = fun x => !(g.eval x) := rfl
  have hC0 : ∀ C : MaxChain n,
      C.drops g.eval = g.negCount ∧ g.eval (zeroVert n) = false ∧ g.eval (oneVert n) = true := by
    intro C
    have hC := h C; rw [hev, C.drops_not g.eval] at hC
    have htel := C.rises_add_start g.eval
    have hle := drops_le_negCount g C
    simp only [Formula.negCount] at hC
    cases h0 : g.eval (zeroVert n) <;> cases h1 : g.eval (oneVert n)
    · simp [h0, h1] at htel; omega
    · simp [h0, h1] at htel; exact ⟨by omega, rfl, rfl⟩
    · simp [h0, h1] at htel; omega
    · simp [h0, h1] at htel; omega
  rcases exists_maxChain n with ⟨C0⟩
  exact ⟨fun C => (hC0 C).1, (hC0 C0).2.1, (hC0 C0).2.2⟩

end NegationTightFormulas
