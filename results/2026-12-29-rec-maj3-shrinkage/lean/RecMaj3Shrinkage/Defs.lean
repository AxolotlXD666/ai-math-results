module

@[expose] public section

namespace RecMaj3Shrinkage

/-- Binary gate operators in standard De Morgan formulas. -/
inductive GateOp where
  | and
  | or
  deriving DecidableEq, Repr

namespace GateOp

def eval : GateOp → Bool → Bool → Bool
  | .and, a, b => a && b
  | .or,  a, b => a || b

def dual : GateOp → GateOp
  | .and => .or
  | .or  => .and

/-- Absorbing constant of a binary gate (`false` for AND, `true` for OR). -/
def absorb : GateOp → Bool
  | .and => false
  | .or  => true

/-- Neutral constant of a binary gate (`true` for AND, `false` for OR). -/
def neutral : GateOp → Bool
  | .and => true
  | .or  => false

@[simp] theorem eval_absorb_left (op : GateOp) (b : Bool) :
    op.eval op.absorb b = op.absorb := by
  cases op <;> cases b <;> rfl

@[simp] theorem eval_absorb_right (op : GateOp) (a : Bool) :
    op.eval a op.absorb = op.absorb := by
  cases op <;> cases a <;> rfl

@[simp] theorem eval_neutral_left (op : GateOp) (b : Bool) :
    op.eval op.neutral b = b := by
  cases op <;> cases b <;> rfl

@[simp] theorem eval_neutral_right (op : GateOp) (a : Bool) :
    op.eval a op.neutral = a := by
  cases op <;> cases a <;> rfl

@[simp] theorem not_absorb (op : GateOp) : !op.absorb = op.neutral := by
  cases op <;> rfl

@[simp] theorem not_neutral (op : GateOp) : !op.neutral = op.absorb := by
  cases op <;> rfl

theorem eval_mono {op : GateOp} {a₁ a₂ b₁ b₂ : Bool}
    (ha : a₁ = true → a₂ = true) (hb : b₁ = true → b₂ = true) :
    op.eval a₁ b₁ = true → op.eval a₂ b₂ = true := by
  cases op <;> cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all [eval]

end GateOp

/-- Standard constant-free De Morgan formula tree with literals at the leaves. -/
inductive Formula (α : Type) where
  | lit (v : α) (pol : Bool)
  | node (op : GateOp) (left right : Formula α)
  deriving DecidableEq, Repr

namespace Formula

/-- Evaluate a literal with polarity `pol` (`true` = positive, `false` = negated). -/
@[inline] def evalLit (pol b : Bool) : Bool :=
  if pol then b else !b

@[simp] theorem evalLit_true (b : Bool) : evalLit true b = b := rfl
@[simp] theorem evalLit_false (b : Bool) : evalLit false b = !b := rfl
@[simp] theorem evalLit_not_pol (pol b : Bool) : evalLit (!pol) b = !(evalLit pol b) := by
  cases pol <;> cases b <;> rfl

/-- Boolean function computed by a standard De Morgan formula. -/
def eval {α : Type} : Formula α → (α → Bool) → Bool
  | .lit v pol, env => evalLit pol (env v)
  | .node op l r, env => op.eval (l.eval env) (r.eval env)

/-- Leaf count (De Morgan formula size). -/
def size {α : Type} : Formula α → Nat
  | .lit _ _ => 1
  | .node _ l r => l.size + r.size

/-- Binary-gate depth (maximum number of binary gates on a root-to-leaf path). -/
def depth {α : Type} : Formula α → Nat
  | .lit _ _ => 0
  | .node _ l r => 1 + max l.depth r.depth

/-- A formula is monotone iff all leaves have positive polarity (`pol = true`). -/
def IsMonotone {α : Type} : Formula α → Prop
  | .lit _ pol => pol = true
  | .node _ l r => l.IsMonotone ∧ r.IsMonotone

theorem size_pos {α : Type} (T : Formula α) : 1 ≤ T.size := by
  induction T with
  | lit _ _ => simp [size]
  | node _ _ _ ihl _ => simp [size]; omega

theorem size_le_two_pow_depth {α : Type} (T : Formula α) : T.size ≤ 2 ^ T.depth := by
  induction T with
  | lit _ _ => simp [size, depth]
  | node _ l r ihl ihr =>
    simp only [size, depth]
    have h1 : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have h2 : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    have hpow : 2 ^ (1 + max l.depth r.depth) =
        2 ^ max l.depth r.depth + 2 ^ max l.depth r.depth := by
      rw [Nat.add_comm, Nat.pow_succ]; omega
    omega

/-- Number of occurrences of variable `x` (both positive and negative literals) in `T`. -/
def varCount {α : Type} [DecidableEq α] (x : α) : Formula α → Nat
  | .lit v _ => if v = x then 1 else 0
  | .node _ l r => l.varCount x + r.varCount x

theorem varCount_le_size {α : Type} [DecidableEq α] (x : α) (T : Formula α) :
    T.varCount x ≤ T.size := by
  induction T with
  | lit v _ => simp [varCount, size]; split <;> omega
  | node _ _ _ ihl ihr => simp [varCount, size]; omega

/-- Logical negation of a formula tree (pushes `¬` to leaves, preserves size). -/
def neg {α : Type} : Formula α → Formula α
  | .lit v pol => .lit v (!pol)
  | .node op l r => .node op.dual l.neg r.neg

@[simp] theorem size_neg {α : Type} (T : Formula α) : T.neg.size = T.size := by
  induction T with
  | lit _ _ => rfl
  | node _ _ _ ihl ihr => simp [neg, size, ihl, ihr]

@[simp] theorem eval_neg {α : Type} (T : Formula α) (env : α → Bool) :
    T.neg.eval env = !(T.eval env) := by
  induction T with
  | lit v pol => simp [neg, eval]
  | node op l r ihl ihr =>
    simp only [neg, eval, ihl, ihr]
    cases op <;> cases l.eval env <;> cases r.eval env <;> rfl

/-- Variable renaming. -/
def mapVars {α β : Type} (φ : α → β) : Formula α → Formula β
  | .lit v pol => .lit (φ v) pol
  | .node op l r => .node op (l.mapVars φ) (r.mapVars φ)

@[simp] theorem size_mapVars {α β : Type} (φ : α → β) (T : Formula α) :
    (T.mapVars φ).size = T.size := by
  induction T with
  | lit _ _ => rfl
  | node _ _ _ ihl ihr => simp [mapVars, size, ihl, ihr]

@[simp] theorem eval_mapVars {α β : Type} (φ : α → β) (T : Formula α) (env : β → Bool) :
    (T.mapVars φ).eval env = T.eval (fun v => env (φ v)) := by
  induction T with
  | lit _ _ => rfl
  | node _ _ _ ihl ihr => simp [mapVars, eval, ihl, ihr]

theorem isMonotone_mapVars {α β : Type} (φ : α → β) {T : Formula α} (hm : T.IsMonotone) :
    (T.mapVars φ).IsMonotone := by
  induction T with
  | lit _ _ => exact hm
  | node _ _ _ ihl ihr => exact ⟨ihl hm.1, ihr hm.2⟩

theorem varCount_mapVars_of_inj {α β : Type} [DecidableEq α] [DecidableEq β]
    {φ : α → β} (hinj : ∀ a₁ a₂, φ a₁ = φ a₂ → a₁ = a₂) (x : α) (T : Formula α) :
    (T.mapVars φ).varCount (φ x) = T.varCount x := by
  induction T with
  | lit v pol =>
    simp only [mapVars, varCount]
    by_cases h : v = x
    · subst h; simp
    · have hne : φ v ≠ φ x := fun heq => h (hinj v x heq)
      simp [h, hne]
  | node _ _ _ ihl ihr => simp [mapVars, varCount, ihl, ihr]

/-- Substitute each variable `v` by a formula `sub v` (using `neg` for negated literals). -/
def subst {α β : Type} (sub : α → Formula β) : Formula α → Formula β
  | .lit v true => sub v
  | .lit v false => (sub v).neg
  | .node op l r => .node op (l.subst sub) (r.subst sub)

@[simp] theorem eval_subst {α β : Type} (sub : α → Formula β) (T : Formula α) (env : β → Bool) :
    (T.subst sub).eval env = T.eval (fun v => (sub v).eval env) := by
  induction T with
  | lit v pol => cases pol <;> simp [subst, eval]
  | node op l r ihl ihr => simp [subst, eval, ihl, ihr]

theorem size_subst_le {α β : Type} (sub : α → Formula β) (k : Nat)
    (hk : ∀ v, (sub v).size ≤ k) (T : Formula α) :
    (T.subst sub).size ≤ T.size * k := by
  induction T with
  | lit v pol => cases pol <;> simp [subst, size, hk v]
  | node op l r ihl ihr => simp only [subst, size, Nat.add_mul]; omega

theorem isMonotone_subst {α β : Type} (sub : α → Formula β)
    (hsub : ∀ v, (sub v).IsMonotone) {T : Formula α} (hm : T.IsMonotone) :
    (T.subst sub).IsMonotone := by
  induction T with
  | lit v pol =>
    simp only [IsMonotone] at hm
    subst hm
    exact hsub v
  | node _ _ _ ihl ihr => exact ⟨ihl hm.1, ihr hm.2⟩

/-- Pure syntactic constant propagation for a partial assignment `assign : α → Option Bool`.
    Returns `Sum.inl b` if the whole tree collapses to constant `b`, else `Sum.inr T'`. -/
def restrict {α : Type} (assign : α → Option Bool) : Formula α → Sum Bool (Formula α)
  | .lit v pol =>
    match assign v with
    | some b => .inl (evalLit pol b)
    | none   => .inr (.lit v pol)
  | .node op l r =>
    match l.restrict assign, r.restrict assign with
    | .inl b, .inl c => .inl (op.eval b c)
    | .inl b, .inr r' =>
      if b = op.absorb then .inl op.absorb else .inr r'
    | .inr l', .inl c =>
      if c = op.absorb then .inl op.absorb else .inr l'
    | .inr l', .inr r' => .inr (.node op l' r')

/-- Size of a restricted formula (`0` if collapsed to a constant, else `T'.size`). -/
def sumSize {α : Type} : Sum Bool (Formula α) → Nat
  | .inl _  => 0
  | .inr T' => T'.size

/-- Restricted leaf size `|restr(T, ρ)|_0`. -/
def restrSize {α : Type} (T : Formula α) (assign : α → Option Bool) : Nat :=
  sumSize (T.restrict assign)

/-- Environment updated by a partial assignment. -/
def applyAssign {α : Type} (assign : α → Option Bool) (env : α → Bool) : α → Bool :=
  fun v => (assign v).getD (env v)

theorem eval_restrict {α : Type} (assign : α → Option Bool) (T : Formula α) (env : α → Bool) :
    (match T.restrict assign with
     | .inl b  => b
     | .inr T' => T'.eval env) = T.eval (applyAssign assign env) := by
  induction T with
  | lit v pol =>
    simp only [restrict]
    cases h : assign v <;> simp [eval, applyAssign, h]
  | node op l r ihl ihr =>
    simp only [restrict, eval]
    cases hl : l.restrict assign with
    | inl b =>
      rw [hl] at ihl
      cases hr : r.restrict assign with
      | inl c =>
        rw [hr] at ihr
        simp [ihl, ihr]
      | inr r' =>
        rw [hr] at ihr
        by_cases hba : b = op.absorb
        · subst hba; simp [← ihl, ← ihr]
        · have hb : b = op.neutral := by
            cases op <;> cases b <;> simp_all [GateOp.absorb, GateOp.neutral]
          subst hb; simp [hba, ← ihl, ← ihr]
    | inr l' =>
      rw [hl] at ihl
      cases hr : r.restrict assign with
      | inl c =>
        rw [hr] at ihr
        by_cases hca : c = op.absorb
        · subst hca; simp [← ihl, ← ihr]
        · have hc : c = op.neutral := by
            cases op <;> cases c <;> simp_all [GateOp.absorb, GateOp.neutral]
          subst hc; simp [hca, ← ihl, ← ihr]
      | inr r' =>
        rw [hr] at ihr
        simp [eval, ihl, ihr]

theorem isMonotone_restrict {α : Type} (assign : α → Option Bool) {T T' : Formula α}
    (hm : T.IsMonotone) (h : T.restrict assign = .inr T') : T'.IsMonotone := by
  induction T generalizing T' with
  | lit v pol =>
    simp only [restrict] at h
    cases ha : assign v <;> simp [ha] at h
    subst h; exact hm
  | node op l r ihl ihr =>
    simp only [restrict] at h
    cases hl : l.restrict assign <;> cases hr : r.restrict assign <;> simp [hl, hr] at h
    · split at h
      · cases h
      · cases h; exact ihr hm.2 hr
    · split at h
      · cases h
      · cases h; exact ihl hm.1 hl
    · cases h; exact ⟨ihl hm.1 hl, ihr hm.2 hr⟩

theorem size_restrict_le {α : Type} (assign : α → Option Bool) {T T' : Formula α}
    (h : T.restrict assign = .inr T') : T'.size ≤ T.size := by
  induction T generalizing T' with
  | lit v pol =>
    simp only [restrict] at h
    cases ha : assign v <;> simp [ha] at h
    subst h; exact Nat.le_refl _
  | node op l r ihl ihr =>
    simp only [restrict] at h
    cases hl : l.restrict assign <;> cases hr : r.restrict assign <;> simp [hl, hr] at h
    · split at h
      · cases h
      · cases h; have := ihr hr; simp [size]; omega
    · split at h
      · cases h
      · cases h; have := ihl hl; simp [size]; omega
    · cases h; have := ihl hl; have := ihr hr; simp [size]; omega

theorem size_restrict_lt_of_varCount_pos {α : Type} [DecidableEq α]
    (assign : α → Option Bool) (x : α) (b : Bool) (hx : assign x = some b)
    {T T' : Formula α} (hpos : 0 < T.varCount x) (h : T.restrict assign = .inr T') :
    T'.size < T.size := by
  induction T generalizing T' with
  | lit v pol =>
    simp only [varCount] at hpos
    have hv : v = x := by split at hpos <;> omega
    subst hv
    simp [restrict, hx] at h
  | node op l r ihl ihr =>
    simp only [varCount] at hpos
    simp only [restrict] at h
    cases hl : l.restrict assign <;> cases hr : r.restrict assign <;> simp [hl, hr] at h
    · split at h
      · cases h
      · cases h; have := size_restrict_le assign hr; have := l.size_pos; simp [size]; omega
    · split at h
      · cases h
      · cases h; have := size_restrict_le assign hl; have := r.size_pos; simp [size]; omega
    · cases h
      simp only [size]
      by_cases hlp : 0 < l.varCount x
      · have h1 := ihl hlp hl
        have h2 := size_restrict_le assign hr
        omega
      · have hrp : 0 < r.varCount x := by omega
        have h1 := size_restrict_le assign hl
        have h2 := ihr hrp hr
        omega

/-- Subadditivity of `restrSize` at any internal gate (S1). -/
theorem restrSize_node_le {α : Type} (op : GateOp) (l r : Formula α)
    (assign : α → Option Bool) :
    (Formula.node op l r).restrSize assign ≤ l.restrSize assign + r.restrSize assign := by
  simp only [restrSize, restrict]
  cases hl : l.restrict assign with
  | inl b =>
    cases hr : r.restrict assign with
    | inl c => simp [sumSize]
    | inr r' => by_cases hba : b = op.absorb <;> simp [hba, sumSize]
  | inr l' =>
    cases hr : r.restrict assign with
    | inl c => by_cases hca : c = op.absorb <;> simp [hca, sumSize]
    | inr r' => simp [sumSize, size]

/-- Leaf-peeling inequality for `restrSize` at `.node op (.lit v pol) r` (S2). -/
theorem restrSize_peel_left {α : Type} (op : GateOp) (v : α) (pol : Bool)
    (r : Formula α) (assign : α → Option Bool) :
    (Formula.node op (.lit v pol) r).restrSize assign ≤
      match assign v with
      | none => 1 + r.restrSize assign
      | some b => if evalLit pol b = op.absorb then 0 else r.restrSize assign := by
  simp only [restrSize, restrict]
  cases hv : assign v with
  | none =>
    cases hr : r.restrict assign with
    | inl c =>
      by_cases hca : c = op.absorb <;> simp [hca, sumSize, size]
    | inr r' =>
      simp [sumSize, size]
  | some b =>
    by_cases hab : evalLit pol b = op.absorb
    · simp only [hab, ↓reduceIte]
      cases hr : r.restrict assign with
      | inl c => simp [sumSize]
      | inr r' => simp [sumSize]
    · simp only [hab, ↓reduceIte]
      cases hr : r.restrict assign with
      | inl c => simp [sumSize]
      | inr r' => simp [hab, sumSize]

/-- Mirror leaf-peeling inequality for `.node op l (.lit v pol)`. -/
theorem restrSize_peel_right {α : Type} (op : GateOp) (l : Formula α)
    (v : α) (pol : Bool) (assign : α → Option Bool) :
    (Formula.node op l (.lit v pol)).restrSize assign ≤
      match assign v with
      | none => 1 + l.restrSize assign
      | some b => if evalLit pol b = op.absorb then 0 else l.restrSize assign := by
  simp only [restrSize, restrict]
  cases hv : assign v with
  | none =>
    cases hl : l.restrict assign with
    | inl b =>
      by_cases hba : b = op.absorb <;> simp [hba, sumSize, size]
    | inr l' =>
      simp [sumSize, size]; omega
  | some b =>
    by_cases hab : evalLit pol b = op.absorb
    · simp only [hab, ↓reduceIte]
      cases hl : l.restrict assign with
      | inl c => simp [sumSize]
      | inr l' => simp [sumSize]
    · simp only [hab, ↓reduceIte]
      cases hl : l.restrict assign with
      | inl c => simp [sumSize]
      | inr l' => simp [hab, sumSize]

/-- Restriction depends only on the assignment at variables actually occurring in `T`. -/
theorem restrict_congr {α : Type} [DecidableEq α] (T : Formula α)
    {a₁ a₂ : α → Option Bool} (h : ∀ x, 0 < T.varCount x → a₁ x = a₂ x) :
    T.restrict a₁ = T.restrict a₂ := by
  induction T with
  | lit v pol =>
    have hv : a₁ v = a₂ v := h v (by simp [varCount])
    simp [restrict, hv]
  | node op l r ihl ihr =>
    have hl : l.restrict a₁ = l.restrict a₂ :=
      ihl fun x hx => h x (by simp [varCount]; omega)
    have hr : r.restrict a₁ = r.restrict a₂ :=
      ihr fun x hx => h x (by simp [varCount]; omega)
    simp [restrict, hl, hr]

theorem restrSize_congr {α : Type} [DecidableEq α] (T : Formula α)
    {a₁ a₂ : α → Option Bool} (h : ∀ x, 0 < T.varCount x → a₁ x = a₂ x) :
    T.restrSize a₁ = T.restrSize a₂ := by
  simp [restrSize, restrict_congr T h]

/-- Single-variable partial assignment `v := b`. -/
def singleAssign {α : Type} [DecidableEq α] (v : α) (b : Bool) : α → Option Bool :=
  fun x => if x = v then some b else none

/-- Single-variable environment update `env[v := b]`. -/
def updateEnv {α : Type} [DecidableEq α] (env : α → Bool) (v : α) (b : Bool) : α → Bool :=
  fun x => if x = v then b else env x

@[simp] theorem applyAssign_singleAssign {α : Type} [DecidableEq α]
    (v : α) (b : Bool) (env : α → Bool) :
    applyAssign (singleAssign v b) env = updateEnv env v b := by
  funext x
  simp only [applyAssign, singleAssign, updateEnv]
  split <;> rfl

/-- Constant formula on any inhabited variable type (size 2). -/
def constFormula {α : Type} (x₀ : α) : Bool → Formula α
  | false => .node .and (.lit x₀ true) (.lit x₀ false)
  | true  => .node .or  (.lit x₀ true) (.lit x₀ false)

@[simp] theorem eval_constFormula {α : Type} (x₀ : α) (b : Bool) (env : α → Bool) :
    (constFormula x₀ b).eval env = b := by
  cases b <;> cases h : env x₀ <;> simp [constFormula, eval, GateOp.eval, evalLit, h]

end Formula

/-! ## Well-ordering helper on `Nat`, `formulaSize`, `monoFormulaSize`, and `formulaDepth` -/

theorem exists_min_nat (P : Nat → Prop) :
    ∀ k, P k → ∃ m, P m ∧ ∀ j, P j → m ≤ j := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases h : ∃ j, j < k ∧ P j
    · rcases h with ⟨j, hjlt, hj⟩
      exact ih j hjlt hj
    · refine ⟨k, hk, fun j hj => ?_⟩
      by_cases hlt : j < k
      · exact absurd ⟨j, hlt, hj⟩ h
      · omega

noncomputable def natMin (P : Nat → Prop) (h : ∃ k, P k) : Nat :=
  Classical.choose (exists_min_nat P _ h.choose_spec)

theorem natMin_spec (P : Nat → Prop) (h : ∃ k, P k) : P (natMin P h) :=
  (Classical.choose_spec (exists_min_nat P _ h.choose_spec)).1

theorem natMin_le (P : Nat → Prop) (h : ∃ k, P k) {j : Nat} (hj : P j) : natMin P h ≤ j :=
  (Classical.choose_spec (exists_min_nat P _ h.choose_spec)).2 j hj

/-- A Boolean function is representable by a standard De Morgan formula. -/
def HasFormula {α : Type} (f : (α → Bool) → Bool) : Prop :=
  ∃ T : Formula α, T.eval = f

/-- A Boolean function is representable by a monotone (negation-free) formula. -/
def HasMonoFormula {α : Type} (f : (α → Bool) → Bool) : Prop :=
  ∃ T : Formula α, T.IsMonotone ∧ T.eval = f

/-- A Boolean function is constant. -/
def IsConstant {α : Type} (f : (α → Bool) → Bool) : Prop :=
  ∃ b : Bool, ∀ env, f env = b

/-- A Boolean function is monotone: flipping inputs from `false` to `true` never decreases `f`. -/
def IsMonotoneFn {α : Type} (f : (α → Bool) → Bool) : Prop :=
  ∀ e₁ e₂ : α → Bool, (∀ x, e₁ x = true → e₂ x = true) → f e₁ = true → f e₂ = true

/-- Exact minimum standard De Morgan formula size `L(f)`. -/
noncomputable def formulaSize {α : Type} (f : (α → Bool) → Bool) : Nat :=
  open Classical in
  if h : HasFormula f then
    natMin (fun s => ∃ T : Formula α, T.eval = f ∧ T.size = s)
      (let ⟨T, hT⟩ := h; ⟨T.size, T, hT, rfl⟩)
  else 0

/-- Exact minimum monotone formula size `L_m(f)`. -/
noncomputable def monoFormulaSize {α : Type} (f : (α → Bool) → Bool) : Nat :=
  open Classical in
  if h : HasMonoFormula f then
    natMin (fun s => ∃ T : Formula α, T.IsMonotone ∧ T.eval = f ∧ T.size = s)
      (let ⟨T, hm, hT⟩ := h; ⟨T.size, T, hm, hT, rfl⟩)
  else 0

/-- Exact minimum binary-gate formula depth `d(f)` (= `D^KW(f)` on non-constant functions). -/
noncomputable def formulaDepth {α : Type} (f : (α → Bool) → Bool) : Nat :=
  open Classical in
  if h : HasFormula f then
    natMin (fun d => ∃ T : Formula α, T.eval = f ∧ T.depth = d)
      (let ⟨T, hT⟩ := h; ⟨T.depth, T, hT, rfl⟩)
  else 0

theorem formulaSize_le {α : Type} {f : (α → Bool) → Bool} (T : Formula α) (hT : T.eval = f) :
    formulaSize f ≤ T.size := by
  have hf : HasFormula f := ⟨T, hT⟩
  simp only [formulaSize, hf, ↓reduceDIte]
  exact natMin_le _ _ ⟨T, hT, rfl⟩

theorem exists_min_formula {α : Type} {f : (α → Bool) → Bool} (hf : HasFormula f) :
    ∃ T : Formula α, T.eval = f ∧ T.size = formulaSize f := by
  simp only [formulaSize, hf, ↓reduceDIte]
  exact natMin_spec (fun s => ∃ T : Formula α, T.eval = f ∧ T.size = s) _

theorem monoFormulaSize_le {α : Type} {f : (α → Bool) → Bool} (T : Formula α)
    (hm : T.IsMonotone) (hT : T.eval = f) :
    monoFormulaSize f ≤ T.size := by
  have hf : HasMonoFormula f := ⟨T, hm, hT⟩
  simp only [monoFormulaSize, hf, ↓reduceDIte]
  exact natMin_le _ _ ⟨T, hm, hT, rfl⟩

theorem exists_min_mono_formula {α : Type} {f : (α → Bool) → Bool} (hf : HasMonoFormula f) :
    ∃ T : Formula α, T.IsMonotone ∧ T.eval = f ∧ T.size = monoFormulaSize f := by
  simp only [monoFormulaSize, hf, ↓reduceDIte]
  exact natMin_spec (fun s => ∃ T : Formula α, T.IsMonotone ∧ T.eval = f ∧ T.size = s) _

theorem formulaSize_le_monoFormulaSize {α : Type} {f : (α → Bool) → Bool} (hf : HasMonoFormula f) :
    formulaSize f ≤ monoFormulaSize f := by
  rcases exists_min_mono_formula hf with ⟨T, _, hT, hsz⟩
  rw [← hsz]
  exact formulaSize_le T hT

theorem exists_min_depth_formula {α : Type} {f : (α → Bool) → Bool} (hf : HasFormula f) :
    ∃ T : Formula α, T.eval = f ∧ T.depth = formulaDepth f := by
  simp only [formulaDepth, hf, ↓reduceDIte]
  exact natMin_spec (fun d => ∃ T : Formula α, T.eval = f ∧ T.depth = d) _

theorem formulaSize_le_two_pow_depth {α : Type} {f : (α → Bool) → Bool} (hf : HasFormula f) :
    formulaSize f ≤ 2 ^ formulaDepth f := by
  rcases exists_min_depth_formula hf with ⟨T, hT, hd⟩
  have h1 := formulaSize_le T hT
  have h2 := T.size_le_two_pow_depth
  rw [hd] at h2
  omega

/-- Every Boolean function on `Fin n` (`n > 0`) is computed by some standard De Morgan formula. -/
theorem hasFormula_fin {n : Nat} (hn : 0 < n) (f : (Fin n → Bool) → Bool) : HasFormula f := by
  let x₀ : Fin n := ⟨0, hn⟩
  have build : ∀ k (hk : k ≤ n) (base : Fin n → Bool),
      ∃ T : Formula (Fin n), ∀ env, (∀ i : Fin n, k ≤ i.val → env i = base i) → T.eval env = f env := by
    intro k
    induction k with
    | zero =>
      intro _ base
      refine ⟨Formula.constFormula x₀ (f base), fun env h => ?_⟩
      simp only [Formula.eval_constFormula]
      congr 1; funext i; exact (h i (Nat.zero_le _)).symm
    | succ k ih =>
      intro hk base
      let idx : Fin n := ⟨k, hk⟩
      let base0 : Fin n → Bool := Formula.updateEnv base idx false
      let base1 : Fin n → Bool := Formula.updateEnv base idx true
      obtain ⟨T0, hT0⟩ := ih (Nat.le_of_succ_le hk) base0
      obtain ⟨T1, hT1⟩ := ih (Nat.le_of_succ_le hk) base1
      refine ⟨.node .or (.node .and (.lit idx false) T0) (.node .and (.lit idx true) T1), fun env h => ?_⟩
      simp only [Formula.eval, GateOp.eval, Formula.evalLit]
      cases hval : env idx
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_false]
        apply hT0
        intro i hi
        by_cases hik : i.val = k
        · have heq : i = idx := Fin.ext hik
          subst heq; simp [base0, Formula.updateEnv, hval]
        · have hgt : k + 1 ≤ i.val := by omega
          have hne : i ≠ idx := fun h' => hik (congrArg Fin.val h')
          simp [base0, Formula.updateEnv, hne, h i hgt]
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_or]
        apply hT1
        intro i hi
        by_cases hik : i.val = k
        · have heq : i = idx := Fin.ext hik
          subst heq; simp [base1, Formula.updateEnv, hval]
        · have hgt : k + 1 ≤ i.val := by omega
          have hne : i ≠ idx := fun h' => hik (congrArg Fin.val h')
          simp [base1, Formula.updateEnv, hne, h i hgt]
  obtain ⟨T, hT⟩ := build n (Nat.le_refl n) (fun _ => false)
  exact ⟨T, funext fun env => hT env (fun i hi => absurd hi (Nat.not_le.mpr i.isLt))⟩

/-- Every non-constant monotone Boolean function on `Fin n` has a monotone (negation-free) formula. -/
theorem hasMonoFormula_fin {n : Nat} (f : (Fin n → Bool) → Bool)
    (hmono : IsMonotoneFn f) (hnc : ¬ IsConstant f) : HasMonoFormula f := by
  -- Build a positive conjunction of all indices `i` with `a i = true` (nonempty when `f a = true`).
  have termOf : ∀ (a : Fin n → Bool), (∃ i, a i = true) →
      ∃ T : Formula (Fin n), T.IsMonotone ∧
        ∀ env, T.eval env = true ↔ (∀ i, a i = true → env i = true) := by
    intro a hex
    have buildList : ∀ (xs : List (Fin n)), (∃ i ∈ xs, a i = true) →
        ∃ T : Formula (Fin n), T.IsMonotone ∧
          ∀ env, T.eval env = true ↔ (∀ i ∈ xs, a i = true → env i = true) := by
      intro xs
      induction xs with
      | nil => rintro ⟨i, hi, _⟩; cases hi
      | cons x rest ih =>
        intro h
        by_cases hax : a x = true
        · by_cases hrest : ∃ i ∈ rest, a i = true
          · obtain ⟨Tr, hmr, hevr⟩ := ih hrest
            refine ⟨.node .and (.lit x true) Tr, ⟨rfl, hmr⟩, fun env => ?_⟩
            simp only [Formula.eval, GateOp.eval, Formula.evalLit_true, Bool.and_eq_true, hevr]
            constructor
            · rintro ⟨hx, hr⟩ i hi hai
              cases List.mem_cons.mp hi with
              | inl heq => subst heq; exact hx
              | inr hmem => exact hr i hmem hai
            · intro hall
              exact ⟨hall x List.mem_cons_self hax,
                     fun i hi hai => hall i (List.mem_cons_of_mem x hi) hai⟩
          · refine ⟨.lit x true, rfl, fun env => ?_⟩
            simp only [Formula.eval, Formula.evalLit_true]
            constructor
            · intro hx i hi hai
              cases List.mem_cons.mp hi with
              | inl heq => subst heq; exact hx
              | inr hmem => exact absurd ⟨i, hmem, hai⟩ hrest
            · intro hall; exact hall x List.mem_cons_self hax
        · have hrest : ∃ i ∈ rest, a i = true := by
            rcases h with ⟨i, hi, hai⟩
            cases List.mem_cons.mp hi with
            | inl heq => subst heq; exact absurd hai hax
            | inr hmem => exact ⟨i, hmem, hai⟩
          obtain ⟨Tr, hmr, hevr⟩ := ih hrest
          refine ⟨Tr, hmr, fun env => ?_⟩
          rw [hevr]
          constructor
          · intro hr i hi hai
            cases List.mem_cons.mp hi with
            | inl heq => subst heq; exact absurd hai hax
            | inr hmem => exact hr i hmem hai
          · intro hall i hi hai
            exact hall i (List.mem_cons_of_mem x hi) hai
    rcases hex with ⟨i, hi⟩
    obtain ⟨T, hm, hev⟩ := buildList (List.finRange n) ⟨i, List.mem_finRange i, hi⟩
    exact ⟨T, hm, fun env => by rw [hev]; exact ⟨fun h j hj => h j (List.mem_finRange j) hj, fun h j _ hj => h j hj⟩⟩
  -- Enumerate all environments `Fin n → Bool`
  have enumEnvs : ∀ k (hk : k ≤ n),
      ∃ L : List (Fin n → Bool), ∀ e : Fin n → Bool, (∀ i : Fin n, k ≤ i.val → e i = false) → e ∈ L := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[fun _ => false], fun e he => ?_⟩
      have : e = (fun _ => false) := funext fun i => he i (Nat.zero_le _)
      subst this; exact List.mem_cons_self
    | succ k ih =>
      intro hk
      obtain ⟨L, hL⟩ := ih (Nat.le_of_succ_le hk)
      let idx : Fin n := ⟨k, hk⟩
      refine ⟨L ++ L.map (fun e => Formula.updateEnv e idx true), fun e he => ?_⟩
      cases hval : e idx
      · apply List.mem_append_left
        apply hL
        intro i hi
        by_cases hik : i.val = k
        · have : i = idx := Fin.ext hik; subst this; exact hval
        · exact he i (by omega)
      · apply List.mem_append_right
        apply List.mem_map.mpr
        refine ⟨Formula.updateEnv e idx false, ?_, ?_⟩
        · apply hL
          intro i hi
          by_cases hik : i.val = k
          · have : i = idx := Fin.ext hik; subst this; simp [Formula.updateEnv]
          · have hne : i ≠ idx := fun h' => hik (congrArg Fin.val h')
            simp [Formula.updateEnv, hne, he i (by omega)]
        · funext i
          by_cases hi : i = idx
          · subst hi; simp [Formula.updateEnv, hval]
          · simp [Formula.updateEnv, hi]
  obtain ⟨allEnvs, hallEnvs⟩ := enumEnvs n (Nat.le_refl n)
  have hmemAll : ∀ e : Fin n → Bool, e ∈ allEnvs :=
    fun e => hallEnvs e (fun i hi => absurd hi (Nat.not_le.mpr i.isLt))
  -- Since `f` is non-constant monotone, `f (fun _ => false) = false` and `∃ a, f a = true`.
  have hfFalse : f (fun _ => false) = false := by
    cases h0 : f (fun _ => false) with
    | false => rfl
    | true =>
      exfalso; apply hnc; refine ⟨true, fun env => ?_⟩
      exact hmono (fun _ => false) env (fun x hx => by cases hx) h0
  have hexTrue : ∃ a, f a = true := by
    apply Classical.byContradiction
    intro hnone
    apply hnc; refine ⟨false, fun env => ?_⟩
    cases hv : f env with
    | false => rfl
    | true => exact absurd ⟨env, hv⟩ hnone
  -- Disjoin terms for all `a ∈ allEnvs` with `f a = true`.
  have buildOr : ∀ (xs : List (Fin n → Bool)), (∃ a ∈ xs, f a = true) →
      ∃ T : Formula (Fin n), T.IsMonotone ∧
        ∀ env, T.eval env = true ↔ (∃ a ∈ xs, f a = true ∧ ∀ i, a i = true → env i = true) := by
    intro xs
    induction xs with
    | nil => rintro ⟨a, ha, _⟩; cases ha
    | cons a rest ih =>
      intro hex
      by_cases hfa : f a = true
      · have haNonzero : ∃ i, a i = true := by
          apply Classical.byContradiction
          intro hall0
          have heq : a = (fun _ => false) := funext fun i => by
            cases h : a i with
            | false => rfl
            | true => exact absurd ⟨i, h⟩ hall0
          rw [heq, hfFalse] at hfa; cases hfa
        obtain ⟨Ta, hma, heva⟩ := termOf a haNonzero
        by_cases hrest : ∃ b ∈ rest, f b = true
        · obtain ⟨Tr, hmr, hevr⟩ := ih hrest
          refine ⟨.node .or Ta Tr, ⟨hma, hmr⟩, fun env => ?_⟩
          simp only [Formula.eval, GateOp.eval, Bool.or_eq_true, heva, hevr]
          constructor
          · rintro (h1 | ⟨b, hb, hfb, hle⟩)
            · exact ⟨a, List.mem_cons_self, hfa, h1⟩
            · exact ⟨b, List.mem_cons_of_mem a hb, hfb, hle⟩
          · rintro ⟨b, hb, hfb, hle⟩
            cases List.mem_cons.mp hb with
            | inl heq => subst heq; exact Or.inl hle
            | inr hmem => exact Or.inr ⟨b, hmem, hfb, hle⟩
        · refine ⟨Ta, hma, fun env => ?_⟩
          rw [heva]
          constructor
          · intro h1; exact ⟨a, List.mem_cons_self, hfa, h1⟩
          · rintro ⟨b, hb, hfb, hle⟩
            cases List.mem_cons.mp hb with
            | inl heq => subst heq; exact hle
            | inr hmem => exact absurd ⟨b, hmem, hfb⟩ hrest
      · have hrest : ∃ b ∈ rest, f b = true := by
          rcases hex with ⟨b, hb, hfb⟩
          cases List.mem_cons.mp hb with
          | inl heq => subst heq; exact absurd hfb hfa
          | inr hmem => exact ⟨b, hmem, hfb⟩
        obtain ⟨Tr, hmr, hevr⟩ := ih hrest
        refine ⟨Tr, hmr, fun env => ?_⟩
        rw [hevr]
        constructor
        · rintro ⟨b, hb, hfb, hle⟩; exact ⟨b, List.mem_cons_of_mem a hb, hfb, hle⟩
        · rintro ⟨b, hb, hfb, hle⟩
          cases List.mem_cons.mp hb with
          | inl heq => subst heq; exact absurd hfb hfa
          | inr hmem => exact ⟨b, hmem, hfb, hle⟩
  rcases hexTrue with ⟨a₀, ha₀⟩
  obtain ⟨T, hm, hev⟩ := buildOr allEnvs ⟨a₀, hmemAll a₀, ha₀⟩
  refine ⟨T, hm, funext fun env => ?_⟩
  cases hfv : f env with
  | true =>
    exact (hev env).mpr ⟨env, hmemAll env, hfv, fun _ h => h⟩
  | false =>
    cases htv : T.eval env with
    | false => rfl
    | true =>
      rcases (hev env).mp htv with ⟨a, _, hfa, hle⟩
      have := hmono a env hle hfa
      rw [this] at hfv; cases hfv

/-! ## Disjoint block composition, `MAJ_3`, and `BRecMAJ_3^h` -/

/-- Index encoding for `(i : Fin n, j : Fin m) ↦ Fin (n * m)`. -/
def blockIdx {n m : Nat} (i : Fin n) (j : Fin m) : Fin (n * m) :=
  ⟨i.val * m + j.val, by
    have h1 : (i.val + 1) * m ≤ n * m := Nat.mul_le_mul_right m i.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega⟩

/-- Inverse decoding `Fin (n * 3) → Fin n × Fin 3`. -/
def unBlockIdx3 {n : Nat} (x : Fin (n * 3)) : Fin n × Fin 3 :=
  (⟨x.val / 3, by omega⟩, ⟨x.val % 3, by omega⟩)

theorem blockIdx_unBlockIdx3 {n : Nat} (x : Fin (n * 3)) :
    blockIdx (unBlockIdx3 x).1 (unBlockIdx3 x).2 = x := by
  apply Fin.ext
  simp [blockIdx, unBlockIdx3]
  omega

theorem unBlockIdx3_blockIdx {n : Nat} (i : Fin n) (j : Fin 3) :
    unBlockIdx3 (blockIdx i j) = (i, j) := by
  have hj := j.isLt
  apply Prod.ext <;> apply Fin.ext <;> simp [blockIdx, unBlockIdx3] <;> omega

theorem unBlockIdx3_inj {n : Nat} (x y : Fin (n * 3))
    (h : unBlockIdx3 x = unBlockIdx3 y) : x = y := by
  have hx := blockIdx_unBlockIdx3 x
  have hy := blockIdx_unBlockIdx3 y
  rw [h] at hx
  exact hx.symm.trans hy

/-- Disjoint block composition `(f ◇ g)(X^(1), ..., X^(n)) = f(g(X^(1)), ..., g(X^(n)))`. -/
def comp {n m : Nat} (f : (Fin n → Bool) → Bool) (g : (Fin m → Bool) → Bool) :
    (Fin (n * m) → Bool) → Bool :=
  fun env => f (fun i => g (fun j => env (blockIdx i j)))

/-- Three-input majority on Booleans. -/
@[inline] def maj3Val (a b c : Bool) : Bool :=
  (a && b) || (c && (a || b))

/-- Ternary majority function `MAJ_3 : {0,1}^3 → {0,1}`. -/
def maj3 : (Fin 3 → Bool) → Bool :=
  fun x => maj3Val (x 0) (x 1) (x 2)

/-- Balanced recursive ternary majority `BRecMAJ_3^h = MAJ_3^{◇ h}` on `3^h` variables. -/
def brecMaj3 : (h : Nat) → (Fin (3 ^ h) → Bool) → Bool
  | 0 => fun x => x ⟨0, by decide⟩
  | h + 1 => comp (brecMaj3 h) maj3

theorem maj3Val_mono {a₁ a₂ b₁ b₂ c₁ c₂ : Bool}
    (ha : a₁ = true → a₂ = true) (hb : b₁ = true → b₂ = true) (hc : c₁ = true → c₂ = true) :
    maj3Val a₁ b₁ c₁ = true → maj3Val a₂ b₂ c₂ = true := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;> simp_all [maj3Val]

theorem maj3_isMonotone : IsMonotoneFn maj3 := by
  intro e₁ e₂ hle
  exact maj3Val_mono (hle 0) (hle 1) (hle 2)

theorem comp_isMonotone {n m : Nat} {f : (Fin n → Bool) → Bool} {g : (Fin m → Bool) → Bool}
    (hf : IsMonotoneFn f) (hg : IsMonotoneFn g) : IsMonotoneFn (comp f g) := by
  intro e₁ e₂ hle
  apply hf
  intro i
  exact hg _ _ (fun j => hle (blockIdx i j))

theorem comp_maj3_not_const {n : Nat} {f : (Fin n → Bool) → Bool}
    (hnc : ¬ IsConstant f) : ¬ IsConstant (comp f maj3) := by
  intro ⟨b, hb⟩
  apply hnc
  refine ⟨b, fun env => ?_⟩
  let lifted : Fin (n * 3) → Bool := fun x => env (unBlockIdx3 x).1
  have h1 := hb lifted
  have heq : (fun i => maj3 (fun j => lifted (blockIdx i j))) = env := by
    funext i
    simp only [maj3, lifted, unBlockIdx3_blockIdx]
    cases env i <;> rfl
  simpa [comp, heq] using h1

end RecMaj3Shrinkage
