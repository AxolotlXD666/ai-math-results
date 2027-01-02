module

@[expose] public section

namespace Maj3FormulaSize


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


def absorb : GateOp → Bool
  | .and => false
  | .or  => true


def neutral : GateOp → Bool
  | .and => true
  | .or  => false

@[simp] theorem dual_dual (op : GateOp) : op.dual.dual = op := by
  cases op <;> rfl

@[simp] theorem eval_dual_not (op : GateOp) (a b : Bool) :
    op.dual.eval (!a) (!b) = !(op.eval a b) := by
  cases op <;> cases a <;> cases b <;> rfl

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

@[simp] theorem absorb_dual (op : GateOp) : op.dual.absorb = !op.absorb := by
  cases op <;> rfl

theorem eval_comm (op : GateOp) (a b : Bool) : op.eval a b = op.eval b a := by
  cases op <;> cases a <;> cases b <;> rfl

theorem eval_mono {op : GateOp} {a₁ a₂ b₁ b₂ : Bool}
    (ha : a₁ = true → a₂ = true) (hb : b₁ = true → b₂ = true) :
    op.eval a₁ b₁ = true → op.eval a₂ b₂ = true := by
  cases op <;> cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all [eval]

end GateOp


inductive Formula (α : Type) where
  | lit (v : α) (pol : Bool)
  | node (op : GateOp) (left right : Formula α)
  deriving DecidableEq, Repr

namespace Formula


@[inline] def evalLit (pol b : Bool) : Bool :=
  if pol then b else !b

@[simp] theorem evalLit_true (b : Bool) : evalLit true b = b := rfl
@[simp] theorem evalLit_false (b : Bool) : evalLit false b = !b := rfl
@[simp] theorem evalLit_not_pol (pol b : Bool) : evalLit (!pol) b = !(evalLit pol b) := by
  cases pol <;> cases b <;> rfl
@[simp] theorem evalLit_not_val (pol b : Bool) : evalLit pol (!b) = !(evalLit pol b) := by
  cases pol <;> cases b <;> rfl


def eval {α : Type} : Formula α → (α → Bool) → Bool
  | .lit v pol, env => evalLit pol (env v)
  | .node op l r, env => op.eval (l.eval env) (r.eval env)


def size {α : Type} : Formula α → Nat
  | .lit _ _ => 1
  | .node _ l r => l.size + r.size


def depth {α : Type} : Formula α → Nat
  | .lit _ _ => 0
  | .node _ l r => 1 + max l.depth r.depth

theorem size_pos {α : Type} (T : Formula α) : 1 ≤ T.size := by
  induction T with
  | lit _ _ => simp [size]
  | node _ _ _ ihl _ => simp [size]; omega

theorem size_le_two_pow_depth {α : Type} (T : Formula α) : T.size ≤ 2 ^ T.depth := by
  induction T with
  | lit _ _ => simp [size, depth]
  | node _ l r ihl ihr =>
    simp only [size, depth]
    have h1 : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have h2 : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    have hpow : 2 ^ (1 + max l.depth r.depth) = 2 ^ max l.depth r.depth + 2 ^ max l.depth r.depth := by
      rw [Nat.add_comm, Nat.pow_succ]; omega
    omega


def varCount {α : Type} [DecidableEq α] (x : α) : Formula α → Nat
  | .lit v _ => if v = x then 1 else 0
  | .node _ l r => l.varCount x + r.varCount x

theorem varCount_le_size {α : Type} [DecidableEq α] (x : α) (T : Formula α) :
    T.varCount x ≤ T.size := by
  induction T with
  | lit v _ => simp [varCount, size]; split <;> omega
  | node _ _ _ ihl ihr => simp [varCount, size]; omega


def varCountSum {α : Type} [DecidableEq α] (xs : List α) (T : Formula α) : Nat :=
  (xs.map (fun x => T.varCount x)).sum

theorem varCountSum_nil {α : Type} [DecidableEq α] (T : Formula α) :
    T.varCountSum [] = 0 := rfl

theorem varCountSum_cons {α : Type} [DecidableEq α] (x : α) (xs : List α) (T : Formula α) :
    T.varCountSum (x :: xs) = T.varCount x + T.varCountSum xs := rfl

theorem varCountSum_append {α : Type} [DecidableEq α] (xs ys : List α) (T : Formula α) :
    T.varCountSum (xs ++ ys) = T.varCountSum xs + T.varCountSum ys := by
  simp [varCountSum, List.map_append, List.sum_append]

theorem varCountSum_node {α : Type} [DecidableEq α] (xs : List α) (op : GateOp) (l r : Formula α) :
    (Formula.node op l r).varCountSum xs = l.varCountSum xs + r.varCountSum xs := by
  induction xs with
  | nil => simp [varCountSum]
  | cons x xs ih =>
    simp only [varCountSum_cons, varCount]
    omega

theorem varCountSum_lit_of_nodup {α : Type} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
    (v : α) (pol : Bool) :
    (Formula.lit v pol).varCountSum xs = if v ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp [varCountSum]
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hx, hnd'⟩
    simp only [varCountSum_cons, varCount, ih hnd']
    by_cases hvx : v = x
    · subst hvx
      simp [hx]
    · simp [hvx]

theorem varCountSum_le_size_of_nodup {α : Type} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
    (T : Formula α) : T.varCountSum xs ≤ T.size := by
  induction T with
  | lit v pol =>
    rw [varCountSum_lit_of_nodup hnd]; simp [size]; split <;> omega
  | node op l r ihl ihr =>
    rw [varCountSum_node]; simp [size]; omega

theorem varCountSum_eq_size {α : Type} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
    (hfull : ∀ v : α, v ∈ xs) (T : Formula α) : T.varCountSum xs = T.size := by
  induction T with
  | lit v pol =>
    rw [varCountSum_lit_of_nodup hnd]; simp [hfull v, size]
  | node op l r ihl ihr =>
    rw [varCountSum_node, ihl, ihr]; rfl

theorem varCountSum_finRange {n : Nat} (T : Formula (Fin n)) :
    T.varCountSum (List.finRange n) = T.size :=
  varCountSum_eq_size (List.nodup_finRange n) (fun v => List.mem_finRange v) T


def neg {α : Type} : Formula α → Formula α
  | .lit v pol => .lit v (!pol)
  | .node op l r => .node op.dual l.neg r.neg

@[simp] theorem size_neg {α : Type} (T : Formula α) : T.neg.size = T.size := by
  induction T with
  | lit _ _ => rfl
  | node _ _ _ ihl ihr => simp [neg, size, ihl, ihr]

@[simp] theorem depth_neg {α : Type} (T : Formula α) : T.neg.depth = T.depth := by
  induction T with
  | lit _ _ => rfl
  | node _ _ _ ihl ihr => simp [neg, depth, ihl, ihr]

@[simp] theorem eval_neg {α : Type} (T : Formula α) (env : α → Bool) :
    T.neg.eval env = !(T.eval env) := by
  induction T with
  | lit v pol => simp [neg, eval]
  | node op l r ihl ihr => simp [neg, eval, ihl, ihr]

@[simp] theorem varCount_neg {α : Type} [DecidableEq α] (x : α) (T : Formula α) :
    T.neg.varCount x = T.varCount x := by
  induction T with
  | lit _ _ => rfl
  | node _ _ _ ihl ihr => simp [neg, varCount, ihl, ihr]


def dual {α : Type} : Formula α → Formula α
  | .lit v pol => .lit v pol
  | .node op l r => .node op.dual l.dual r.dual

@[simp] theorem size_dual {α : Type} (T : Formula α) : T.dual.size = T.size := by
  induction T with
  | lit _ _ => rfl
  | node _ _ _ ihl ihr => simp [dual, size, ihl, ihr]

@[simp] theorem depth_dual {α : Type} (T : Formula α) : T.dual.depth = T.depth := by
  induction T with
  | lit _ _ => rfl
  | node _ _ _ ihl ihr => simp [dual, depth, ihl, ihr]

@[simp] theorem eval_dual {α : Type} (T : Formula α) (env : α → Bool) :
    T.dual.eval env = !(T.eval (fun v => !(env v))) := by
  induction T with
  | lit v pol => simp [dual, eval]
  | node op l r ihl ihr => simp [dual, eval, ihl, ihr]

@[simp] theorem varCount_dual {α : Type} [DecidableEq α] (x : α) (T : Formula α) :
    T.dual.varCount x = T.varCount x := by
  induction T with
  | lit _ _ => rfl
  | node _ _ _ ihl ihr => simp [dual, varCount, ihl, ihr]


def mapVars {α β : Type} (φ : α → β) (flip : α → Bool) : Formula α → Formula β
  | .lit v pol => .lit (φ v) (if flip v then !pol else pol)
  | .node op l r => .node op (l.mapVars φ flip) (r.mapVars φ flip)

@[simp] theorem size_mapVars {α β : Type} (φ : α → β) (flip : α → Bool) (T : Formula α) :
    (T.mapVars φ flip).size = T.size := by
  induction T with
  | lit _ _ => rfl
  | node _ _ _ ihl ihr => simp [mapVars, size, ihl, ihr]

@[simp] theorem depth_mapVars {α β : Type} (φ : α → β) (flip : α → Bool) (T : Formula α) :
    (T.mapVars φ flip).depth = T.depth := by
  induction T with
  | lit _ _ => rfl
  | node _ _ _ ihl ihr => simp [mapVars, depth, ihl, ihr]

@[simp] theorem eval_mapVars {α β : Type} (φ : α → β) (flip : α → Bool) (T : Formula α)
    (env : β → Bool) :
    (T.mapVars φ flip).eval env = T.eval (fun v => if flip v then !(env (φ v)) else env (φ v)) := by
  induction T with
  | lit v pol =>
    simp only [mapVars, eval]
    cases h : flip v <;> simp
  | node op l r ihl ihr => simp [mapVars, eval, ihl, ihr]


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
  | lit v pol =>
    cases pol <;> simp [subst, size, hk v]
  | node op l r ihl ihr =>
    simp only [subst, size, Nat.add_mul]
    omega

theorem depth_subst_le {α β : Type} (sub : α → Formula β) (d : Nat)
    (hd : ∀ v, (sub v).depth ≤ d) (T : Formula α) :
    (T.subst sub).depth ≤ T.depth + d := by
  induction T with
  | lit v pol =>
    cases pol <;> simp [subst, depth, hd v]
  | node op l r ihl ihr =>
    simp only [subst, depth]
    have hl : l.depth ≤ max l.depth r.depth := Nat.le_max_left _ _
    have hr : r.depth ≤ max l.depth r.depth := Nat.le_max_right _ _
    omega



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

theorem varCount_restrict_le {α : Type} [DecidableEq α] (assign : α → Option Bool)
    (x : α) (T T' : Formula α) (h : T.restrict assign = .inr T') :
    T'.varCount x ≤ T.varCount x := by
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
      · cases h; have := ihr _ hr; simp [varCount]; omega
    · split at h
      · cases h
      · cases h; have := ihl _ hl; simp [varCount]; omega
    · cases h
      have := ihl _ hl; have := ihr _ hr; simp [varCount]; omega

theorem varCount_restrict_eq_zero_of_some {α : Type} [DecidableEq α] (assign : α → Option Bool)
    (x : α) (b : Bool) (hx : assign x = some b) (T T' : Formula α)
    (h : T.restrict assign = .inr T') :
    T'.varCount x = 0 := by
  induction T generalizing T' with
  | lit v pol =>
    simp only [restrict] at h
    cases ha : assign v <;> simp [ha] at h
    subst h
    simp only [varCount]
    split
    · rename_i hv; subst hv; rw [hx] at ha; cases ha
    · rfl
  | node op l r ihl ihr =>
    simp only [restrict] at h
    cases hl : l.restrict assign <;> cases hr : r.restrict assign <;> simp [hl, hr] at h
    · split at h
      · cases h
      · cases h; exact ihr _ hr
    · split at h
      · cases h
      · cases h; exact ihl _ hl
    · cases h
      simp [varCount, ihl _ hl, ihr _ hr]

theorem size_restrict_le {α : Type} (assign : α → Option Bool)
    (T T' : Formula α) (h : T.restrict assign = .inr T') :
    T'.size ≤ T.size := by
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
      · cases h; have := ihr _ hr; simp [size]; omega
    · split at h
      · cases h
      · cases h; have := ihl _ hl; simp [size]; omega
    · cases h
      have := ihl _ hl; have := ihr _ hr; simp [size]; omega


def singleAssign {α : Type} [DecidableEq α] (v : α) (b : Bool) : α → Option Bool :=
  fun x => if x = v then some b else none


def updateEnv {α : Type} [DecidableEq α] (env : α → Bool) (v : α) (b : Bool) : α → Bool :=
  fun x => if x = v then b else env x

@[simp] theorem applyAssign_singleAssign {α : Type} [DecidableEq α]
    (v : α) (b : Bool) (env : α → Bool) :
    applyAssign (singleAssign v b) env = updateEnv env v b := by
  funext x
  simp only [applyAssign, singleAssign, updateEnv]
  split <;> rfl


def constFormula {α : Type} (x₀ : α) : Bool → Formula α
  | false => .node .and (.lit x₀ true) (.lit x₀ false)
  | true  => .node .or  (.lit x₀ true) (.lit x₀ false)

@[simp] theorem eval_constFormula {α : Type} (x₀ : α) (b : Bool) (env : α → Bool) :
    (constFormula x₀ b).eval env = b := by
  cases b <;> cases h : env x₀ <;> simp [constFormula, eval, GateOp.eval, evalLit, h]

@[simp] theorem size_constFormula {α : Type} (x₀ : α) (b : Bool) :
    (constFormula x₀ b).size = 2 := by
  cases b <;> rfl

end Formula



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


def HasFormula {α : Type} (f : (α → Bool) → Bool) : Prop :=
  ∃ T : Formula α, T.eval = f


def IsConstant {α : Type} (f : (α → Bool) → Bool) : Prop :=
  ∃ b : Bool, ∀ env, f env = b


noncomputable def formulaSize {α : Type} (f : (α → Bool) → Bool) : Nat :=
  open Classical in
  if h : HasFormula f then
    natMin (fun s => ∃ T : Formula α, T.eval = f ∧ T.size = s)
      (let ⟨T, hT⟩ := h; ⟨T.size, T, hT, rfl⟩)
  else 0


noncomputable def formulaSizeStar {α : Type} (f : (α → Bool) → Bool) : Nat :=
  open Classical in
  if IsConstant f then 0 else formulaSize f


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

theorem formulaSize_pos {α : Type} {f : (α → Bool) → Bool} (hf : HasFormula f) :
    1 ≤ formulaSize f := by
  rcases exists_min_formula hf with ⟨T, _, hsz⟩
  rw [← hsz]; exact T.size_pos

theorem formulaSize_eq_of {α : Type} {f : (α → Bool) → Bool} {m : Nat}
    (hle : formulaSize f ≤ m) (hge : ∀ T : Formula α, T.eval = f → m ≤ T.size)
    (hf : HasFormula f) : formulaSize f = m := by
  rcases exists_min_formula hf with ⟨T, hT, hsz⟩
  have := hge T hT
  omega

theorem formulaDepth_le {α : Type} {f : (α → Bool) → Bool} (T : Formula α) (hT : T.eval = f) :
    formulaDepth f ≤ T.depth := by
  have hf : HasFormula f := ⟨T, hT⟩
  simp only [formulaDepth, hf, ↓reduceDIte]
  exact natMin_le _ _ ⟨T, hT, rfl⟩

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

theorem formulaSizeStar_eq_of_not_const {α : Type} {f : (α → Bool) → Bool} (hnc : ¬ IsConstant f) :
    formulaSizeStar f = formulaSize f := by
  simp [formulaSizeStar, hnc]

theorem formulaSizeStar_eq_zero_of_const {α : Type} {f : (α → Bool) → Bool} (hc : IsConstant f) :
    formulaSizeStar f = 0 := by
  simp [formulaSizeStar, hc]

theorem formulaSizeStar_le {α : Type} {f : (α → Bool) → Bool} (T : Formula α) (hT : T.eval = f) :
    formulaSizeStar f ≤ T.size := by
  by_cases hc : IsConstant f
  · simp [formulaSizeStar, hc]
  · simp [formulaSizeStar, hc]; exact formulaSize_le T hT

theorem formulaSizeStar_le_formulaSize {α : Type} (f : (α → Bool) → Bool) :
    formulaSizeStar f ≤ formulaSize f := by
  by_cases hc : IsConstant f
  · simp [formulaSizeStar, hc]
  · simp [formulaSizeStar, hc]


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




def blockIdx {n m : Nat} (i : Fin n) (j : Fin m) : Fin (n * m) :=
  ⟨i.val * m + j.val, by
    have h1 : (i.val + 1) * m ≤ n * m := Nat.mul_le_mul_right m i.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega⟩


def comp {n m : Nat} (f : (Fin n → Bool) → Bool) (g : (Fin m → Bool) → Bool) :
    (Fin (n * m) → Bool) → Bool :=
  fun env => f (fun i => g (fun j => env (blockIdx i j)))


def DependsOn {α : Type} [DecidableEq α] (f : (α → Bool) → Bool) (i : α) : Prop :=
  ∃ env : α → Bool, f (Formula.updateEnv env i false) ≠ f (Formula.updateEnv env i true)


def DependsOnAll {α : Type} [DecidableEq α] (f : (α → Bool) → Bool) : Prop :=
  ∀ i : α, DependsOn f i


def fnDual {α : Type} (f : (α → Bool) → Bool) : (α → Bool) → Bool :=
  fun env => !(f (fun v => !(env v)))


def fnNeg {α : Type} (f : (α → Bool) → Bool) : (α → Bool) → Bool :=
  fun env => !(f env)


def fnRestrict {α : Type} (assign : α → Option Bool) (f : (α → Bool) → Bool) : (α → Bool) → Bool :=
  fun env => f (Formula.applyAssign assign env)




@[inline] def maj3Val (a b c : Bool) : Bool :=
  (a && b) || (c && (a || b))

theorem maj3Val_sym12 (a b c : Bool) : maj3Val a b c = maj3Val b a c := by
  cases a <;> cases b <;> cases c <;> rfl

theorem maj3Val_sym23 (a b c : Bool) : maj3Val a b c = maj3Val a c b := by
  cases a <;> cases b <;> cases c <;> rfl

theorem maj3Val_sym13 (a b c : Bool) : maj3Val a b c = maj3Val c b a := by
  cases a <;> cases b <;> cases c <;> rfl

theorem maj3Val_dual (a b c : Bool) : !maj3Val (!a) (!b) (!c) = maj3Val a b c := by
  cases a <;> cases b <;> cases c <;> rfl

def maj3 : (Fin 3 → Bool) → Bool :=
  fun x => maj3Val (x 0) (x 1) (x 2)

def xor2 : (Fin 2 → Bool) → Bool :=
  fun x => x 0 != x 1

def and2 : (Fin 2 → Bool) → Bool :=
  fun x => x 0 && x 1

def or2 : (Fin 2 → Bool) → Bool :=
  fun x => x 0 || x 1

def ip4 : (Fin 4 → Bool) → Bool :=
  comp xor2 and2

def q4 : (Fin 4 → Bool) → Bool :=
  fun x => maj3Val (x 0) (x 1) (x 2 != x 3)

def m5 : (Fin 5 → Bool) → Bool :=
  fun x => maj3Val (x 0) (x 1 != x 2) (x 3 != x 4)

def j4 : (Fin 4 → Bool) → Bool :=
  fun x => maj3Val (x 0) (x 1) (x 2 && x 3)

def j5 : (Fin 5 → Bool) → Bool :=
  fun x => maj3Val (x 0) (x 1) (maj3Val (x 2) (x 3) (x 4))

def j6 : (Fin 6 → Bool) → Bool :=
  fun x => maj3Val (x 0) (x 1 && x 2) (maj3Val (x 3) (x 4) (x 5))

def j7aa : (Fin 7 → Bool) → Bool :=
  fun x => maj3Val (x 0 && x 1) (x 2 && x 3) (maj3Val (x 4) (x 5) (x 6))

def j7ao : (Fin 7 → Bool) → Bool :=
  fun x => maj3Val (x 0 && x 1) (x 2 || x 3) (maj3Val (x 4) (x 5) (x 6))

def k7 : (Fin 7 → Bool) → Bool :=
  fun x => maj3Val (x 0) (maj3Val (x 1) (x 2) (x 3)) (maj3Val (x 4) (x 5) (x 6))

def f8 : (Fin 8 → Bool) → Bool :=
  fun x => maj3Val (x 0 && x 1) (maj3Val (x 2) (x 3) (x 4)) (maj3Val (x 5) (x 6) (x 7))

def r9 : (Fin 9 → Bool) → Bool :=
  comp maj3 maj3

end Maj3FormulaSize
