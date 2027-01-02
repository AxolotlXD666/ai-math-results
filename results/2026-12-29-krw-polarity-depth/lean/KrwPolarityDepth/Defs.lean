module

@[expose] public section

namespace KrwPolarityDepth

/-!
# Core Definitions for Standard & Monotone De Morgan Formulas, Polarity Counts, and Targets

Zero external dependencies (pure Lean 4 `v4.37.0-rc1`).
-/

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

/-- Absorbing constant of a binary gate (`false` for `∧`, `true` for `∨`). -/
def absorb : GateOp → Bool
  | .and => false
  | .or  => true

/-- Neutral constant of a binary gate (`true` for `∧`, `false` for `∨`). -/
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
@[simp] theorem evalLit_not_val (pol b : Bool) : evalLit pol (!b) = !(evalLit pol b) := by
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

/-- A formula is monotone iff every leaf has positive polarity (`pol = true`). -/
def isMonotone {α : Type} : Formula α → Bool
  | .lit _ pol => pol
  | .node _ l r => l.isMonotone && r.isMonotone

/-- Total number of positive leaves (`pol = true`) in `T`. -/
def posCount {α : Type} : Formula α → Nat
  | .lit _ true  => 1
  | .lit _ false => 0
  | .node _ l r  => l.posCount + r.posCount

/-- Total number of negative leaves (`pol = false`) in `T`. -/
def negCount {α : Type} : Formula α → Nat
  | .lit _ true  => 0
  | .lit _ false => 1
  | .node _ l r  => l.negCount + r.negCount

/-- Number of positive leaves labeled with variable `x`. -/
def posCountVar {α : Type} [DecidableEq α] (x : α) : Formula α → Nat
  | .lit v pol  => if v = x ∧ pol = true then 1 else 0
  | .node _ l r => l.posCountVar x + r.posCountVar x

/-- Number of negative leaves labeled with variable `x`. -/
def negCountVar {α : Type} [DecidableEq α] (x : α) : Formula α → Nat
  | .lit v pol  => if v = x ∧ pol = false then 1 else 0
  | .node _ l r => l.negCountVar x + r.negCountVar x

/-- Total number of leaves labeled with variable `x` (positive or negative). -/
def varCount {α : Type} [DecidableEq α] (x : α) : Formula α → Nat
  | .lit v _    => if v = x then 1 else 0
  | .node _ l r => l.varCount x + r.varCount x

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

theorem posCount_add_negCount {α : Type} (T : Formula α) :
    T.posCount + T.negCount = T.size := by
  induction T with
  | lit _ pol => cases pol <;> rfl
  | node _ _ _ ihl ihr => simp [posCount, negCount, size]; omega

theorem posCount_le_size {α : Type} (T : Formula α) : T.posCount ≤ T.size := by
  have := posCount_add_negCount T; omega

theorem negCount_le_size {α : Type} (T : Formula α) : T.negCount ≤ T.size := by
  have := posCount_add_negCount T; omega

theorem posCountVar_add_negCountVar {α : Type} [DecidableEq α] (x : α) (T : Formula α) :
    T.posCountVar x + T.negCountVar x = T.varCount x := by
  induction T with
  | lit v pol =>
    simp only [posCountVar, negCountVar, varCount]
    by_cases h : v = x <;> cases pol <;> simp [h]
  | node _ _ _ ihl ihr =>
    simp only [posCountVar, negCountVar, varCount]; omega

theorem posCount_eq_size_of_isMonotone {α : Type} (T : Formula α) (hm : T.isMonotone = true) :
    T.posCount = T.size := by
  induction T with
  | lit _ pol => simp [isMonotone] at hm; subst hm; rfl
  | node _ l r ihl ihr =>
    simp only [isMonotone, Bool.and_eq_true] at hm
    simp [posCount, size, ihl hm.1, ihr hm.2]

theorem isMonotone_of_negCount_zero {α : Type} (T : Formula α) (h : T.negCount = 0) :
    T.isMonotone = true := by
  induction T with
  | lit _ pol => cases pol <;> simp [negCount, isMonotone] at h ⊢
  | node _ l r ihl ihr =>
    simp only [negCount] at h
    simp [isMonotone, ihl (by omega), ihr (by omega)]

/-- Sum of `varCount` over a list of variables. -/
def varCountSum {α : Type} [DecidableEq α] (xs : List α) (T : Formula α) : Nat :=
  (xs.map (fun x => T.varCount x)).sum

/-- Sum of `posCountVar` over a list of variables. -/
def posCountSum {α : Type} [DecidableEq α] (xs : List α) (T : Formula α) : Nat :=
  (xs.map (fun x => T.posCountVar x)).sum

/-- Sum of `negCountVar` over a list of variables. -/
def negCountSum {α : Type} [DecidableEq α] (xs : List α) (T : Formula α) : Nat :=
  (xs.map (fun x => T.negCountVar x)).sum

theorem varCountSum_cons {α : Type} [DecidableEq α] (x : α) (xs : List α) (T : Formula α) :
    T.varCountSum (x :: xs) = T.varCount x + T.varCountSum xs := rfl

theorem posCountSum_cons {α : Type} [DecidableEq α] (x : α) (xs : List α) (T : Formula α) :
    T.posCountSum (x :: xs) = T.posCountVar x + T.posCountSum xs := rfl

theorem negCountSum_cons {α : Type} [DecidableEq α] (x : α) (xs : List α) (T : Formula α) :
    T.negCountSum (x :: xs) = T.negCountVar x + T.negCountSum xs := rfl

theorem varCountSum_append {α : Type} [DecidableEq α] (xs ys : List α) (T : Formula α) :
    T.varCountSum (xs ++ ys) = T.varCountSum xs + T.varCountSum ys := by
  simp [varCountSum, List.map_append, List.sum_append]

theorem posCountSum_append {α : Type} [DecidableEq α] (xs ys : List α) (T : Formula α) :
    T.posCountSum (xs ++ ys) = T.posCountSum xs + T.posCountSum ys := by
  simp [posCountSum, List.map_append, List.sum_append]

theorem negCountSum_append {α : Type} [DecidableEq α] (xs ys : List α) (T : Formula α) :
    T.negCountSum (xs ++ ys) = T.negCountSum xs + T.negCountSum ys := by
  simp [negCountSum, List.map_append, List.sum_append]

theorem varCountSum_node {α : Type} [DecidableEq α] (xs : List α) (op : GateOp) (l r : Formula α) :
    (Formula.node op l r).varCountSum xs = l.varCountSum xs + r.varCountSum xs := by
  induction xs with
  | nil => simp [varCountSum]
  | cons x xs ih => simp only [varCountSum_cons, varCount]; omega

theorem posCountSum_node {α : Type} [DecidableEq α] (xs : List α) (op : GateOp) (l r : Formula α) :
    (Formula.node op l r).posCountSum xs = l.posCountSum xs + r.posCountSum xs := by
  induction xs with
  | nil => simp [posCountSum]
  | cons x xs ih => simp only [posCountSum_cons, posCountVar]; omega

theorem negCountSum_node {α : Type} [DecidableEq α] (xs : List α) (op : GateOp) (l r : Formula α) :
    (Formula.node op l r).negCountSum xs = l.negCountSum xs + r.negCountSum xs := by
  induction xs with
  | nil => simp [negCountSum]
  | cons x xs ih => simp only [negCountSum_cons, negCountVar]; omega

theorem posCountSum_add_negCountSum {α : Type} [DecidableEq α] (xs : List α) (T : Formula α) :
    T.posCountSum xs + T.negCountSum xs = T.varCountSum xs := by
  induction xs with
  | nil => simp [posCountSum, negCountSum, varCountSum]
  | cons x xs ih =>
    simp only [posCountSum_cons, negCountSum_cons, varCountSum_cons]
    have := posCountVar_add_negCountVar x T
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
    · subst hvx; simp [hx]
    · simp [hvx]

theorem posCountSum_lit_of_nodup {α : Type} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
    (v : α) (pol : Bool) :
    (Formula.lit v pol).posCountSum xs = if v ∈ xs ∧ pol = true then 1 else 0 := by
  induction xs with
  | nil => simp [posCountSum]
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hx, hnd'⟩
    simp only [posCountSum_cons, posCountVar, ih hnd']
    by_cases hvx : v = x <;> cases pol <;> simp [hvx, hx]

theorem varCountSum_le_size_of_nodup {α : Type} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
    (T : Formula α) : T.varCountSum xs ≤ T.size := by
  induction T with
  | lit v pol => rw [varCountSum_lit_of_nodup hnd]; simp [size]; split <;> omega
  | node op l r ihl ihr => rw [varCountSum_node]; simp [size]; omega

theorem posCountSum_le_posCount_of_nodup {α : Type} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
    (T : Formula α) : T.posCountSum xs ≤ T.posCount := by
  induction T with
  | lit v pol =>
    rw [posCountSum_lit_of_nodup hnd]
    cases pol <;> simp [posCount]
    split <;> omega
  | node op l r ihl ihr => rw [posCountSum_node]; simp [posCount]; omega

theorem varCountSum_eq_size {α : Type} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
    (hfull : ∀ v : α, v ∈ xs) (T : Formula α) : T.varCountSum xs = T.size := by
  induction T with
  | lit v pol => rw [varCountSum_lit_of_nodup hnd]; simp [hfull v, size]
  | node op l r ihl ihr => rw [varCountSum_node, ihl, ihr]; rfl

theorem posCountSum_eq_posCount {α : Type} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
    (hfull : ∀ v : α, v ∈ xs) (T : Formula α) : T.posCountSum xs = T.posCount := by
  induction T with
  | lit v pol =>
    rw [posCountSum_lit_of_nodup hnd]
    cases pol <;> simp [hfull v, posCount]
  | node op l r ihl ihr => rw [posCountSum_node, ihl, ihr]; rfl

theorem varCountSum_finRange {n : Nat} (T : Formula (Fin n)) :
    T.varCountSum (List.finRange n) = T.size :=
  varCountSum_eq_size (List.nodup_finRange n) (fun v => List.mem_finRange v) T

theorem posCountSum_finRange {n : Nat} (T : Formula (Fin n)) :
    T.posCountSum (List.finRange n) = T.posCount :=
  posCountSum_eq_posCount (List.nodup_finRange n) (fun v => List.mem_finRange v) T

/-- Logical negation of a formula tree (pushes `¬` to leaves; swaps `posCount ↔ negCount`). -/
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

@[simp] theorem posCount_neg {α : Type} (T : Formula α) : T.neg.posCount = T.negCount := by
  induction T with
  | lit _ pol => cases pol <;> rfl
  | node _ _ _ ihl ihr => simp [neg, posCount, negCount, ihl, ihr]

@[simp] theorem negCount_neg {α : Type} (T : Formula α) : T.neg.negCount = T.posCount := by
  induction T with
  | lit _ pol => cases pol <;> rfl
  | node _ _ _ ihl ihr => simp [neg, posCount, negCount, ihl, ihr]

@[simp] theorem posCountVar_neg {α : Type} [DecidableEq α] (x : α) (T : Formula α) :
    T.neg.posCountVar x = T.negCountVar x := by
  induction T with
  | lit v pol => cases pol <;> simp [neg, posCountVar, negCountVar]
  | node _ _ _ ihl ihr => simp [neg, posCountVar, negCountVar, ihl, ihr]

/-- Boolean dual of a formula tree (swaps `∧ ↔ ∨`, keeps leaf polarities unchanged). -/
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

@[simp] theorem isMonotone_dual {α : Type} (T : Formula α) : T.dual.isMonotone = T.isMonotone := by
  induction T with
  | lit _ _ => rfl
  | node _ _ _ ihl ihr => simp [dual, isMonotone, ihl, ihr]

@[simp] theorem posCount_dual {α : Type} (T : Formula α) : T.dual.posCount = T.posCount := by
  induction T with
  | lit _ pol => cases pol <;> rfl
  | node _ _ _ ihl ihr => simp [dual, posCount, ihl, ihr]

@[simp] theorem eval_dual {α : Type} (T : Formula α) (env : α → Bool) :
    T.dual.eval env = !(T.eval (fun v => !(env v))) := by
  induction T with
  | lit v pol => simp [dual, eval]
  | node op l r ihl ihr => simp [dual, eval, ihl, ihr]

/-- Variable renaming and optional per-variable polarity flip. -/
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

@[simp] theorem posCount_mapVars_noFlip {α β : Type} (φ : α → β) (T : Formula α) :
    (T.mapVars φ (fun _ => false)).posCount = T.posCount := by
  induction T with
  | lit _ pol => cases pol <;> rfl
  | node _ _ _ ihl ihr => simp [mapVars, posCount, ihl, ihr]

@[simp] theorem isMonotone_mapVars_noFlip {α β : Type} (φ : α → β) (T : Formula α) :
    (T.mapVars φ (fun _ => false)).isMonotone = T.isMonotone := by
  induction T with
  | lit _ _ => rfl
  | node _ _ _ ihl ihr => simp [mapVars, isMonotone, ihl, ihr]

@[simp] theorem eval_mapVars {α β : Type} (φ : α → β) (flip : α → Bool) (T : Formula α)
    (env : β → Bool) :
    (T.mapVars φ flip).eval env =
      T.eval (fun v => if flip v then !(env (φ v)) else env (φ v)) := by
  induction T with
  | lit v pol =>
    simp only [mapVars, eval]
    cases h : flip v <;> simp
  | node op l r ihl ihr => simp [mapVars, eval, ihl, ihr]

/-- Substitute each variable `v` by a formula `sub v` (using `neg` for negated literals). -/
def subst {α β : Type} (sub : α → Formula β) : Formula α → Formula β
  | .lit v true  => sub v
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

theorem posCount_subst_le_of_isMonotone {α β : Type} (sub : α → Formula β) (k : Nat)
    (hk : ∀ v, (sub v).posCount ≤ k) (T : Formula α) (hm : T.isMonotone = true) :
    (T.subst sub).posCount ≤ T.size * k := by
  induction T with
  | lit v pol =>
    simp [isMonotone] at hm; subst hm
    simp [subst, size, hk v]
  | node op l r ihl ihr =>
    simp only [isMonotone, Bool.and_eq_true] at hm
    simp only [subst, posCount, size, Nat.add_mul]
    have hl := ihl hm.1
    have hr := ihr hm.2
    omega

theorem depth_subst_le {α β : Type} (sub : α → Formula β) (d : Nat)
    (hd : ∀ v, (sub v).depth ≤ d) (T : Formula α) :
    (T.subst sub).depth ≤ T.depth + d := by
  induction T with
  | lit v pol => cases pol <;> simp [subst, depth, hd v]
  | node op l r ihl ihr =>
    simp only [subst, depth]
    have hl : l.depth ≤ max l.depth r.depth := Nat.le_max_left _ _
    have hr : r.depth ≤ max l.depth r.depth := Nat.le_max_right _ _
    omega

theorem isMonotone_subst {α β : Type} (sub : α → Formula β)
    (hsub : ∀ v, (sub v).isMonotone = true) (T : Formula α) (hm : T.isMonotone = true) :
    (T.subst sub).isMonotone = true := by
  induction T with
  | lit v pol =>
    simp [isMonotone] at hm; subst hm
    exact hsub v
  | node op l r ihl ihr =>
    simp only [isMonotone, Bool.and_eq_true] at hm
    simp [subst, isMonotone, ihl hm.1, ihr hm.2]

/-- Pure syntactic constant propagation for a partial assignment `assign : α → Option Bool`. -/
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
      | inl c => rw [hr] at ihr; simp [ihl, ihr]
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
        rw [hr] at ihr; simp [eval, ihl, ihr]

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
    · split at h <;> cases h
      have := ihr _ hr; simp [varCount]; omega
    · split at h <;> cases h
      have := ihl _ hl; simp [varCount]; omega
    · cases h; have := ihl _ hl; have := ihr _ hr; simp [varCount]; omega

theorem posCountVar_restrict_le {α : Type} [DecidableEq α] (assign : α → Option Bool)
    (x : α) (T T' : Formula α) (h : T.restrict assign = .inr T') :
    T'.posCountVar x ≤ T.posCountVar x := by
  induction T generalizing T' with
  | lit v pol =>
    simp only [restrict] at h
    cases ha : assign v <;> simp [ha] at h
    subst h; exact Nat.le_refl _
  | node op l r ihl ihr =>
    simp only [restrict] at h
    cases hl : l.restrict assign <;> cases hr : r.restrict assign <;> simp [hl, hr] at h
    · split at h <;> cases h
      have := ihr _ hr; simp [posCountVar]; omega
    · split at h <;> cases h
      have := ihl _ hl; simp [posCountVar]; omega
    · cases h; have := ihl _ hl; have := ihr _ hr; simp [posCountVar]; omega

theorem negCountVar_restrict_le {α : Type} [DecidableEq α] (assign : α → Option Bool)
    (x : α) (T T' : Formula α) (h : T.restrict assign = .inr T') :
    T'.negCountVar x ≤ T.negCountVar x := by
  induction T generalizing T' with
  | lit v pol =>
    simp only [restrict] at h
    cases ha : assign v <;> simp [ha] at h
    subst h; exact Nat.le_refl _
  | node op l r ihl ihr =>
    simp only [restrict] at h
    cases hl : l.restrict assign <;> cases hr : r.restrict assign <;> simp [hl, hr] at h
    · split at h <;> cases h
      have := ihr _ hr; simp [negCountVar]; omega
    · split at h <;> cases h
      have := ihl _ hl; simp [negCountVar]; omega
    · cases h; have := ihl _ hl; have := ihr _ hr; simp [negCountVar]; omega

theorem varCount_restrict_eq_zero_of_some {α : Type} [DecidableEq α] (assign : α → Option Bool)
    (x : α) (b : Bool) (hx : assign x = some b) (T T' : Formula α)
    (h : T.restrict assign = .inr T') :
    T'.varCount x = 0 := by
  induction T generalizing T' with
  | lit v pol =>
    simp only [restrict] at h
    cases ha : assign v <;> simp [ha] at h
    subst h; simp only [varCount]
    split
    · rename_i hv; subst hv; rw [hx] at ha; cases ha
    · rfl
  | node op l r ihl ihr =>
    simp only [restrict] at h
    cases hl : l.restrict assign <;> cases hr : r.restrict assign <;> simp [hl, hr] at h
    · split at h <;> cases h; exact ihr _ hr
    · split at h <;> cases h; exact ihl _ hl
    · cases h; simp [varCount, ihl _ hl, ihr _ hr]

theorem posCount_restrict_le {α : Type} (assign : α → Option Bool)
    (T T' : Formula α) (h : T.restrict assign = .inr T') :
    T'.posCount ≤ T.posCount := by
  induction T generalizing T' with
  | lit v pol =>
    simp only [restrict] at h
    cases ha : assign v <;> simp [ha] at h
    subst h; exact Nat.le_refl _
  | node op l r ihl ihr =>
    simp only [restrict] at h
    cases hl : l.restrict assign <;> cases hr : r.restrict assign <;> simp [hl, hr] at h
    · split at h <;> cases h; have := ihr _ hr; simp [posCount]; omega
    · split at h <;> cases h; have := ihl _ hl; simp [posCount]; omega
    · cases h; have := ihl _ hl; have := ihr _ hr; simp [posCount]; omega

theorem negCount_restrict_le {α : Type} (assign : α → Option Bool)
    (T T' : Formula α) (h : T.restrict assign = .inr T') :
    T'.negCount ≤ T.negCount := by
  induction T generalizing T' with
  | lit v pol =>
    simp only [restrict] at h
    cases ha : assign v <;> simp [ha] at h
    subst h; exact Nat.le_refl _
  | node op l r ihl ihr =>
    simp only [restrict] at h
    cases hl : l.restrict assign <;> cases hr : r.restrict assign <;> simp [hl, hr] at h
    · split at h <;> cases h; have := ihr _ hr; simp [negCount]; omega
    · split at h <;> cases h; have := ihl _ hl; simp [negCount]; omega
    · cases h; have := ihl _ hl; have := ihr _ hr; simp [negCount]; omega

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
    · split at h <;> cases h; have := ihr _ hr; simp [size]; omega
    · split at h <;> cases h; have := ihl _ hl; simp [size]; omega
    · cases h; have := ihl _ hl; have := ihr _ hr; simp [size]; omega

theorem depth_restrict_le {α : Type} (assign : α → Option Bool)
    (T T' : Formula α) (h : T.restrict assign = .inr T') :
    T'.depth ≤ T.depth := by
  induction T generalizing T' with
  | lit v pol =>
    simp only [restrict] at h
    cases ha : assign v <;> simp [ha] at h
    subst h; exact Nat.le_refl _
  | node op l r ihl ihr =>
    simp only [restrict] at h
    cases hl : l.restrict assign <;> cases hr : r.restrict assign <;> simp [hl, hr] at h
    · split at h <;> cases h; have := ihr _ hr; simp [depth]; omega
    · split at h <;> cases h; have := ihl _ hl; simp [depth]; omega
    · cases h; have := ihl _ hl; have := ihr _ hr; simp [depth]; omega

theorem isMonotone_restrict {α : Type} (assign : α → Option Bool)
    (T T' : Formula α) (hm : T.isMonotone = true) (h : T.restrict assign = .inr T') :
    T'.isMonotone = true := by
  induction T generalizing T' with
  | lit v pol =>
    simp only [restrict] at h
    cases ha : assign v <;> simp [ha] at h
    subst h; exact hm
  | node op l r ihl ihr =>
    simp only [isMonotone, Bool.and_eq_true] at hm
    simp only [restrict] at h
    cases hl : l.restrict assign <;> cases hr : r.restrict assign <;> simp [hl, hr] at h
    · split at h <;> cases h; exact ihr _ hm.2 hr
    · split at h <;> cases h; exact ihl _ hm.1 hl
    · cases h; simp [isMonotone, ihl _ hm.1 hl, ihr _ hm.2 hr]

/-- Single-variable partial assignment `v := b`. -/
def singleAssign {α : Type} [DecidableEq α] (v : α) (b : Bool) : α → Option Bool :=
  fun x => if x = v then some b else none

/-- Single-variable environment update `env[v := b]`. -/
def updateEnv {α : Type} [DecidableEq α] (env : α → Bool) (v : α) (b : Bool) : α → Bool :=
  fun x => if x = v then b else env x

@[simp] theorem applyAssign_singleAssign {α : Type} [DecidableEq α]
    (v : α) (b : Bool) (env : α → Bool) :
    applyAssign (singleAssign v b) env = updateEnv env v b := by
  funext x; simp only [applyAssign, singleAssign, updateEnv]; split <;> rfl

/-- Constant formula on any inhabited variable type (size 2). -/
def constFormula {α : Type} (x₀ : α) : Bool → Formula α
  | false => .node .and (.lit x₀ true) (.lit x₀ false)
  | true  => .node .or  (.lit x₀ true) (.lit x₀ false)

@[simp] theorem eval_constFormula {α : Type} (x₀ : α) (b : Bool) (env : α → Bool) :
    (constFormula x₀ b).eval env = b := by
  cases b <;> cases h : env x₀ <;> simp [constFormula, eval, GateOp.eval, evalLit, h]

/-- Monotone evaluation is monotone in the input environment. -/
theorem eval_mono_of_isMonotone {α : Type} (T : Formula α) (hm : T.isMonotone = true)
    {env₁ env₂ : α → Bool} (hle : ∀ v, env₁ v = true → env₂ v = true) :
    T.eval env₁ = true → T.eval env₂ = true := by
  induction T with
  | lit v pol =>
    simp [isMonotone] at hm; subst hm
    simpa [eval] using hle v
  | node op l r ihl ihr =>
    simp only [isMonotone, Bool.and_eq_true] at hm
    exact GateOp.eval_mono (ihl hm.1) (ihr hm.2)

end Formula

/-! ## Well-ordering helper on `Nat` and complexity measures `L`, `d`, `L_m`, `d_m`, `L^+`, `L^{+*}` -/

theorem exists_min_nat (P : Nat → Prop) :
    ∀ k, P k → ∃ m, P m ∧ ∀ j, P j → m ≤ j := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases h : ∃ j, j < k ∧ P j
    · rcases h with ⟨j, hjlt, hj⟩; exact ih j hjlt hj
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

/-- Representability by a standard De Morgan formula. -/
def HasFormula {α : Type} (f : (α → Bool) → Bool) : Prop :=
  ∃ T : Formula α, T.eval = f

/-- Representability by a monotone (negation-free) De Morgan formula. -/
def HasMonoFormula {α : Type} (f : (α → Bool) → Bool) : Prop :=
  ∃ T : Formula α, T.isMonotone = true ∧ T.eval = f

/-- Constant Boolean function. -/
def IsConstant {α : Type} (f : (α → Bool) → Bool) : Prop :=
  ∃ b : Bool, ∀ env, f env = b

/-- Exact minimum standard De Morgan formula size `L(f)`. -/
noncomputable def formulaSize {α : Type} (f : (α → Bool) → Bool) : Nat :=
  open Classical in
  if h : HasFormula f then
    natMin (fun s => ∃ T : Formula α, T.eval = f ∧ T.size = s)
      (let ⟨T, hT⟩ := h; ⟨T.size, T, hT, rfl⟩)
  else 0

/-- Exact minimum binary-gate formula depth `d(f)` (= `D^KW(f)`). -/
noncomputable def formulaDepth {α : Type} (f : (α → Bool) → Bool) : Nat :=
  open Classical in
  if h : HasFormula f then
    natMin (fun d => ∃ T : Formula α, T.eval = f ∧ T.depth = d)
      (let ⟨T, hT⟩ := h; ⟨T.depth, T, hT, rfl⟩)
  else 0

/-- Exact minimum monotone De Morgan formula size `L_m(f)`. -/
noncomputable def monoFormulaSize {α : Type} (f : (α → Bool) → Bool) : Nat :=
  open Classical in
  if h : HasMonoFormula f then
    natMin (fun s => ∃ T : Formula α, T.isMonotone = true ∧ T.eval = f ∧ T.size = s)
      (let ⟨T, hm, hT⟩ := h; ⟨T.size, T, hm, hT, rfl⟩)
  else 0

/-- Exact minimum monotone De Morgan formula depth `d_m(f)`. -/
noncomputable def monoFormulaDepth {α : Type} (f : (α → Bool) → Bool) : Nat :=
  open Classical in
  if h : HasMonoFormula f then
    natMin (fun d => ∃ T : Formula α, T.isMonotone = true ∧ T.eval = f ∧ T.depth = d)
      (let ⟨T, hm, hT⟩ := h; ⟨T.depth, T, hm, hT, rfl⟩)
  else 0

/-- Exact positive-leaf complexity `L^+(f)`: minimum number of positive literals `+x`
    over all (unbounded-size) non-monotone De Morgan formulas computing `f`. -/
noncomputable def L_plus {α : Type} (f : (α → Bool) → Bool) : Nat :=
  open Classical in
  if h : HasFormula f then
    natMin (fun p => ∃ T : Formula α, T.eval = f ∧ T.posCount = p)
      (let ⟨T, hT⟩ := h; ⟨T.posCount, T, hT, rfl⟩)
  else 0

/-- Auxiliary positive-leaf complexity `L^{+*}(f)`: `0` on constants, `L^+(f)` on non-constants. -/
noncomputable def L_plus_star {α : Type} (f : (α → Bool) → Bool) : Nat :=
  open Classical in
  if IsConstant f then 0 else L_plus f

theorem formulaSize_le {α : Type} {f : (α → Bool) → Bool} (T : Formula α) (hT : T.eval = f) :
    formulaSize f ≤ T.size := by
  have hf : HasFormula f := ⟨T, hT⟩
  simp only [formulaSize, hf, ↓reduceDIte]
  exact natMin_le _ _ ⟨T, hT, rfl⟩

theorem exists_min_formula {α : Type} {f : (α → Bool) → Bool} (hf : HasFormula f) :
    ∃ T : Formula α, T.eval = f ∧ T.size = formulaSize f := by
  simp only [formulaSize, hf, ↓reduceDIte]
  exact natMin_spec (fun s => ∃ T : Formula α, T.eval = f ∧ T.size = s) _

theorem formulaSize_eq_of {α : Type} {f : (α → Bool) → Bool} {m : Nat}
    (hle : formulaSize f ≤ m) (hge : ∀ T : Formula α, T.eval = f → m ≤ T.size)
    (hf : HasFormula f) : formulaSize f = m := by
  rcases exists_min_formula hf with ⟨T, hT, hsz⟩
  have := hge T hT; omega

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
  rw [hd] at h2; omega

theorem monoFormulaSize_le {α : Type} {f : (α → Bool) → Bool}
    (T : Formula α) (hm : T.isMonotone = true) (hT : T.eval = f) :
    monoFormulaSize f ≤ T.size := by
  have hf : HasMonoFormula f := ⟨T, hm, hT⟩
  simp only [monoFormulaSize, hf, ↓reduceDIte]
  exact natMin_le _ _ ⟨T, hm, hT, rfl⟩

theorem exists_min_mono_formula {α : Type} {f : (α → Bool) → Bool} (hf : HasMonoFormula f) :
    ∃ T : Formula α, T.isMonotone = true ∧ T.eval = f ∧ T.size = monoFormulaSize f := by
  simp only [monoFormulaSize, hf, ↓reduceDIte]
  exact natMin_spec (fun s => ∃ T : Formula α, T.isMonotone = true ∧ T.eval = f ∧ T.size = s) _

theorem formulaSize_le_monoFormulaSize {α : Type} {f : (α → Bool) → Bool} (hf : HasMonoFormula f) :
    formulaSize f ≤ monoFormulaSize f := by
  rcases exists_min_mono_formula hf with ⟨T, _, hT, hsz⟩
  rw [← hsz]; exact formulaSize_le T hT

theorem monoFormulaDepth_le {α : Type} {f : (α → Bool) → Bool}
    (T : Formula α) (hm : T.isMonotone = true) (hT : T.eval = f) :
    monoFormulaDepth f ≤ T.depth := by
  have hf : HasMonoFormula f := ⟨T, hm, hT⟩
  simp only [monoFormulaDepth, hf, ↓reduceDIte]
  exact natMin_le _ _ ⟨T, hm, hT, rfl⟩

theorem exists_min_mono_depth_formula {α : Type} {f : (α → Bool) → Bool} (hf : HasMonoFormula f) :
    ∃ T : Formula α, T.isMonotone = true ∧ T.eval = f ∧ T.depth = monoFormulaDepth f := by
  simp only [monoFormulaDepth, hf, ↓reduceDIte]
  exact natMin_spec (fun d => ∃ T : Formula α, T.isMonotone = true ∧ T.eval = f ∧ T.depth = d) _

theorem L_plus_le {α : Type} {f : (α → Bool) → Bool} (T : Formula α) (hT : T.eval = f) :
    L_plus f ≤ T.posCount := by
  have hf : HasFormula f := ⟨T, hT⟩
  simp only [L_plus, hf, ↓reduceDIte]
  exact natMin_le _ _ ⟨T, hT, rfl⟩

theorem exists_min_posCount_formula {α : Type} {f : (α → Bool) → Bool} (hf : HasFormula f) :
    ∃ T : Formula α, T.eval = f ∧ T.posCount = L_plus f := by
  simp only [L_plus, hf, ↓reduceDIte]
  exact natMin_spec (fun p => ∃ T : Formula α, T.eval = f ∧ T.posCount = p) _

theorem L_plus_le_formulaSize {α : Type} {f : (α → Bool) → Bool} (hf : HasFormula f) :
    L_plus f ≤ formulaSize f := by
  rcases exists_min_formula hf with ⟨T, hT, hsz⟩
  exact Nat.le_trans (L_plus_le T hT) (by rw [← hsz]; exact T.posCount_le_size)

theorem L_plus_eq_of {α : Type} {f : (α → Bool) → Bool} {m : Nat}
    (hle : L_plus f ≤ m) (hge : ∀ T : Formula α, T.eval = f → m ≤ T.posCount)
    (hf : HasFormula f) : L_plus f = m := by
  rcases exists_min_posCount_formula hf with ⟨T, hT, hp⟩
  have := hge T hT; omega

theorem L_plus_star_eq_of_not_const {α : Type} {f : (α → Bool) → Bool} (hnc : ¬ IsConstant f) :
    L_plus_star f = L_plus f := by
  simp [L_plus_star, hnc]

theorem L_plus_star_eq_zero_of_const {α : Type} {f : (α → Bool) → Bool} (hc : IsConstant f) :
    L_plus_star f = 0 := by
  simp [L_plus_star, hc]

theorem L_plus_star_le {α : Type} {f : (α → Bool) → Bool} (T : Formula α) (hT : T.eval = f) :
    L_plus_star f ≤ T.posCount := by
  by_cases hc : IsConstant f
  · simp [L_plus_star, hc]
  · simp [L_plus_star, hc]; exact L_plus_le T hT

/-- Every Boolean function on `Fin n` (`n > 0`) is representable by a standard De Morgan formula. -/
theorem hasFormula_fin {n : Nat} (hn : 0 < n) (f : (Fin n → Bool) → Bool) : HasFormula f := by
  let x₀ : Fin n := ⟨0, hn⟩
  have build : ∀ k (hk : k ≤ n) (base : Fin n → Bool),
      ∃ T : Formula (Fin n), ∀ env,
        (∀ i : Fin n, k ≤ i.val → env i = base i) → T.eval env = f env := by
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
        apply hT0; intro i hi
        by_cases hik : i.val = k
        · have heq : i = idx := Fin.ext hik; subst heq; simp [base0, Formula.updateEnv, hval]
        · have hne : i ≠ idx := fun h' => hik (congrArg Fin.val h')
          simp [base0, Formula.updateEnv, hne, h i (by omega)]
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_or]
        apply hT1; intro i hi
        by_cases hik : i.val = k
        · have heq : i = idx := Fin.ext hik; subst heq; simp [base1, Formula.updateEnv, hval]
        · have hne : i ≠ idx := fun h' => hik (congrArg Fin.val h')
          simp [base1, Formula.updateEnv, hne, h i (by omega)]
  obtain ⟨T, hT⟩ := build n (Nat.le_refl n) (fun _ => false)
  exact ⟨T, funext fun env => hT env (fun i hi => absurd hi (Nat.not_le.mpr i.isLt))⟩

/-! ## Composition, Read-Once Predicates, and Concrete Target Functions -/

/-- Index encoding `(i : Fin n, j : Fin m) ↦ Fin (n * m)`. -/
def blockIdx {n m : Nat} (i : Fin n) (j : Fin m) : Fin (n * m) :=
  ⟨i.val * m + j.val, by
    have h1 : (i.val + 1) * m ≤ n * m := Nat.mul_le_mul_right m i.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩

/-- Disjoint block composition `(f ◇ g)(X^(1), ..., X^(n)) = f(g(X^(1)), ..., g(X^(n)))`. -/
def comp {n m : Nat} (f : (Fin n → Bool) → Bool) (g : (Fin m → Bool) → Bool) :
    (Fin (n * m) → Bool) → Bool :=
  fun env => f (fun i => g (fun j => env (blockIdx i j)))

/-- Disjoint XOR composition `(f ⊕ g)(X, Y)` on `Fin (n + m)`. -/
def xorComp {n m : Nat} (f : (Fin n → Bool) → Bool) (g : (Fin m → Bool) → Bool) :
    (Fin (n + m) → Bool) → Bool :=
  fun env =>
    f (fun i => env ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n m)⟩) !=
    g (fun j => env ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩)

/-- Variable `i` is essential for `f`. -/
def DependsOn {α : Type} [DecidableEq α] (f : (α → Bool) → Bool) (i : α) : Prop :=
  ∃ env : α → Bool, f (Formula.updateEnv env i false) ≠ f (Formula.updateEnv env i true)

/-- Function `f` essentially depends on every variable in `α`. -/
def DependsOnAll {α : Type} [DecidableEq α] (f : (α → Bool) → Bool) : Prop :=
  ∀ i : α, DependsOn f i

/-- A Boolean function on `Fin m` is monotone read-once (depends on all `m` variables and
    has a monotone formula of size `m`). -/
def IsMonoReadOnce {m : Nat} (h : (Fin m → Bool) → Bool) : Prop :=
  DependsOnAll h ∧ ∃ T : Formula (Fin m), T.isMonotone = true ∧ T.size = m ∧ T.eval = h

/-- A Boolean function on `Fin m` is read-once (depends on all `m` variables and `L(h) = m`). -/
def IsReadOnce {m : Nat} (h : (Fin m → Bool) → Bool) : Prop :=
  DependsOnAll h ∧ formulaSize h = m

/-- Boolean dual `f^d(x) = ¬ f(¬ x)`. -/
def fnDual {α : Type} (f : (α → Bool) → Bool) : (α → Bool) → Bool :=
  fun env => !(f (fun v => !(env v)))

/-- Logical negation `¬ f`. -/
def fnNeg {α : Type} (f : (α → Bool) → Bool) : (α → Bool) → Bool :=
  fun env => !(f env)

/-- Restriction of a Boolean function by a partial assignment. -/
def fnRestrict {α : Type} (assign : α → Option Bool) (f : (α → Bool) → Bool) : (α → Bool) → Bool :=
  fun env => f (Formula.applyAssign assign env)

/-! ## Concrete target functions -/

@[inline] def maj3Val (a b c : Bool) : Bool :=
  (a && b) || (c && (a || b))

def id1 : (Fin 1 → Bool) → Bool := fun x => x 0
def and2 : (Fin 2 → Bool) → Bool := fun x => x 0 && x 1
def or2  : (Fin 2 → Bool) → Bool := fun x => x 0 || x 1
def xor2 : (Fin 2 → Bool) → Bool := fun x => x 0 != x 1
def ip4  : (Fin 4 → Bool) → Bool := comp xor2 and2
def maj3 : (Fin 3 → Bool) → Bool := fun x => maj3Val (x 0) (x 1) (x 2)

/-- Four-variable threshold-3 function `T_3^4`: outputs `true` iff at least 3 of 4 inputs are `true`. -/
def thr3_4 : (Fin 4 → Bool) → Bool :=
  fun x => ((x 0 && x 1) && (x 2 || x 3)) || ((x 2 && x 3) && (x 0 || x 1))

/-- Four-variable threshold-2 function `T_2^4`: outputs `true` iff at least 2 of 4 inputs are `true`. -/
def thr2_4 : (Fin 4 → Bool) → Bool :=
  fun x => ((x 0 || x 1) && (x 2 || x 3)) || ((x 0 && x 1) || (x 2 && x 3))

/-- `a ⊕ MAJ_3(x₁, x₂, x₃)` on `Fin 4` (`xorComp id1 maj3`). -/
def litXorMaj3 : (Fin 4 → Bool) → Bool := xorComp id1 maj3

/-- `MAJ_3(y₁, y₂, y₃) ∨ (z₁ ∧ (z₂ ∨ z₃))` on `Fin 6` (cherry-parity depth-3 barrier). -/
def maj3OrAndOr : (Fin 6 → Bool) → Bool :=
  fun x => maj3Val (x 0) (x 1) (x 2) || (x 3 && (x 4 || x 5))

/-- `J_5(a, b, z₁, z₂, z₃) = MAJ_3(a, b, MAJ_3(Z))` on `Fin 5`. -/
def j5 : (Fin 5 → Bool) → Bool :=
  fun x => maj3Val (x 0) (x 1) (maj3Val (x 2) (x 3) (x 4))

/-- `J_6(a, p, q, z₁, z₂, z₃) = MAJ_3(a, p ∧ q, MAJ_3(Z))` on `Fin 6`. -/
def j6 : (Fin 6 → Bool) → Bool :=
  fun x => maj3Val (x 0) (x 1 && x 2) (maj3Val (x 3) (x 4) (x 5))

/-- Dual `J_6^d(a, p, q, z₁, z₂, z₃) = MAJ_3(a, p ∨ q, MAJ_3(Z))` on `Fin 6`. -/
def j6d : (Fin 6 → Bool) → Bool :=
  fun x => maj3Val (x 0) (x 1 || x 2) (maj3Val (x 3) (x 4) (x 5))

end KrwPolarityDepth
