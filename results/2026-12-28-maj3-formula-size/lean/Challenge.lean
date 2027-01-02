module

@[expose] public section

/-!
# Exact De Morgan Formula Sizes of Composed Three-Variable Majority Functions (Challenge)

Self-contained specification of the Boolean De Morgan formula model, formula size
and binary-gate depth, block composition, and the eleven headline theorems on
`MAJ_3 ∘ XOR_2`, `MAJ_3 ∘ IP_4`, `MAJ_3 ∘ MAJ_3`, and their read-once lifts.
-/

namespace Maj3FormulaSize

inductive GateOp where
  | and
  | or
  deriving DecidableEq, Repr

namespace GateOp

def eval : GateOp → Bool → Bool → Bool
  | .and, a, b => a && b
  | .or,  a, b => a || b

def absorb : GateOp → Bool
  | .and => false
  | .or  => true

end GateOp

inductive Formula (α : Type) where
  | lit (v : α) (pol : Bool)
  | node (op : GateOp) (left right : Formula α)
  deriving DecidableEq, Repr

abbrev Pos := List Bool

def splitLast : Pos → Option (Pos × Bool)
  | [] => none
  | [d] => some ([], d)
  | a :: b :: rest => (splitLast (b :: rest)).map (fun (pa, d) => (a :: pa, d))

namespace Formula

@[inline] def evalLit (pol b : Bool) : Bool :=
  if pol then b else !b

def eval {α : Type} : Formula α → (α → Bool) → Bool
  | .lit v pol, env => evalLit pol (env v)
  | .node op l r, env => op.eval (l.eval env) (r.eval env)

def size {α : Type} : Formula α → Nat
  | .lit _ _ => 1
  | .node _ l r => l.size + r.size

def depth {α : Type} : Formula α → Nat
  | .lit _ _ => 0
  | .node _ l r => 1 + max l.depth r.depth

def varCount {α : Type} [DecidableEq α] (x : α) : Formula α → Nat
  | .lit v _ => if v = x then 1 else 0
  | .node _ l r => l.varCount x + r.varCount x

def updateEnv {α : Type} [DecidableEq α] (env : α → Bool) (v : α) (b : Bool) : α → Bool :=
  fun x => if x = v then b else env x

def subAt {α : Type} : Formula α → Pos → Option (Formula α)
  | T, [] => some T
  | .node _ l _, false :: p => l.subAt p
  | .node _ _ r, true  :: p => r.subAt p
  | .lit _ _, _ :: _ => none

def leafPos {α : Type} : Formula α → List Pos
  | .lit _ _ => [[]]
  | .node _ l r => l.leafPos.map (false :: ·) ++ r.leafPos.map (true :: ·)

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

def HasFormula {α : Type} (f : (α → Bool) → Bool) : Prop :=
  ∃ T : Formula α, T.eval = f

noncomputable def formulaSize {α : Type} (f : (α → Bool) → Bool) : Nat :=
  open Classical in
  if h : HasFormula f then
    natMin (fun s => ∃ T : Formula α, T.eval = f ∧ T.size = s)
      (let ⟨T, hT⟩ := h; ⟨T.size, T, hT, rfl⟩)
  else 0

noncomputable def formulaDepth {α : Type} (f : (α → Bool) → Bool) : Nat :=
  open Classical in
  if h : HasFormula f then
    natMin (fun d => ∃ T : Formula α, T.eval = f ∧ T.depth = d)
      (let ⟨T, hT⟩ := h; ⟨T.depth, T, hT, rfl⟩)
  else 0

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

@[inline] def maj3Val (a b c : Bool) : Bool :=
  (a && b) || (c && (a || b))

def maj3 : (Fin 3 → Bool) → Bool :=
  fun x => maj3Val (x 0) (x 1) (x 2)

def xor2 : (Fin 2 → Bool) → Bool :=
  fun x => x 0 != x 1

def and2 : (Fin 2 → Bool) → Bool :=
  fun x => x 0 && x 1

def ip4 : (Fin 4 → Bool) → Bool :=
  comp xor2 and2

def m5 : (Fin 5 → Bool) → Bool :=
  fun x => maj3Val (x 0) (x 1 != x 2) (x 3 != x 4)

def k7 : (Fin 7 → Bool) → Bool :=
  fun x => maj3Val (x 0) (maj3Val (x 1) (x 2) (x 3)) (maj3Val (x 4) (x 5) (x 6))

def f8 : (Fin 8 → Bool) → Bool :=
  fun x => maj3Val (x 0 && x 1) (maj3Val (x 2) (x 3) (x 4)) (maj3Val (x 5) (x 6) (x 7))

/-- Exact De Morgan formula size of `M_5 = MAJ_3(x_0, x_1 ⊕ x_2, x_3 ⊕ x_4)` is `14`. -/
theorem m5_formula_size_thm : formulaSize m5 = 14 := by
  sorry

/-- Exact De Morgan formula size of `MAJ_3 ∘ XOR_2` is `20`. -/
theorem maj3_comp_xor2_formula_size_thm : formulaSize (comp maj3 xor2) = 20 := by
  sorry

/-- Exact De Morgan formula size of `G_m = XOR_2 ∘ h_m` is `4m` for any essential read-once `h_m`. -/
theorem Gm_exact_size_thm {m : Nat} (hm : 0 < m)
    (h : (Fin m → Bool) → Bool) (hdep : DependsOnAll h) (hh : formulaSize h = m) :
    formulaSize (comp xor2 h) = 4 * m := by
  sorry

/-- Exact De Morgan formula size of `H_{6m} = (MAJ_3 ∘ XOR_2) ∘ h_m` is `20m`. -/
theorem H6m_exact_size_thm {m : Nat} (hm : 0 < m)
    (h : (Fin m → Bool) → Bool) (hdep : DependsOnAll h) (hh : formulaSize h = m) :
    formulaSize (comp (comp maj3 xor2) h) = 20 * m := by
  sorry

/-- Exact De Morgan formula size of `MAJ_3 ∘ IP_4` is `40`. -/
theorem maj3_comp_ip4_formula_size_thm : formulaSize (comp maj3 ip4) = 40 := by
  sorry

/-- Exact binary-gate depth of `MAJ_3 ∘ IP_4` is `6`. -/
theorem maj3_comp_ip4_formula_depth_thm : formulaDepth (comp maj3 ip4) = 6 := by
  sorry

/-- Exact De Morgan formula size of `K_7` is `17`. -/
theorem k7_formula_size_thm : formulaSize k7 = 17 := by
  sorry

/-- Exact De Morgan formula size of `F_8` is `19`. -/
theorem f8_formula_size_thm : formulaSize f8 = 19 := by
  sorry

/-- Rigidity of optimal 19-leaf formulas for `F_8`: `x_0` and `x_1` each occur twice with absorbing value `false`. -/
theorem f8_min_rigidity_thm (T : Formula (Fin 8)) (hT : T.eval = f8) (hsz : T.size = 19) :
    T.varCount 0 = 2 ∧ T.varCount 1 = 2 ∧
    (∀ p ∈ T.leavesOf 0, T.absorbVal p = some false) ∧
    (∀ p ∈ T.leavesOf 1, T.absorbVal p = some false) := by
  sorry

/-- Exact De Morgan formula size of `MAJ_3 ∘ MAJ_3` is `25`. -/
theorem maj3_comp_maj3_formula_size_thm : formulaSize (comp maj3 maj3) = 25 := by
  sorry

/-- Exact De Morgan formula size of `H_{9m} = (MAJ_3 ∘ MAJ_3) ∘ h_m` is `25m`. -/
theorem H9m_exact_size_thm {m : Nat} (hm : 0 < m)
    (h : (Fin m → Bool) → Bool) (hdep : DependsOnAll h) (hh : formulaSize h = m) :
    formulaSize (comp (comp maj3 maj3) h) = 25 * m := by
  sorry

end Maj3FormulaSize
