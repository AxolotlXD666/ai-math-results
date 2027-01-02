module

@[expose] public section

/-!
# Polarity Splitting, Reverse Parity-Majority Compositions, and Negation-Depth Separation (Challenge)

Self-contained specification of the De Morgan and monotone formula models,
positive-leaf complexity `L^+`, reverse parity-majority/threshold families,
and the eight headline theorems.
-/

namespace KrwPolarityDepth

inductive GateOp where
  | and
  | or
  deriving DecidableEq, Repr

namespace GateOp

def eval : GateOp → Bool → Bool → Bool
  | .and, a, b => a && b
  | .or,  a, b => a || b

end GateOp

inductive Formula (α : Type) where
  | lit (v : α) (pol : Bool)
  | node (op : GateOp) (left right : Formula α)
  deriving DecidableEq, Repr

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

def isMonotone {α : Type} : Formula α → Bool
  | .lit _ pol => pol
  | .node _ l r => l.isMonotone && r.isMonotone

def posCount {α : Type} : Formula α → Nat
  | .lit _ true  => 1
  | .lit _ false => 0
  | .node _ l r  => l.posCount + r.posCount

def posCountVar {α : Type} [DecidableEq α] (x : α) : Formula α → Nat
  | .lit v pol  => if v = x ∧ pol = true then 1 else 0
  | .node _ l r => l.posCountVar x + r.posCountVar x

def updateEnv {α : Type} [DecidableEq α] (env : α → Bool) (v : α) (b : Bool) : α → Bool :=
  fun x => if x = v then b else env x

end Formula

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

def HasFormula {α : Type} (f : (α → Bool) → Bool) : Prop :=
  ∃ T : Formula α, T.eval = f

def HasMonoFormula {α : Type} (f : (α → Bool) → Bool) : Prop :=
  ∃ T : Formula α, T.isMonotone = true ∧ T.eval = f

def IsConstant {α : Type} (f : (α → Bool) → Bool) : Prop :=
  ∃ b : Bool, ∀ env, f env = b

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

noncomputable def monoFormulaSize {α : Type} (f : (α → Bool) → Bool) : Nat :=
  open Classical in
  if h : HasMonoFormula f then
    natMin (fun s => ∃ T : Formula α, T.isMonotone = true ∧ T.eval = f ∧ T.size = s)
      (let ⟨T, hm, hT⟩ := h; ⟨T.size, T, hm, hT, rfl⟩)
  else 0

noncomputable def monoFormulaDepth {α : Type} (f : (α → Bool) → Bool) : Nat :=
  open Classical in
  if h : HasMonoFormula f then
    natMin (fun d => ∃ T : Formula α, T.isMonotone = true ∧ T.eval = f ∧ T.depth = d)
      (let ⟨T, hm, hT⟩ := h; ⟨T.depth, T, hm, hT, rfl⟩)
  else 0

noncomputable def L_plus {α : Type} (f : (α → Bool) → Bool) : Nat :=
  open Classical in
  if h : HasFormula f then
    natMin (fun p => ∃ T : Formula α, T.eval = f ∧ T.posCount = p)
      (let ⟨T, hT⟩ := h; ⟨T.posCount, T, hT, rfl⟩)
  else 0

noncomputable def L_plus_star {α : Type} (f : (α → Bool) → Bool) : Nat :=
  open Classical in
  if IsConstant f then 0 else L_plus f

def blockIdx {n m : Nat} (i : Fin n) (j : Fin m) : Fin (n * m) :=
  ⟨i.val * m + j.val, by
    have h1 : (i.val + 1) * m ≤ n * m := Nat.mul_le_mul_right m i.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩

def comp {n m : Nat} (f : (Fin n → Bool) → Bool) (g : (Fin m → Bool) → Bool) :
    (Fin (n * m) → Bool) → Bool :=
  fun env => f (fun i => g (fun j => env (blockIdx i j)))

def xorComp {n m : Nat} (f : (Fin n → Bool) → Bool) (g : (Fin m → Bool) → Bool) :
    (Fin (n + m) → Bool) → Bool :=
  fun env =>
    f (fun i => env ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n m)⟩) !=
    g (fun j => env ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩)

def DependsOn {α : Type} [DecidableEq α] (f : (α → Bool) → Bool) (i : α) : Prop :=
  ∃ env : α → Bool, f (Formula.updateEnv env i false) ≠ f (Formula.updateEnv env i true)

def DependsOnAll {α : Type} [DecidableEq α] (f : (α → Bool) → Bool) : Prop :=
  ∀ i : α, DependsOn f i

def IsMonoReadOnce {m : Nat} (h : (Fin m → Bool) → Bool) : Prop :=
  DependsOnAll h ∧ ∃ T : Formula (Fin m), T.isMonotone = true ∧ T.size = m ∧ T.eval = h

def IsReadOnce {m : Nat} (h : (Fin m → Bool) → Bool) : Prop :=
  DependsOnAll h ∧ formulaSize h = m

@[inline] def maj3Val (a b c : Bool) : Bool :=
  (a && b) || (c && (a || b))

def xor2 : (Fin 2 → Bool) → Bool := fun x => x 0 != x 1
def maj3 : (Fin 3 → Bool) → Bool := fun x => maj3Val (x 0) (x 1) (x 2)

def thr3_4 : (Fin 4 → Bool) → Bool :=
  fun x => ((x 0 && x 1) && (x 2 || x 3)) || ((x 2 && x 3) && (x 0 || x 1))

def j6 : (Fin 6 → Bool) → Bool :=
  fun x => maj3Val (x 0) (x 1 && x 2) (maj3Val (x 3) (x 4) (x 5))

def revFamily {m n r : Nat}
    (h : (Fin m → Bool) → Bool)
    (g : (Fin n → Bool) → Bool)
    (h' : (Fin r → Bool) → Bool) :
    (Fin ((2 * (m * n)) * r) → Bool) → Bool :=
  comp (comp xor2 (comp h g)) h'

/-- One-Sided Positive-Leaf Ancestor-Chain Lemma. -/
theorem positive_leaf_ancestor_chain_thm {α : Type} [DecidableEq α]
    {f : (α → Bool) → Bool} (w : α) (T : Formula α) (hT : T.eval = f)
    (hpos : T.posCountVar w = 1) :
    ∃ (αFn βFn : (α → Bool) → Bool),
      (∀ env, f (Formula.updateEnv env w false) = false → f (Formula.updateEnv env w true) = true →
        αFn env = true ∧ βFn env = false) ∧
      (∀ env, f (Formula.updateEnv env w true) = false → αFn env = false) ∧
      (∀ env, f (Formula.updateEnv env w false) = true → βFn env = true) ∧
      1 + L_plus_star αFn + L_plus_star βFn ≤ T.posCount := by
  sorry

/-- Exact positive-leaf complexity `L^+(MAJ_3) = 5`. -/
theorem L_plus_maj3_thm : L_plus maj3 = 5 := by
  sorry

/-- Exact positive-leaf complexity `L^+(T_3^4) = 8`. -/
theorem L_plus_t34_thm : L_plus thr3_4 = 8 := by
  sorry

/-- General Polarity-Split XOR Composition Lower Bound: `L(f ⊕ g) ≥ 2 L^+(f) + 2 L^+(g)`. -/
theorem formulaSize_xor_ge_two_L_plus_thm {n m : Nat} (hn : 0 < n) (hm : 0 < m)
    (f : (Fin n → Bool) → Bool) (hncf : ¬ IsConstant f)
    (g : (Fin m → Bool) → Bool) (hncg : ¬ IsConstant g) :
    2 * L_plus f + 2 * L_plus g ≤ formulaSize (xorComp f g) := by
  sorry

/-- Exact formula size of the reverse parity-majority family is `20 m r`. -/
theorem revFamily_maj3_formula_size_thm {m r : Nat} (hm : 0 < m) (hr : 0 < r)
    (h : (Fin m → Bool) → Bool) (hro : IsMonoReadOnce h)
    (h' : (Fin r → Bool) → Bool) (hro' : IsReadOnce h') :
    formulaSize (revFamily h maj3 h') = 20 * m * r := by
  sorry

/-- Exact formula size of the reverse parity-threshold-3/4 family is `32 m r`. -/
theorem revFamily_thr3_4_formula_size_thm {m r : Nat} (hm : 0 < m) (hr : 0 < r)
    (h : (Fin m → Bool) → Bool) (hro : IsMonoReadOnce h)
    (h' : (Fin r → Bool) → Bool) (hro' : IsReadOnce h') :
    formulaSize (revFamily h thr3_4 h') = 32 * m * r := by
  sorry

/-- Exact KRW binary-gate depth of the balanced reverse parity-threshold-3/4 family is `5 + k + l`. -/
theorem revFamily_thr3_4_formula_depth_thm {k l : Nat}
    (h : (Fin (2 ^ k) → Bool) → Bool) (hro : IsMonoReadOnce h) (hd : formulaDepth h ≤ k)
    (h' : (Fin (2 ^ l) → Bool) → Bool) (hro' : IsReadOnce h') (hd' : formulaDepth h' ≤ l) :
    formulaDepth (revFamily h thr3_4 h') = 5 + k + l := by
  sorry

/-- Complete size and depth profile of `J_6`, establishing minimal-arity (`n = 6`)
    negation-depth separation `d(J_6) = 4 < 5 = d_m(J_6)` while `L(J_6) = L_m(J_6) = 11`. -/
theorem j6_complete_profile_thm :
    formulaSize j6 = 11 ∧
    monoFormulaSize j6 = 11 ∧
    formulaDepth j6 = 4 ∧
    monoFormulaDepth j6 = 5 ∧
    formulaDepth j6 < monoFormulaDepth j6 := by
  sorry

end KrwPolarityDepth
