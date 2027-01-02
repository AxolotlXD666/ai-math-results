module

@[expose] public section

/-!
# Super-Spectral Exponential De Morgan Formula Lower Bounds for Balanced Recursive Majority-of-3 (Challenge)

Self-contained specification of standard and monotone De Morgan formulas,
the closed 5-type block restriction distribution family, the sharpness witness
family `T_k`, balanced recursive majority-of-3 `BRecMAJ_3^h`, and the nine
headline theorems.
-/

namespace RecMaj3Shrinkage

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

def IsMonotone {α : Type} : Formula α → Prop
  | .lit _ pol => pol = true
  | .node _ l r => l.IsMonotone ∧ r.IsMonotone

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

def sumSize {α : Type} : Sum Bool (Formula α) → Nat
  | .inl _  => 0
  | .inr T' => T'.size

def restrSize {α : Type} (T : Formula α) (assign : α → Option Bool) : Nat :=
  sumSize (T.restrict assign)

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

def HasMonoFormula {α : Type} (f : (α → Bool) → Bool) : Prop :=
  ∃ T : Formula α, T.IsMonotone ∧ T.eval = f

def IsConstant {α : Type} (f : (α → Bool) → Bool) : Prop :=
  ∃ b : Bool, ∀ env, f env = b

def IsMonotoneFn {α : Type} (f : (α → Bool) → Bool) : Prop :=
  ∀ e₁ e₂ : α → Bool, (∀ x, e₁ x = true → e₂ x = true) → f e₁ = true → f e₂ = true

noncomputable def formulaSize {α : Type} (f : (α → Bool) → Bool) : Nat :=
  open Classical in
  if h : HasFormula f then
    natMin (fun s => ∃ T : Formula α, T.eval = f ∧ T.size = s)
      (let ⟨T, hT⟩ := h; ⟨T.size, T, hT, rfl⟩)
  else 0

noncomputable def monoFormulaSize {α : Type} (f : (α → Bool) → Bool) : Nat :=
  open Classical in
  if h : HasMonoFormula f then
    natMin (fun s => ∃ T : Formula α, T.IsMonotone ∧ T.eval = f ∧ T.size = s)
      (let ⟨T, hm, hT⟩ := h; ⟨T.size, T, hm, hT, rfl⟩)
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

@[inline] def maj3Val (a b c : Bool) : Bool :=
  (a && b) || (c && (a || b))

def maj3 : (Fin 3 → Bool) → Bool :=
  fun x => maj3Val (x 0) (x 1) (x 2)

def brecMaj3 : (h : Nat) → (Fin (3 ^ h) → Bool) → Bool
  | 0 => fun x => x ⟨0, by decide⟩
  | h + 1 => comp (brecMaj3 h) maj3

def mkTriple (a b c : Option Bool) : Fin 3 → Option Bool
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

inductive BlockDist where
  | full
  | cond (ban : Fin 3) (bit : Bool)
  | single (keep : Fin 3)
  | const (keep : Fin 3) (b : Bool)
  | dead
  deriving DecidableEq, Repr

namespace BlockDist

def outcomes : BlockDist → List (Fin 3 → Option Bool)
  | .full =>
    [ mkTriple none (some false) (some true)
    , mkTriple none (some true) (some false)
    , mkTriple (some false) none (some true)
    , mkTriple (some true) none (some false)
    , mkTriple (some false) (some true) none
    , mkTriple (some true) (some false) none ]
  | .cond ⟨0, _⟩ bit =>
    [ mkTriple (some bit) (some false) (some true)
    , mkTriple (some bit) (some true) (some false)
    , mkTriple (some bit) none (some bit)
    , mkTriple (some bit) (some bit) none ]
  | .cond ⟨1, _⟩ bit =>
    [ mkTriple (some false) (some bit) (some true)
    , mkTriple (some true) (some bit) (some false)
    , mkTriple none (some bit) (some bit)
    , mkTriple (some bit) (some bit) none ]
  | .cond ⟨2, _⟩ bit =>
    [ mkTriple (some false) (some true) (some bit)
    , mkTriple (some true) (some false) (some bit)
    , mkTriple none (some bit) (some bit)
    , mkTriple (some bit) none (some bit) ]
  | .single ⟨0, _⟩ =>
    [ mkTriple none (some false) (some false)
    , mkTriple (some false) (some false) (some false)
    , mkTriple (some true) (some false) (some false) ]
  | .single ⟨1, _⟩ =>
    [ mkTriple (some false) none (some false)
    , mkTriple (some false) (some false) (some false)
    , mkTriple (some false) (some true) (some false) ]
  | .single ⟨2, _⟩ =>
    [ mkTriple (some false) (some false) none
    , mkTriple (some false) (some false) (some false)
    , mkTriple (some false) (some false) (some true) ]
  | .const ⟨0, _⟩ b => [mkTriple (some b) (some false) (some false)]
  | .const ⟨1, _⟩ b => [mkTriple (some false) (some b) (some false)]
  | .const ⟨2, _⟩ b => [mkTriple (some false) (some false) (some b)]
  | .dead => [mkTriple (some false) (some false) (some false)]

end BlockDist

def updateBlock {n : Nat} (base : Fin n × Fin 3 → Option Bool) (i : Fin n)
    (o : Fin 3 → Option Bool) : Fin n × Fin 3 → Option Bool :=
  fun p => if p.1 = i then o p.2 else base p

def sumOverBlocks {n : Nat} (D : Fin n → BlockDist) :
    List (Fin n) → (Fin n × Fin 3 → Option Bool) → ((Fin n × Fin 3 → Option Bool) → Nat) → Nat
  | [], base, F => F base
  | i :: rest, base, F =>
    ((D i).outcomes.map fun o => sumOverBlocks D rest (updateBlock base i o) F).sum

def sumRestrSize {n : Nat} (D : Fin n → BlockDist) (T : Formula (Fin n × Fin 3)) : Nat :=
  sumOverBlocks D (List.finRange n) (fun _ => none) (fun ρ => T.restrSize ρ)

def gadgetA {k : Nat} (i : Fin k) : Formula (Fin k × Fin 3) :=
  .node .or (.lit (i, ⟨0, by decide⟩) true)
            (.node .and (.lit (i, ⟨1, by decide⟩) true) (.lit (i, ⟨2, by decide⟩) true))

def tkSub (k : Nat) : (m : Nat) → m < k → Formula (Fin k × Fin 3)
  | 0, hm => gadgetA ⟨0, hm⟩
  | m + 1, hm => .node .and (tkSub k m (by omega)) (gadgetA ⟨m + 1, hm⟩)

def Tk (k : Nat) (hk : 1 ≤ k) : Formula (Fin k × Fin 3) :=
  tkSub k (k - 1) (by omega)

/-- Theorem 1.1 (Non-Monotone): Universal `9/2` `MAJ_3`-composition lower bound `9 L(f) ≤ 2 L(f ∘ MAJ_3)`. -/
theorem formulaSize_comp_maj3_ge_thm {n : Nat} (f : (Fin n → Bool) → Bool)
    (hnc : ¬ IsConstant f) :
    9 * formulaSize f ≤ 2 * formulaSize (comp f maj3) := by
  sorry

/-- Theorem 1.1 (Monotone): Universal `9/2` monotone `MAJ_3`-composition lower bound. -/
theorem monoFormulaSize_comp_maj3_ge_thm {n : Nat} (f : (Fin n → Bool) → Bool)
    (hmono : IsMonotoneFn f) (hnc : ¬ IsConstant f) :
    9 * monoFormulaSize f ≤ 2 * monoFormulaSize (comp f maj3) := by
  sorry

/-- Theorem 1.2: Exact `2/9` shrinkage attainment by the witness family `T_k`. -/
theorem sharpness_Tk_exact_thm (k : Nat) (hk : 1 ≤ k) :
    9 * sumRestrSize (fun _ => .full) (Tk k hk) = 2 * 6 ^ k * (Tk k hk).size := by
  sorry

/-- Theorem 1.3 (Size): `5 * 9^(h-1) ≤ 2^(h-1) * L(BRecMAJ_3^h)` for all `h ≥ 1`. -/
theorem brecMaj3_formulaSize_ge_thm (h : Nat) (hh : 1 ≤ h) :
    5 * 9 ^ (h - 1) ≤ 2 ^ (h - 1) * formulaSize (brecMaj3 h) := by
  sorry

/-- Theorem 1.3 (Monotone Size): `5 * 9^(h-1) ≤ 2^(h-1) * L_m(BRecMAJ_3^h)` for all `h ≥ 1`. -/
theorem brecMaj3_monoFormulaSize_ge_thm (h : Nat) (hh : 1 ≤ h) :
    5 * 9 ^ (h - 1) ≤ 2 ^ (h - 1) * monoFormulaSize (brecMaj3 h) := by
  sorry

/-- Theorem 1.3 (Depth at `h = 3`): unconditional super-spectral depth `d(BRecMAJ_3^3) ≥ 7`. -/
theorem brecMaj3_3_depth_ge_7_thm : 7 ≤ formulaDepth (brecMaj3 3) := by
  sorry

/-- Theorem 1.3 (Super-Spectral Growth): `L(BRecMAJ_3^h)` exceeds `K * 4^h` for every constant `K`. -/
theorem brecMaj3_super_spectral_thm : ∀ K : Nat, ∃ h : Nat, K * 4 ^ h < formulaSize (brecMaj3 h) := by
  sorry

/-- Theorem 1.3 (Super-Linear Depth): `d(BRecMAJ_3^h) - 2h` is unbounded above. -/
theorem brecMaj3_depth_super_linear_thm : ∀ C : Nat, ∃ h : Nat, 2 * h + C < formulaDepth (brecMaj3 h) := by
  sorry

/-- Remark 6.1: Conditional constant sharpening when seeded with `L(BRecMAJ_3^2) ≥ 25`. -/
theorem brecMaj3_formulaSize_ge_from2_thm (h : Nat) (hh : 2 ≤ h)
    (h2 : 25 ≤ formulaSize (brecMaj3 2)) :
    25 * 9 ^ (h - 2) ≤ 2 ^ (h - 2) * formulaSize (brecMaj3 h) := by
  sorry

end RecMaj3Shrinkage
