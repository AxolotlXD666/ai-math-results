module

@[expose] public section

/-!
# Exact Monotone Decomposition, Double-Shadow Connectivity, and Cubic Parity Blow-Up (Challenge)

Self-contained specification of the Boolean hypercube `Q_n`, double-shadow
connectivity, negation-bounded formulas `L^(t)(f)`, chain-tight functions,
canonical monotone decomposition cost, monotone threshold functions, symmetric
functions, 1-negation DAG circuits `C^(1)(f)`, and the eight headline theorems.
-/

namespace NegationTightFormulas

abbrev Vert (n : Nat) := Fin n → Bool

def allFins : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => (allFins n).map Fin.castSucc ++ [Fin.last n]

def zeroVert (n : Nat) : Vert n := fun _ => false
def oneVert (n : Nat) : Vert n := fun _ => true

def setBit {n : Nat} (v : Vert n) (i : Fin n) (b : Bool) : Vert n :=
  fun j => if j = i then b else v j

def weight {n : Nat} (v : Vert n) : Nat :=
  ((allFins n).filter v).length

def Ble {n : Nat} (u v : Vert n) : Prop :=
  ∀ i : Fin n, u i = true → v i = true

def Cover {n : Nat} (u v : Vert n) : Prop :=
  ∃ i : Fin n, u i = false ∧ v = setBit u i true

def Adj {n : Nat} (u v : Vert n) : Prop :=
  Cover u v ∨ Cover v u

inductive MPath {n : Nat} : Vert n → Vert n → Type where
  | nil (u : Vert n) : MPath u u
  | cons {u v w : Vert n} (h : Cover u v) (p : MPath v w) : MPath u w

abbrev MaxChain (n : Nat) := MPath (zeroVert n) (oneVert n)

def MPath.append {n : Nat} {u v w : Vert n} : MPath u v → MPath v w → MPath u w
  | .nil _, q => q
  | .cons h p, q => .cons h (p.append q)

def dropStep (a b : Bool) : Nat :=
  match a, b with
  | true, false => 1
  | _, _ => 0

def MPath.drops {n : Nat} (f : Vert n → Bool) {u v : Vert n} : MPath u v → Nat
  | .nil _ => 0
  | .cons (u := u) (v := v) _ p => dropStep (f u) (f v) + p.drops f

theorem exists_mpath_from_zero {n : Nat} (v : Vert n) : Nonempty (MPath (zeroVert n) v) := by
  have step : ∀ k (hk : k ≤ n),
      Nonempty (MPath (zeroVert n) (fun i : Fin n => if i.val < k then v i else false)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have heq : (fun i : Fin n => if i.val < 0 then v i else false) = zeroVert n := by
        funext i; simp [zeroVert]
      rw [heq]; exact ⟨MPath.nil _⟩
    | succ k ih =>
      intro hk
      rcases ih (Nat.le_of_succ_le hk) with ⟨p⟩
      let u : Vert n := fun i => if i.val < k then v i else false
      let w : Vert n := fun i => if i.val < k + 1 then v i else false
      let idx : Fin n := ⟨k, hk⟩
      by_cases hv : v idx = true
      · have hcov : Cover u w := by
          refine ⟨idx, ?_, ?_⟩
          · simp [u, idx]
          · funext i
            simp only [w, setBit, u, idx]
            by_cases hi : i = ⟨k, hk⟩
            · subst hi; simpa [idx] using hv
            · have hne : i.val ≠ k := fun h => hi (Fin.ext h)
              have hlt : (i.val < k + 1) ↔ (i.val < k) := by omega
              simp [hi, hlt]
        exact ⟨p.append (.cons hcov (.nil w))⟩
      · have heq : w = u := by
          funext i
          simp only [w, u]
          by_cases hi : i.val = k
          · have hfi : i = idx := Fin.ext hi
            subst hfi
            have hvf : v idx = false := by cases h : v idx <;> simp_all
            simp [idx, hvf]
          · have hlt : (i.val < k + 1) ↔ (i.val < k) := by omega
            simp [hlt]
        change Nonempty (MPath (zeroVert n) w)
        rw [heq]; exact ⟨p⟩
  rcases step n (Nat.le_refl n) with ⟨p⟩
  have heq : (fun i : Fin n => if i.val < n then v i else false) = v := by
    funext i; simp [i.isLt]
  rw [heq] at p
  exact ⟨p⟩

def IsUpset {n : Nat} (A : Vert n → Prop) : Prop :=
  ∀ u v : Vert n, A u → Ble u v → A v

def DoubleShadow {n : Nat} (A B : Vert n → Prop) : Prop :=
  ∀ b : Vert n, B b → ∀ x : Vert n, Ble x b → weight b - weight x ≤ 2 → A x

inductive ReachLen {n : Nat} (S : Vert n → Prop) : Vert n → Vert n → Nat → Prop where
  | refl {u : Vert n} (hu : S u) : ReachLen S u u 0
  | step {u v w : Vert n} {d : Nat} (hu : S u) (hadj : Adj u v) (hr : ReachLen S v w d) :
      ReachLen S u w (d + 1)

def ReachIn {n : Nat} (S : Vert n → Prop) (u v : Vert n) : Prop :=
  ∃ d : Nat, ReachLen S u v d

inductive Formula (n : Nat) where
  | const (b : Bool)
  | var (i : Fin n)
  | and (l r : Formula n)
  | or (l r : Formula n)
  | not (g : Formula n)

def Formula.eval {n : Nat} : Formula n → Vert n → Bool
  | .const b, _ => b
  | .var i, x => x i
  | .and l r, x => l.eval x && r.eval x
  | .or l r, x => l.eval x || r.eval x
  | .not g, x => !(g.eval x)

def Formula.leafSize {n : Nat} : Formula n → Nat
  | .const _ => 0
  | .var _ => 1
  | .and l r => l.leafSize + r.leafSize
  | .or l r => l.leafSize + r.leafSize
  | .not g => g.leafSize

def Formula.negCount {n : Nat} : Formula n → Nat
  | .const _ => 0
  | .var _ => 0
  | .and l r => l.negCount + r.negCount
  | .or l r => l.negCount + r.negCount
  | .not g => g.negCount + 1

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

noncomputable def formulaSizeNegBudget {n : Nat} (f : Vert n → Bool) (t : Nat) : Nat :=
  open Classical in
  if h : ∃ s, ∃ F : Formula n, F.eval = f ∧ F.negCount ≤ t ∧ F.leafSize = s then
    Classical.choose (exists_min_nat h)
  else 0

noncomputable def monoFormulaSize {n : Nat} (g : Vert n → Bool) : Nat :=
  formulaSizeNegBudget g 0

def ChainTight {n : Nat} (f : Vert n → Bool) (k : Nat) : Prop :=
  ∀ C : MaxChain n, C.drops f = k

def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | m + 1, g => sumRange m g + g m

noncomputable def potential {n : Nat} (f : Vert n → Bool) {k : Nat}
    (_hf : ChainTight f k) (v : Vert n) : Nat :=
  (Classical.choice (exists_mpath_from_zero v)).drops f

noncomputable def deltaFn {n : Nat} (f : Vert n → Bool) {k : Nat}
    (hf : ChainTight f k) (i : Nat) (x : Vert n) : Bool :=
  decide (i ≤ potential f hf x)

noncomputable def rhoFn {n : Nat} (f : Vert n → Bool) {k : Nat}
    (hf : ChainTight f k) (j : Nat) (x : Vert n) : Bool :=
  decide (j < potential f hf x ∨ (potential f hf x = j ∧ f x = true))

noncomputable def canonCost {n : Nat} (f : Vert n → Bool) {k : Nat}
    (hf : ChainTight f k) : Nat :=
  sumRange (k + 1) (fun j => monoFormulaSize (rhoFn f hf j)) +
  sumRange k (fun i => monoFormulaSize (deltaFn f hf (i + 1)))

def threshold (n r : Nat) (x : Vert n) : Bool :=
  decide (r ≤ weight x)

def prefixDrops (w : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => prefixDrops w m + dropStep (w m) (w (m + 1))

def transList (n : Nat) (w : Nat → Bool) : List Nat :=
  ((List.range n).map (· + 1)).filter (fun r => w (r - 1) != w r)

def xorN (n : Nat) (x : Vert n) : Bool :=
  decide (weight x % 2 = 1)

inductive Wire (n : Nat) where
  | const (b : Bool)
  | var (i : Fin n)
  | gate (idx : Nat)
  deriving DecidableEq

inductive Gate (n : Nat) where
  | and (a b : Wire n)
  | or (a b : Wire n)
  | not (a : Wire n)
  deriving DecidableEq

def Wire.wf {n : Nat} (bound : Nat) : Wire n → Prop
  | .const _ => True
  | .var _ => True
  | .gate idx => idx < bound

def Gate.wf {n : Nat} (bound : Nat) : Gate n → Prop
  | .and a b => a.wf bound ∧ b.wf bound
  | .or a b => a.wf bound ∧ b.wf bound
  | .not a => a.wf bound

def Gate.isNot {n : Nat} : Gate n → Bool
  | .not _ => true
  | _ => false

def Gate.isBin {n : Nat} : Gate n → Bool
  | .and _ _ => true
  | .or _ _ => true
  | .not _ => false

inductive GateSeq (n : Nat) where
  | nil : GateSeq n
  | snoc : GateSeq n → Gate n → GateSeq n

def GateSeq.len {n : Nat} : GateSeq n → Nat
  | .nil => 0
  | .snoc prev _ => prev.len + 1

def GateSeq.WF {n : Nat} : GateSeq n → Prop
  | .nil => True
  | .snoc prev g => prev.WF ∧ g.wf prev.len

def GateSeq.negCount {n : Nat} : GateSeq n → Nat
  | .nil => 0
  | .snoc prev g => prev.negCount + (if g.isNot then 1 else 0)

def GateSeq.binSize {n : Nat} : GateSeq n → Nat
  | .nil => 0
  | .snoc prev g => prev.binSize + (if g.isBin then 1 else 0)

def evalWire {n : Nat} (env : Nat → Bool) (x : Vert n) : Wire n → Bool
  | .const b => b
  | .var i => x i
  | .gate idx => env idx

def evalGate {n : Nat} (env : Nat → Bool) (x : Vert n) : Gate n → Bool
  | .and a b => evalWire env x a && evalWire env x b
  | .or a b => evalWire env x a || evalWire env x b
  | .not a => !(evalWire env x a)

def evalSeq {n : Nat} (gs : GateSeq n) (x : Vert n) : Nat → Bool :=
  match gs with
  | .nil => fun _ => false
  | .snoc prev g =>
    let env := evalSeq prev x
    fun idx => if idx = prev.len then evalGate env x g else env idx

structure Circuit (n : Nat) where
  gates : GateSeq n
  out : Wire n
  wf_gates : gates.WF
  wf_out : out.wf gates.len

def Circuit.eval {n : Nat} (C : Circuit n) (x : Vert n) : Bool :=
  evalWire (evalSeq C.gates x) x C.out

def Circuit.binSize {n : Nat} (C : Circuit n) : Nat := C.gates.binSize
def Circuit.negCount {n : Nat} (C : Circuit n) : Nat := C.gates.negCount

structure PairCircuit (n : Nat) where
  gates : GateSeq n
  out1 : Wire n
  out2 : Wire n
  wf_gates : gates.WF
  wf_out1 : out1.wf gates.len
  wf_out2 : out2.wf gates.len

def PairCircuit.eval1 {n : Nat} (C : PairCircuit n) (x : Vert n) : Bool :=
  evalWire (evalSeq C.gates x) x C.out1

def PairCircuit.eval2 {n : Nat} (C : PairCircuit n) (x : Vert n) : Bool :=
  evalWire (evalSeq C.gates x) x C.out2

def PairCircuit.binSize {n : Nat} (C : PairCircuit n) : Nat := C.gates.binSize
def PairCircuit.negCount {n : Nat} (C : PairCircuit n) : Nat := C.gates.negCount

section ClassicalCircuitSizes
open Classical

noncomputable def monoCircuitSizePair {n : Nat} (g1 g2 : Vert n → Bool) : Nat :=
  if h : ∃ s, ∃ C : PairCircuit n, C.eval1 = g1 ∧ C.eval2 = g2 ∧ C.negCount = 0 ∧ C.binSize = s then
    Classical.choose (exists_min_nat h)
  else 0

noncomputable def circuitSizeOneNot {n : Nat} (f : Vert n → Bool) : Nat :=
  if h : ∃ s, ∃ C : Circuit n, C.eval = f ∧ C.negCount ≤ 1 ∧ C.binSize = s then
    Classical.choose (exists_min_nat h)
  else 0

end ClassicalCircuitSizes

/-- Theorem 1 (Connectivity): `Q_n[A \ B]` is connected under double-shadow inclusion. -/
theorem double_shadow_connected_thm {n : Nat} {A B : Vert n → Prop}
    (hA : IsUpset A) (hB : IsUpset B)
    (hBne : ∃ b : Vert n, B b) (hDS : DoubleShadow A B)
    {u v : Vert n} (hu : A u ∧ ¬ B u) (hv : A v ∧ ¬ B v) :
    ReachIn (fun w => A w ∧ ¬ B w) u v := by
  sorry

/-- Theorem 1 (Diameter): `Q_n[A \ B]` has diameter at most `2n`. -/
theorem double_shadow_diameter_le_two_n_thm {n : Nat} {A B : Vert n → Prop}
    (hA : IsUpset A) (hB : IsUpset B)
    (hBne : ∃ b : Vert n, B b) (hDS : DoubleShadow A B)
    {u v : Vert n} (hu : A u ∧ ¬ B u) (hv : A v ∧ ¬ B v) :
    ∃ d : Nat, d ≤ 2 * n ∧ ReachLen (fun w => A w ∧ ¬ B w) u v d := by
  sorry

/-- Theorem 2: Exact negation-optimal formula size for every chain-tight function equals `canonCost`. -/
theorem chainTight_negBudget_formulaSize_eq_thm {n : Nat} {f : Vert n → Bool} {k : Nat}
    (hf : ChainTight f k) :
    formulaSizeNegBudget f k = canonCost f hf := by
  sorry

/-- Theorem 3 (Symmetric): Exact negation-optimal formula size for every symmetric Boolean function. -/
theorem symmetric_negBudget_formulaSize_eq_thm {n : Nat} {f : Vert n → Bool} {w : Nat → Bool}
    (hsym : ∀ x : Vert n, f x = w (weight x)) :
    formulaSizeNegBudget f (prefixDrops w n) =
    ((transList n w).map (fun r => monoFormulaSize (threshold n r))).sum := by
  sorry

/-- Pure-`Nat` Khrapchenko bound for monotone threshold formulas: `r(n - r + 1) ≤ L_m(T_r^n)`. -/
theorem khrapchenko_threshold_mono_thm (n r : Nat) (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    r * (n - r + 1) ≤ monoFormulaSize (threshold n r) := by
  sorry

/-- Theorem 3 (Cubic Parity Blow-Up): `n(n + 1)(n + 2) ≤ 6 * L^(⌊n/2⌋)(XOR_n)`. -/
theorem parity_negBudget_cubic_lower_thm (n : Nat) :
    n * (n + 1) * (n + 2) ≤ 6 * formulaSizeNegBudget (xorN n) (n / 2) := by
  sorry

/-- Theorem 4 (Exact 1-Negation DAG Circuits): exact identity when `f(0^n) = f(1^n) = 0`. -/
theorem one_not_circuit_exact_zero_zero_thm {n : Nat} {f : Vert n → Bool}
    (hf : ChainTight f 1) (h0 : f (zeroVert n) = false) (h1 : f (oneVert n) = false) :
    circuitSizeOneNot f = monoCircuitSizePair (rhoFn f hf 0) (deltaFn f hf 1) + 1 := by
  sorry

/-- Theorem 4 (XOR_3 Separation): `7 ≤ C^(1)(XOR_3)`. -/
theorem xor3_one_not_circuit_ge_seven_thm :
    7 ≤ circuitSizeOneNot (xorN 3) := by
  sorry

end NegationTightFormulas
