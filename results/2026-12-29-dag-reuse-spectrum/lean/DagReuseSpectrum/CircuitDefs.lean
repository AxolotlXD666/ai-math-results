module

@[expose] public section

/-!
# General Fan-Out DAG Boolean Circuits, Bases, and the Euler Wire-Split Identity

Defines fan-in-2 single-output DAG circuits over the four standard bases
`B_m`, `DM_0`, `U_2`, and `B_2`, the wire-split reuse budget `R(C)`,
reuse-bounded complexity `C_{B, R}(f)`, and proves Theorem 2(a):
for every dead-free circuit `C`, `C.size + 1 = C.W_in + C.reuse`.
-/

namespace DagReuseSpectrum

/-! ### Elementary `Nat` minimization (zero external dependencies) -/

theorem exists_min_nat (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  classical
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases hlt : ∃ k, k < n ∧ P k
      · obtain ⟨k, hkn, hk⟩ := hlt
        exact ih k hkn hk
      · refine ⟨n, hn, fun k hk => ?_⟩
        by_cases hkn : k < n
        · exact False.elim (hlt ⟨k, hkn, hk⟩)
        · omega

noncomputable def natMin (P : Nat → Prop) (h : ∃ n, P n) : Nat :=
  Classical.choose (exists_min_nat P h)

theorem natMin_spec {P : Nat → Prop} (h : ∃ n, P n) : P (natMin P h) :=
  (Classical.choose_spec (exists_min_nat P h)).1

theorem natMin_le {P : Nat → Prop} (h : ∃ n, P n) {k : Nat} (hk : P k) :
    natMin P h ≤ k :=
  (Classical.choose_spec (exists_min_nat P h)).2 k hk

/-! ### Bases, Gate Operations, Signals, and DAG Circuits -/

/-- The four standard binary circuit bases, ordered by inclusion `Bm ⊆ DM0 ⊆ U2 ⊆ B2`. -/
inductive Basis where
  | Bm   -- Monotone `{AND, OR}` with positive inputs only
  | DM0  -- De Morgan `{AND, OR}` with negations only at primary inputs
  | U2   -- All AND/OR-type binary gates (free wire inversions anywhere)
  | B2   -- All 16 binary gates (`U2` plus `XOR`/`XNOR`)
  deriving DecidableEq, Repr

/-- Binary gate operation. -/
inductive GateOp where
  | and2 (na nb : Bool)   -- `(a ^^ na) && (b ^^ nb)`
  | or2  (na nb : Bool)   -- `(a ^^ na) || (b ^^ nb)`
  | xor2 (inv : Bool)     -- `(a ^^ b) ^^ inv`
  deriving DecidableEq, Repr

@[simp] def GateOp.eval : GateOp → Bool → Bool → Bool
  | .and2 na nb, a, b => (xor a na) && (xor b nb)
  | .or2  na nb, a, b => (xor a na) || (xor b nb)
  | .xor2 inv,   a, b => xor (xor a b) inv

@[simp] def GateOp.flipL : GateOp → GateOp
  | .and2 na nb => .and2 (!na) nb
  | .or2  na nb => .or2  (!na) nb
  | .xor2 inv   => .xor2 (!inv)

@[simp] def GateOp.flipR : GateOp → GateOp
  | .and2 na nb => .and2 na (!nb)
  | .or2  na nb => .or2  na (!nb)
  | .xor2 inv   => .xor2 (!inv)

@[simp] def GateOp.negOut : GateOp → GateOp
  | .and2 na nb => .or2  (!na) (!nb)
  | .or2  na nb => .and2 (!na) (!nb)
  | .xor2 inv   => .xor2 (!inv)

theorem GateOp.eval_flipL (op : GateOp) (a b : Bool) :
    op.flipL.eval a b = op.eval (!a) b := by
  cases op with
  | and2 na nb => cases na <;> cases nb <;> cases a <;> cases b <;> rfl
  | or2 na nb  => cases na <;> cases nb <;> cases a <;> cases b <;> rfl
  | xor2 inv   => cases inv <;> cases a <;> cases b <;> rfl

theorem GateOp.eval_flipR (op : GateOp) (a b : Bool) :
    op.flipR.eval a b = op.eval a (!b) := by
  cases op with
  | and2 na nb => cases na <;> cases nb <;> cases a <;> cases b <;> rfl
  | or2 na nb  => cases na <;> cases nb <;> cases a <;> cases b <;> rfl
  | xor2 inv   => cases inv <;> cases a <;> cases b <;> rfl

theorem GateOp.eval_negOut (op : GateOp) (a b : Bool) :
    op.negOut.eval a b = !(op.eval a b) := by
  cases op with
  | and2 na nb => cases na <;> cases nb <;> cases a <;> cases b <;> rfl
  | or2 na nb  => cases na <;> cases nb <;> cases a <;> cases b <;> rfl
  | xor2 inv   => cases inv <;> cases a <;> cases b <;> rfl

/-- Whether a `GateOp` is permitted in basis `B`. -/
def Basis.allowsOp : Basis → GateOp → Prop
  | .Bm,  op => op = .and2 false false ∨ op = .or2 false false
  | .DM0, op => op = .and2 false false ∨ op = .or2 false false
  | .U2,  op => match op with | .xor2 _ => False | _ => True
  | .B2,  _  => True

/-- Signal source feeding a gate pin or circuit output. -/
inductive Sig (n : Nat) where
  | inp  (v : Fin n) (pol : Bool)  -- `pol = true` is `x_v`, `pol = false` is `¬x_v`
  | gate (idx : Nat)               -- internal gate `idx`
  deriving DecidableEq, Repr

/-- Output wire of a single-output circuit. -/
inductive OutWire (n : Nat) where
  | inp  (v : Fin n) (pol : Bool)
  | gate (idx : Nat) (pol : Bool)  -- `pol = true` is `+g_idx`, `pol = false` is `¬g_idx`
  deriving DecidableEq, Repr

/-- Basis constraints on a signal wire. -/
def Basis.allowsSig : Basis → Sig n → Prop
  | .Bm, .inp _ pol => pol = true
  | _,   _          => True

/-- Basis constraints on the output wire. -/
def Basis.allowsOut : Basis → OutWire n → Prop
  | .Bm,  .inp  _ pol => pol = true
  | .Bm,  .gate _ pol => pol = true
  | .DM0, .gate _ pol => pol = true
  | _,    _           => True

/-- Monotonicity of basis permissions: `Bm ⊆ DM0 ⊆ U2 ⊆ B2`. -/
def Basis.le : Basis → Basis → Prop
  | .Bm,  _    => True
  | .DM0, .Bm  => False
  | .DM0, _    => True
  | .U2,  .U2  => True
  | .U2,  .B2  => True
  | .U2,  _    => False
  | .B2,  .B2  => True
  | .B2,  _    => False

theorem Basis.allowsOp_mono {B₁ B₂ : Basis} (h : B₁.le B₂) {op : GateOp}
    (hop : B₁.allowsOp op) : B₂.allowsOp op := by
  cases B₁ <;> cases B₂ <;> cases op <;> simp [Basis.le, Basis.allowsOp] at h hop ⊢ <;> exact hop

theorem Basis.allowsSig_mono {B₁ B₂ : Basis} (h : B₁.le B₂) {s : Sig n}
    (hs : B₁.allowsSig s) : B₂.allowsSig s := by
  cases B₁ <;> cases B₂ <;> cases s <;> simp [Basis.le, Basis.allowsSig] at h hs ⊢
  exact hs

theorem Basis.allowsOut_mono {B₁ B₂ : Basis} (h : B₁.le B₂) {o : OutWire n}
    (ho : B₁.allowsOut o) : B₂.allowsOut o := by
  cases B₁ <;> cases B₂ <;> cases o <;> simp [Basis.le, Basis.allowsOut] at h ho ⊢
  all_goals exact ho

/-- A single binary internal gate. -/
structure Gate (n : Nat) where
  op : GateOp
  l  : Sig n
  r  : Sig n
  deriving DecidableEq, Repr

/-- Whether signal `s` only references gate indices strictly less than `bound`. -/
def Sig.wf (bound : Nat) : Sig n → Prop
  | .inp _ _ => True
  | .gate k  => k < bound

/-- Whether output wire only references gate indices strictly less than `bound`. -/
def OutWire.wf (bound : Nat) : OutWire n → Prop
  | .inp _ _  => True
  | .gate k _ => k < bound

/-- A single-output fan-in-2 DAG circuit over basis `B` on `n` Boolean variables. -/
structure Circuit (B : Basis) (n : Nat) where
  gates   : List (Gate n)
  out     : OutWire n
  wfGates : ∀ i (hi : i < gates.length),
      let g := gates[i]
      B.allowsOp g.op ∧ B.allowsSig g.l ∧ B.allowsSig g.r ∧ g.l.wf i ∧ g.r.wf i
  wfOut   : B.allowsOut out ∧ out.wf gates.length

/-- Number of internal binary gates `s(C)`. -/
def Circuit.size (C : Circuit B n) : Nat := C.gates.length

/-- Lift a circuit from a smaller basis `B₁` to a larger basis `B₂`. -/
def Circuit.castBasis {B₁ B₂ : Basis} (h : B₁.le B₂) (C : Circuit B₁ n) : Circuit B₂ n where
  gates := C.gates
  out := C.out
  wfGates := fun i hi => by
    have ⟨h1, h2, h3, h4, h5⟩ := C.wfGates i hi
    exact ⟨Basis.allowsOp_mono h h1, Basis.allowsSig_mono h h2, Basis.allowsSig_mono h h3, h4, h5⟩
  wfOut := ⟨Basis.allowsOut_mono h C.wfOut.1, C.wfOut.2⟩

/-- Evaluate a prefix of gates sequentially, producing the list of gate output values. -/
def evalSig (α : Fin n → Bool) (vals : List Bool) : Sig n → Bool
  | .inp v pol => if pol then α v else !(α v)
  | .gate k    => vals.getD k false

def evalGatesAux (α : Fin n → Bool) : List (Gate n) → List Bool → List Bool
  | [],      acc => acc
  | g :: gs, acc =>
      let v := g.op.eval (evalSig α acc g.l) (evalSig α acc g.r)
      evalGatesAux α gs (acc ++ [v])

def Circuit.gateVals (C : Circuit B n) (α : Fin n → Bool) : List Bool :=
  evalGatesAux α C.gates []

def Circuit.eval (C : Circuit B n) (α : Fin n → Bool) : Bool :=
  let vals := C.gateVals α
  match C.out with
  | .inp v pol  => if pol then α v else !(α v)
  | .gate k pol => if pol then vals.getD k false else !(vals.getD k false)

theorem evalGatesAux_length (α : Fin n → Bool) (gs : List (Gate n)) (acc : List Bool) :
    (evalGatesAux α gs acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [evalGatesAux]
  | cons g gs ih =>
      simp only [evalGatesAux, ih, List.length_append, List.length_cons, List.length_nil]
      omega

theorem Circuit.gateVals_length (C : Circuit B n) (α : Fin n → Bool) :
    (C.gateVals α).length = C.size := by
  simp [Circuit.gateVals, Circuit.size, evalGatesAux_length]

theorem evalGatesAux_prefix (α : Fin n → Bool) (gs : List (Gate n)) (acc : List Bool)
    (k : Nat) (hk : k < acc.length) :
    (evalGatesAux α gs acc).getD k false = acc.getD k false := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      simp only [evalGatesAux]
      have hk' : k < (acc ++ [g.op.eval (evalSig α acc g.l) (evalSig α acc g.r)]).length := by
        simp; omega
      rw [ih _ hk']
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

theorem evalGatesAux_getD (α : Fin n → Bool) (gs : List (Gate n)) (acc : List Bool)
    (i : Nat) (hi : i < gs.length) :
    (evalGatesAux α gs acc).getD (acc.length + i) false =
      let pref := evalGatesAux α (gs.take i) acc
      let g := gs[i]
      g.op.eval (evalSig α pref g.l) (evalSig α pref g.r) := by
  induction gs generalizing acc i with
  | nil => simp at hi
  | cons g gs ih =>
      cases i with
      | zero =>
          simp only [evalGatesAux, List.take_zero, Nat.add_zero, List.getElem_cons_zero]
          have hk : acc.length < (acc ++ [g.op.eval (evalSig α acc g.l) (evalSig α acc g.r)]).length := by
            simp
          rw [evalGatesAux_prefix α gs _ acc.length hk]
          simp [List.getD_eq_getElem?_getD]
      | succ i =>
          simp only [evalGatesAux, List.take_succ_cons, List.getElem_cons_succ]
          have hi' : i < gs.length := Nat.lt_of_succ_lt_succ hi
          have h := ih (acc ++ [g.op.eval (evalSig α acc g.l) (evalSig α acc g.r)]) i hi'
          simp only [List.length_append, List.length_singleton] at h
          have heq : acc.length + (i + 1) = acc.length + 1 + i := by omega
          rw [heq]
          exact h

theorem Circuit.gateVals_getD (C : Circuit B n) (α : Fin n → Bool)
    (i : Nat) (hi : i < C.gates.length) :
    (C.gateVals α).getD i false =
      let g := C.gates[i]
      g.op.eval (evalSig α (C.gateVals α) g.l) (evalSig α (C.gateVals α) g.r) := by
  have h1 := evalGatesAux_getD α C.gates [] i hi
  simp only [List.length_nil, Nat.zero_add] at h1
  rw [Circuit.gateVals, h1]
  have hpref_len : (evalGatesAux α (C.gates.take i) []).length = i := by
    rw [evalGatesAux_length, List.length_nil, Nat.zero_add, List.length_take]
    exact Nat.min_eq_left (Nat.le_of_lt hi)
  have hsplit : C.gates = C.gates.take i ++ C.gates.drop i := (List.take_append_drop i C.gates).symm
  have heval_split : ∀ (gs1 gs2 : List (Gate n)) (acc : List Bool),
      evalGatesAux α (gs1 ++ gs2) acc = evalGatesAux α gs2 (evalGatesAux α gs1 acc) := by
    intro gs1 gs2
    induction gs1 with
    | nil => intro acc; rfl
    | cons a as ih => intro acc; exact ih _
  have hget : ∀ k, k < i →
      (evalGatesAux α C.gates []).getD k false =
      (evalGatesAux α (C.gates.take i) []).getD k false := by
    intro k hk
    have h1eq : evalGatesAux α C.gates [] =
        evalGatesAux α (C.gates.drop i) (evalGatesAux α (C.gates.take i) []) := by
      rw [← heval_split, ← hsplit]
    rw [h1eq]
    exact evalGatesAux_prefix α (C.gates.drop i) _ k (by rw [hpref_len]; exact hk)
  have ⟨_, _, _, hwl, hwr⟩ := C.wfGates i hi
  have hsig : ∀ s : Sig n, s.wf i →
      evalSig α (evalGatesAux α (C.gates.take i) []) s =
      evalSig α (evalGatesAux α C.gates []) s := by
    intro s hs
    cases s with
    | inp v pol => rfl
    | gate k => exact (hget k hs).symm
  dsimp only
  rw [hsig _ hwl, hsig _ hwr]

theorem Circuit.castBasis_eval {B₁ B₂ : Basis} (h : B₁.le B₂) (C : Circuit B₁ n)
    (α : Fin n → Bool) : (C.castBasis h).eval α = C.eval α := rfl

/-! ### Wire Counts, Out-Degree, Reuse Budget `R(C)`, and Euler Wire-Split Identity -/

/-- Indicator `1` if signal `s` is a primary input literal, `0` otherwise. -/
def Sig.isInpNat : Sig n → Nat
  | .inp _ _ => 1
  | .gate _  => 0

/-- Indicator `1` if signal `s` is internal gate `k`, `0` otherwise. -/
def Sig.isGateNat (k : Nat) : Sig n → Nat
  | .inp _ _ => 0
  | .gate j  => if j == k then 1 else 0

/-- Indicator `1` if output wire is a primary input literal, `0` otherwise. -/
def OutWire.isInpNat : OutWire n → Nat
  | .inp _ _  => 1
  | .gate _ _ => 0

/-- Indicator `1` if output wire is internal gate `k`, `0` otherwise. -/
def OutWire.isGateNat (k : Nat) : OutWire n → Nat
  | .inp _ _  => 0
  | .gate j _ => if j == k then 1 else 0

/-- Number of primary-input literal wires carrying variable `v` (in either polarity). -/
def Sig.varCount (v : Fin n) : Sig n → Nat
  | .inp u _ => if u == v then 1 else 0
  | .gate _  => 0

def OutWire.varCount (v : Fin n) : OutWire n → Nat
  | .inp u _  => if u == v then 1 else 0
  | .gate _ _ => 0

/-- Total primary-input literal wires of variable `v` in circuit `C`. -/
def Circuit.varWires (C : Circuit B n) (v : Fin n) : Nat :=
  (C.gates.map (fun g => g.l.varCount v + g.r.varCount v)).sum + C.out.varCount v

/-- Total primary-input literal wires `W_in(C)`. -/
def Circuit.W_in (C : Circuit B n) : Nat :=
  (C.gates.map (fun g => g.l.isInpNat + g.r.isInpNat)).sum + C.out.isInpNat

/-- Out-degree `outDeg(C, k)` of internal gate `k` (counting external circuit output as `+1`). -/
def Circuit.outDeg (C : Circuit B n) (k : Nat) : Nat :=
  (C.gates.map (fun g => g.l.isGateNat k + g.r.isGateNat k)).sum + C.out.isGateNat k

/-- Dead-free property: every internal gate `k < C.size` has `outDeg C k ≥ 1`. -/
def Circuit.IsDeadFree (C : Circuit B n) : Prop :=
  ∀ k, k < C.size → 1 ≤ C.outDeg k

/-- Total internal wire-split reuse budget `R(C) = ∑_{k < s} (outDeg(C, k) - 1)`. -/
def Circuit.reuse (C : Circuit B n) : Nat :=
  ((List.range C.size).map (fun k => C.outDeg k - 1)).sum

/-! #### Helper lemmas for double-counting `W_in` and `outDeg` -/

theorem list_sum_map_zero {α : Type} (L : List α) :
    (L.map (fun _ => (0 : Nat))).sum = 0 := by
  induction L with
  | nil => rfl
  | cons _ xs ih => simpa using ih

theorem list_sum_map_add {α : Type} (L : List α) (f g : α → Nat) :
    (L.map (fun x => f x + g x)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

theorem list_sum_swap {α β : Type} (L1 : List α) (L2 : List β) (f : α → β → Nat) :
    (L1.map (fun x => (L2.map (fun y => f x y)).sum)).sum =
    (L2.map (fun y => (L1.map (fun x => f x y)).sum)).sum := by
  induction L1 with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      exact (list_sum_map_zero L2).symm
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [← list_sum_map_add]

theorem sum_range_eq_indicator (s j : Nat) (hj : j < s) :
    ((List.range s).map (fun k => if j == k then (1 : Nat) else 0)).sum = 1 := by
  have hsum : ∀ m, ((List.range m).map (fun k => if j == k then (1 : Nat) else 0)).sum =
      if j < m then 1 else 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih]
        simp only [List.map_singleton, List.sum_singleton]
        by_cases hjm : j < m
        · have hne : (j == m) = false := by simp; omega
          have hjms : j < m + 1 := by omega
          simp [hjm, hne, hjms]
        · by_cases heq : j = m
          · subst heq; simp
          · have hne : (j == m) = false := by simp; omega
            have hjms : ¬ j < m + 1 := by omega
            simp [hjm, hne, hjms]
  rw [hsum s]
  simp [hj]

theorem sum_range_isGateNat (s : Nat) (sig : Sig n) (hwf : sig.wf s) :
    ((List.range s).map (fun k => sig.isGateNat k)).sum + sig.isInpNat = 1 := by
  cases sig with
  | inp v pol =>
      simp only [Sig.isGateNat, Sig.isInpNat, list_sum_map_zero]
  | gate j =>
      simp only [Sig.wf] at hwf
      simp only [Sig.isGateNat, Sig.isInpNat, Nat.add_zero]
      exact sum_range_eq_indicator s j hwf

theorem sum_range_outIsGateNat (s : Nat) (o : OutWire n) (hwf : o.wf s) :
    ((List.range s).map (fun k => o.isGateNat k)).sum + o.isInpNat = 1 := by
  cases o with
  | inp v pol =>
      simp only [OutWire.isGateNat, OutWire.isInpNat, list_sum_map_zero]
  | gate j pol =>
      simp only [OutWire.wf] at hwf
      simp only [OutWire.isGateNat, OutWire.isInpNat, Nat.add_zero]
      exact sum_range_eq_indicator s j hwf

theorem sig_wf_mono {s1 s2 : Nat} (h : s1 ≤ s2) {sig : Sig n} (hwf : sig.wf s1) : sig.wf s2 := by
  cases sig with
  | inp _ _ => trivial
  | gate k => exact Nat.lt_of_lt_of_le hwf h

/-- Total wire balance for any circuit `C`: `∑_{k < s} outDeg(C, k) + W_in(C) = 2 * s + 1`. -/
theorem Circuit.wire_balance (C : Circuit B n) :
    ((List.range C.size).map (fun k => C.outDeg k)).sum + C.W_in = 2 * C.size + 1 := by
  simp only [Circuit.outDeg, Circuit.W_in]
  rw [list_sum_map_add]
  rw [list_sum_swap (List.range C.size) C.gates (fun k g => g.l.isGateNat k + g.r.isGateNat k)]
  have hout := sum_range_outIsGateNat C.size C.out C.wfOut.2
  have hgates : ∀ (gs : List (Gate n)),
      (∀ g ∈ gs, g.l.wf C.size ∧ g.r.wf C.size) →
      (gs.map (fun g => ((List.range C.size).map (fun k => g.l.isGateNat k + g.r.isGateNat k)).sum)).sum +
      (gs.map (fun g => g.l.isInpNat + g.r.isInpNat)).sum = 2 * gs.length := by
    intro gs hwf
    induction gs with
    | nil => simp
    | cons g gs ih =>
        have hg := hwf g (by simp)
        have hgs : ∀ g' ∈ gs, g'.l.wf C.size ∧ g'.r.wf C.size := fun g' hg' => hwf g' (by simp [hg'])
        have ih' := ih hgs
        have hl := sum_range_isGateNat C.size g.l hg.1
        have hr := sum_range_isGateNat C.size g.r hg.2
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [list_sum_map_add]
        omega
  have hwf_all : ∀ g ∈ C.gates, g.l.wf C.size ∧ g.r.wf C.size := by
    intro g hg
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    have ⟨_, _, _, hwl, hwr⟩ := C.wfGates i hi
    exact ⟨sig_wf_mono (Nat.le_of_lt hi) hwl, sig_wf_mono (Nat.le_of_lt hi) hwr⟩
  have hg_sum := hgates C.gates hwf_all
  have hlen : C.size = C.gates.length := rfl
  omega

/-- **Theorem 2(a) (Euler Wire-Split Identity):**
For every dead-free single-output fan-in-2 DAG circuit `C`,
`C.size + 1 = C.W_in + C.reuse`. -/
theorem Circuit.euler_wire_split (C : Circuit B n) (hdf : C.IsDeadFree) :
    C.size + 1 = C.W_in + C.reuse := by
  have hbal := C.wire_balance
  have hsplit : ∀ (L : List Nat), (∀ k ∈ L, 1 ≤ C.outDeg k) →
      (L.map (fun k => C.outDeg k)).sum = L.length + (L.map (fun k => C.outDeg k - 1)).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons k ks ih =>
        have hk := hL k (by simp)
        have hks := ih (fun x hx => hL x (by simp [hx]))
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
  have hrange := hsplit (List.range C.size) (fun k hk => hdf k (List.mem_range.mp hk))
  rw [List.length_range] at hrange
  simp only [Circuit.reuse]
  omega

/-- Sum of `varWires` over all variables `v : Fin n` equals `W_in`. -/
theorem sum_fin_varCount_sig (n : Nat) (s : Sig n) :
    ((List.finRange n).map (fun v => s.varCount v)).sum = s.isInpNat := by
  cases s with
  | gate k =>
      simp only [Sig.varCount, Sig.isInpNat, list_sum_map_zero]
  | inp u pol =>
      have hcount : ∀ (L : List (Fin n)), L.Nodup →
          (L.map (fun v => if u == v then 1 else 0)).sum = if u ∈ L then 1 else 0 := by
        intro L hnd
        induction L with
        | nil => simp
        | cons x xs ih =>
            rw [List.nodup_cons] at hnd
            simp only [List.map_cons, List.sum_cons, ih hnd.2, List.mem_cons]
            by_cases hux : u = x
            · subst hux; simp [hnd.1]
            · have hne : (u == x) = false := by simp [hux]
              simp [hne, hux]
      have h := hcount (List.finRange n) (List.nodup_finRange n)
      have hmem : u ∈ List.finRange n := List.mem_finRange u
      simpa [Sig.varCount, Sig.isInpNat, hmem] using h

theorem sum_fin_varCount_out (n : Nat) (o : OutWire n) :
    ((List.finRange n).map (fun v => o.varCount v)).sum = o.isInpNat := by
  cases o with
  | gate k pol =>
      simp only [OutWire.varCount, OutWire.isInpNat, list_sum_map_zero]
  | inp u pol =>
      have hcount : ∀ (L : List (Fin n)), L.Nodup →
          (L.map (fun v => if u == v then 1 else 0)).sum = if u ∈ L then 1 else 0 := by
        intro L hnd
        induction L with
        | nil => simp
        | cons x xs ih =>
            rw [List.nodup_cons] at hnd
            simp only [List.map_cons, List.sum_cons, ih hnd.2, List.mem_cons]
            by_cases hux : u = x
            · subst hux; simp [hnd.1]
            · have hne : (u == x) = false := by simp [hux]
              simp [hne, hux]
      have h := hcount (List.finRange n) (List.nodup_finRange n)
      have hmem : u ∈ List.finRange n := List.mem_finRange u
      simpa [OutWire.varCount, OutWire.isInpNat, hmem] using h

theorem Circuit.sum_varWires (C : Circuit B n) :
    ((List.finRange n).map (fun v => C.varWires v)).sum = C.W_in := by
  simp only [Circuit.varWires, Circuit.W_in]
  rw [list_sum_map_add]
  rw [list_sum_swap (List.finRange n) C.gates (fun v g => g.l.varCount v + g.r.varCount v)]
  rw [sum_fin_varCount_out]
  have hmap : C.gates.map (fun g => ((List.finRange n).map (fun v => g.l.varCount v + g.r.varCount v)).sum) =
              C.gates.map (fun g => g.l.isInpNat + g.r.isInpNat) := by
    apply List.map_congr_left
    intro g _
    rw [list_sum_map_add, sum_fin_varCount_sig, sum_fin_varCount_sig]
  rw [hmap]

/-! ### Reuse-Bounded Circuit Complexity `circuitSize` -/

/-- Whether a circuit satisfies reuse budget `R` (`none` means unrestricted `R = ∞`). -/
def Circuit.withinReuse (C : Circuit B n) : Option Nat → Prop
  | none   => True
  | some R => C.reuse ≤ R

/-- Predicate: `f` is computable over basis `B` with reuse budget `R` and size `s`. -/
def HasCircuit (B : Basis) (R : Option Nat) (f : (Fin n → Bool) → Bool) (s : Nat) : Prop :=
  ∃ C : Circuit B n, C.size = s ∧ C.withinReuse R ∧ C.eval = f

/-- Minimum circuit size `C_{B, R}(f)` (defined when `∃ s, HasCircuit B R f s`). -/
noncomputable def circuitSize (B : Basis) (R : Option Nat)
    (f : (Fin n → Bool) → Bool) (hex : ∃ s, HasCircuit B R f s) : Nat :=
  natMin (HasCircuit B R f) hex

theorem circuitSize_spec {B : Basis} {R : Option Nat} {f : (Fin n → Bool) → Bool}
    (hex : ∃ s, HasCircuit B R f s) :
    HasCircuit B R f (circuitSize B R f hex) :=
  natMin_spec hex

theorem circuitSize_le {B : Basis} {R : Option Nat} {f : (Fin n → Bool) → Bool}
    (hex : ∃ s, HasCircuit B R f s) {C : Circuit B n}
    (hr : C.withinReuse R) (he : C.eval = f) :
    circuitSize B R f hex ≤ C.size :=
  natMin_le hex ⟨C, rfl, hr, he⟩

theorem circuitSize_le_of_le_basis {B₁ B₂ : Basis} (hB : B₁.le B₂) {R : Option Nat}
    {f : (Fin n → Bool) → Bool}
    (hex1 : ∃ s, HasCircuit B₁ R f s) (hex2 : ∃ s, HasCircuit B₂ R f s) :
    circuitSize B₂ R f hex2 ≤ circuitSize B₁ R f hex1 := by
  obtain ⟨C, hs, hr, he⟩ := circuitSize_spec hex1
  have hle := circuitSize_le hex2 (C := C.castBasis hB) hr (by funext α; exact congrFun he α)
  have hsz : (C.castBasis hB).size = C.size := rfl
  omega

theorem circuitSize_mono_reuse {B : Basis} {R1 R2 : Option Nat}
    (hR : match R1, R2 with | some r1, some r2 => r1 ≤ r2 | _, none => True | none, some _ => False)
    {f : (Fin n → Bool) → Bool}
    (hex1 : ∃ s, HasCircuit B R1 f s) (hex2 : ∃ s, HasCircuit B R2 f s) :
    circuitSize B R2 f hex2 ≤ circuitSize B R1 f hex1 := by
  obtain ⟨C, hs, hr, he⟩ := circuitSize_spec hex1
  have hr2 : C.withinReuse R2 := by
    cases R1 <;> cases R2 <;> simp [Circuit.withinReuse] at hR hr ⊢
    exact Nat.le_trans hr hR
  have hle := circuitSize_le hex2 hr2 he
  omega

/-- Basic target Boolean functions. -/
def and2Fn (α : Fin 2 → Bool) : Bool := α 0 && α 1
def or2Fn  (α : Fin 2 → Bool) : Bool := α 0 || α 1
def xor2Fn (α : Fin 2 → Bool) : Bool := xor (α 0) (α 1)
def maj3Fn (α : Fin 3 → Bool) : Bool := (α 0 && α 1) || (α 2 && (α 0 || α 1))

/-- Disjoint block composition `(f ◇ g)(X_0, ..., X_{n-1}) = f(g(X_0), ..., g(X_{n-1}))`. -/
def comp {n m : Nat} (f : (Fin n → Bool) → Bool) (g : (Fin m → Bool) → Bool) :
    (Fin (n * m) → Bool) → Bool :=
  fun α => f (fun i => g (fun j => α ⟨i.val * m + j.val, by
    have hi : i.val + 1 ≤ n := i.isLt
    have hj : j.val < m := j.isLt
    calc i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left hj _
      _ = (i.val + 1) * m := by rw [Nat.succ_mul]
      _ ≤ n * m := Nat.mul_le_mul_right m hi⟩))

/-- `f` depends essentially on variable `v`. -/
def DependsOn (f : (Fin n → Bool) → Bool) (v : Fin n) : Prop :=
  ∃ α : Fin n → Bool, f (fun u => if u == v then false else α u) ≠
                      f (fun u => if u == v then true  else α u)

def DependsOnAll (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ v : Fin n, DependsOn f v

def IsConstant (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ b : Bool, ∀ α, f α = b

/-- Variable `v` is binetic in `f` if `f` has both a strictly increasing and a strictly
decreasing 1-D restriction in `v`. -/
def IsBinetic (f : (Fin n → Bool) → Bool) (v : Fin n) : Prop :=
  (∃ α : Fin n → Bool, f (fun u => if u == v then false else α u) = false ∧
                       f (fun u => if u == v then true  else α u) = true) ∧
  (∃ β : Fin n → Bool, f (fun u => if u == v then false else β u) = true ∧
                       f (fun u => if u == v then true  else β u) = false)

/-- Iterated ternary majority `MAJ_3^{◇ h}` on `3^h` variables. -/
def iterMaj3 : (h : Nat) → (Fin (3 ^ h) → Bool) → Bool
  | 0,     α => α ⟨0, by simp⟩
  | h + 1, α =>
      maj3Fn (fun i => iterMaj3 h (fun j => α ⟨i.val * 3 ^ h + j.val, by
        have hi : i.val + 1 ≤ 3 := i.isLt
        have hj : j.val < 3 ^ h := j.isLt
        have hp : 3 ^ (h + 1) = 3 * 3 ^ h := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hp]
        calc i.val * 3 ^ h + j.val < i.val * 3 ^ h + 3 ^ h := Nat.add_lt_add_left hj _
          _ = (i.val + 1) * 3 ^ h := by rw [Nat.succ_mul]
          _ ≤ 3 * 3 ^ h := Nat.mul_le_mul_right _ hi⟩))

/-- `IP_4(x_0, x_1, x_2, x_3) = (x_0 ∧ x_1) ⊕ (x_2 ∧ x_3)`. -/
def ip4Fn (α : Fin 4 → Bool) : Bool := xor (α 0 && α 1) (α 2 && α 3)

end DagReuseSpectrum
