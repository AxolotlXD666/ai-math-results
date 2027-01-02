module

public import DagReuseSpectrum.CircuitDefs

@[expose] public section

/-!
# DAG Circuit Simplification, Wire-Reuse Potential, and Universal `R`-Reuse Projection Lifting

Implements the `SimpDAG` (`List (Option (ExtGate n))`) simplification engine supporting:
1. Dead-gate elimination (`deleteDead`)
2. Constant-gate collapse (`collapseConst`)
3. Unary-gate bypass (`bypassUnary`)
4. Compaction back to a dead-free `Circuit B n` (`compact`)

Proves monotonicity of both reuse `R(D)` and the wire-reuse potential `Φ(D) = W_in(D) + R(D)`,
yielding:
- Dead-free reduction for arbitrary circuits (`Circuit.toDeadFree`),
- Exact gate-drop lemmas (`restrict_drop_1`, `restrict_drop_2`, `restrict_drop_3`) for gate elimination,
- **Theorem 2(b) (`universal_reuse_lifting`)**:
  `C_{B, R}(f ◇ g) ≥ min_{0 ≤ r ≤ R} (m * C_{B, r}(f) - (m - 1) * (r - 1))`.
-/

namespace DagReuseSpectrum

/-! ### Extended DAGs with optional (deleted) gates and constant signals -/

inductive ExtSig (n : Nat) where
  | const (b : Bool)
  | inp   (v : Fin n) (pol : Bool)
  | gate  (idx : Nat)
  deriving DecidableEq, Repr

inductive ExtOut (n : Nat) where
  | const (b : Bool)
  | inp   (v : Fin n) (pol : Bool)
  | gate  (idx : Nat) (pol : Bool)
  deriving DecidableEq, Repr

structure ExtGate (n : Nat) where
  op : GateOp
  l  : ExtSig n
  r  : ExtSig n
  deriving DecidableEq, Repr

def Basis.allowsExtSig : Basis → ExtSig n → Prop
  | .Bm, .inp _ pol => pol = true
  | _,   _          => True

def Basis.allowsExtOut : Basis → ExtOut n → Prop
  | .Bm,  .inp  _ pol => pol = true
  | .Bm,  .gate _ pol => pol = true
  | .DM0, .gate _ pol => pol = true
  | _,    _           => True

def ExtSig.wf (bound : Nat) (gs : List (Option (ExtGate n))) : ExtSig n → Prop
  | .const _ => True
  | .inp _ _ => True
  | .gate k  => k < bound ∧ (gs.getD k none).isSome = true

def ExtOut.wf (bound : Nat) (gs : List (Option (ExtGate n))) : ExtOut n → Prop
  | .const _  => True
  | .inp _ _  => True
  | .gate k _ => k < bound ∧ (gs.getD k none).isSome = true

structure SimpDAG (B : Basis) (n : Nat) where
  gates   : List (Option (ExtGate n))
  out     : ExtOut n
  wfGates : ∀ i (hi : i < gates.length),
      match gates[i] with
      | none   => True
      | some g =>
          B.allowsOp g.op ∧ B.allowsExtSig g.l ∧ B.allowsExtSig g.r ∧
          g.l.wf i gates ∧ g.r.wf i gates
  wfOut   : B.allowsExtOut out ∧ out.wf gates.length gates

def SimpDAG.activeSize (D : SimpDAG B n) : Nat :=
  (D.gates.map (fun og => if og.isSome then 1 else 0)).sum

def ExtSig.isInpNat : ExtSig n → Nat
  | .inp _ _ => 1
  | _        => 0

def ExtSig.isGateNat (k : Nat) : ExtSig n → Nat
  | .gate j => if j == k then 1 else 0
  | _       => 0

def ExtOut.isInpNat : ExtOut n → Nat
  | .inp _ _ => 1
  | _        => 0

def ExtOut.isGateNat (k : Nat) : ExtOut n → Nat
  | .gate j _ => if j == k then 1 else 0
  | _         => 0

def ExtGate.W_in (g : ExtGate n) : Nat := g.l.isInpNat + g.r.isInpNat
def ExtGate.gateCount (k : Nat) (g : ExtGate n) : Nat := g.l.isGateNat k + g.r.isGateNat k

def SimpDAG.W_in (D : SimpDAG B n) : Nat :=
  (D.gates.map (fun og => match og with | none => 0 | some g => g.W_in)).sum + D.out.isInpNat

def SimpDAG.outDeg (D : SimpDAG B n) (k : Nat) : Nat :=
  (D.gates.map (fun og => match og with | none => 0 | some g => g.gateCount k)).sum + D.out.isGateNat k

def SimpDAG.reuse (D : SimpDAG B n) : Nat :=
  ((List.range D.gates.length).map (fun k => D.outDeg k - 1)).sum

def SimpDAG.potential (D : SimpDAG B n) : Nat :=
  D.W_in + D.reuse

/-! ### Evaluation of `SimpDAG` -/

def evalExtSig (α : Fin n → Bool) (vals : List Bool) : ExtSig n → Bool
  | .const b   => b
  | .inp v pol => if pol then α v else !(α v)
  | .gate k    => vals.getD k false

def evalExtGatesAux (α : Fin n → Bool) : List (Option (ExtGate n)) → List Bool → List Bool
  | [],            acc => acc
  | none :: gs,    acc => evalExtGatesAux α gs (acc ++ [false])
  | some g :: gs,  acc =>
      let v := g.op.eval (evalExtSig α acc g.l) (evalExtSig α acc g.r)
      evalExtGatesAux α gs (acc ++ [v])

def SimpDAG.gateVals (D : SimpDAG B n) (α : Fin n → Bool) : List Bool :=
  evalExtGatesAux α D.gates []

def evalExtOut (α : Fin n → Bool) (vals : List Bool) : ExtOut n → Bool
  | .const b    => b
  | .inp v pol  => if pol then α v else !(α v)
  | .gate k pol => if pol then vals.getD k false else !(vals.getD k false)

def SimpDAG.eval (D : SimpDAG B n) (α : Fin n → Bool) : Bool :=
  evalExtOut α (D.gateVals α) D.out

theorem evalExtGatesAux_length (α : Fin n → Bool) (gs : List (Option (ExtGate n))) (acc : List Bool) :
    (evalExtGatesAux α gs acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [evalExtGatesAux]
  | cons og gs ih =>
      cases og with
      | none =>
          simp only [evalExtGatesAux, ih, List.length_append, List.length_cons, List.length_nil]
          omega
      | some g =>
          simp only [evalExtGatesAux, ih, List.length_append, List.length_cons, List.length_nil]
          omega

theorem evalExtGatesAux_prefix (α : Fin n → Bool) (gs : List (Option (ExtGate n))) (acc : List Bool)
    (k : Nat) (hk : k < acc.length) :
    (evalExtGatesAux α gs acc).getD k false = acc.getD k false := by
  induction gs generalizing acc with
  | nil => rfl
  | cons og gs ih =>
      cases og with
      | none =>
          simp only [evalExtGatesAux]
          have hk' : k < (acc ++ [false]).length := by simp; omega
          rw [ih _ hk']
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
      | some g =>
          simp only [evalExtGatesAux]
          have hk' : k < (acc ++ [g.op.eval (evalExtSig α acc g.l) (evalExtSig α acc g.r)]).length := by
            simp; omega
          rw [ih _ hk']
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

theorem evalExtGatesAux_append (α : Fin n → Bool) (gs1 gs2 : List (Option (ExtGate n))) (acc : List Bool) :
    evalExtGatesAux α (gs1 ++ gs2) acc = evalExtGatesAux α gs2 (evalExtGatesAux α gs1 acc) := by
  induction gs1 generalizing acc with
  | nil => rfl
  | cons og gs1 ih =>
      cases og <;> exact ih _

theorem evalExtGatesAux_getD_some (α : Fin n → Bool) (gs : List (Option (ExtGate n)))
    (acc : List Bool) (i : Nat) (hi : i < gs.length) (g : ExtGate n) (hg : gs[i] = some g) :
    (evalExtGatesAux α gs acc).getD (acc.length + i) false =
      let pref := evalExtGatesAux α (gs.take i) acc
      g.op.eval (evalExtSig α pref g.l) (evalExtSig α pref g.r) := by
  induction gs generalizing acc i with
  | nil => simp at hi
  | cons og gs ih =>
      cases i with
      | zero =>
          simp only [List.getElem_cons_zero] at hg
          subst hg
          simp only [evalExtGatesAux, List.take_zero, Nat.add_zero]
          have hk : acc.length < (acc ++ [g.op.eval (evalExtSig α acc g.l) (evalExtSig α acc g.r)]).length := by simp
          rw [evalExtGatesAux_prefix α gs _ acc.length hk]
          simp [List.getD_eq_getElem?_getD]
      | succ i =>
          simp only [List.getElem_cons_succ] at hg
          have hi' : i < gs.length := Nat.lt_of_succ_lt_succ hi
          cases og with
          | none =>
              have h := ih (acc ++ [false]) i hi' hg
              simp only [List.length_append, List.length_cons, List.length_nil] at h
              have heq : acc.length + (i + 1) = acc.length + (0 + 1) + i := by omega
              simpa [evalExtGatesAux, List.take_succ_cons, heq] using h
          | some g0 =>
              have h := ih (acc ++ [g0.op.eval (evalExtSig α acc g0.l) (evalExtSig α acc g0.r)]) i hi' hg
              simp only [List.length_append, List.length_cons, List.length_nil] at h
              have heq : acc.length + (i + 1) = acc.length + (0 + 1) + i := by omega
              simpa [evalExtGatesAux, List.take_succ_cons, heq] using h

theorem SimpDAG.gateVals_getD_some (D : SimpDAG B n) (α : Fin n → Bool)
    (i : Nat) (hi : i < D.gates.length) (g : ExtGate n) (hg : D.gates[i] = some g) :
    (D.gateVals α).getD i false =
      g.op.eval (evalExtSig α (D.gateVals α) g.l) (evalExtSig α (D.gateVals α) g.r) := by
  have h1 := evalExtGatesAux_getD_some α D.gates [] i hi g hg
  simp only [List.length_nil, Nat.zero_add] at h1
  rw [SimpDAG.gateVals, h1]
  have hpref_len : (evalExtGatesAux α (D.gates.take i) []).length = i := by
    rw [evalExtGatesAux_length, List.length_nil, Nat.zero_add, List.length_take]
    exact Nat.min_eq_left (Nat.le_of_lt hi)
  have hget : ∀ k, k < i →
      (evalExtGatesAux α D.gates []).getD k false =
      (evalExtGatesAux α (D.gates.take i) []).getD k false := by
    intro k hk
    have hsp : D.gates = D.gates.take i ++ D.gates.drop i := (List.take_append_drop i D.gates).symm
    have h1eq : evalExtGatesAux α D.gates [] =
        evalExtGatesAux α (D.gates.drop i) (evalExtGatesAux α (D.gates.take i) []) := by
      rw [← evalExtGatesAux_append, ← hsp]
    rw [h1eq]
    exact evalExtGatesAux_prefix α (D.gates.drop i) _ k (by rw [hpref_len]; exact hk)
  have hwf := D.wfGates i hi
  rw [hg] at hwf
  have ⟨_, _, _, hwl, hwr⟩ := hwf
  have hsig : ∀ s : ExtSig n, s.wf i D.gates →
      evalExtSig α (evalExtGatesAux α (D.gates.take i) []) s =
      evalExtSig α (evalExtGatesAux α D.gates []) s := by
    intro s hs
    cases s with
    | const _ => rfl
    | inp _ _ => rfl
    | gate k => exact (hget k hs.1).symm
  rw [hsig _ hwl, hsig _ hwr]

/-! ### List helpers for `set` and pointwise inequalities -/

theorem list_sum_le_sum {α : Type} (L : List α) (f g : α → Nat)
    (h : ∀ x ∈ L, f x ≤ g x) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      have hx := h x (by simp)
      have hxs := ih (fun y hy => h y (by simp [hy]))
      simp only [List.map_cons, List.sum_cons]
      omega

theorem list_getD_set_eq {α : Type} (L : List α) (k : Nat) (x d : α) (hk : k < L.length) :
    (L.set k x).getD k d = x := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hk]

theorem list_getD_set_ne {α : Type} (L : List α) (k j : Nat) (x d : α) (hne : k ≠ j) :
    (L.set k x).getD j d = L.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

theorem list_sum_map_set {α : Type} (L : List α) (k : Nat) (hk : k < L.length) (x : α) (f : α → Nat) :
    ((L.set k x).map f).sum + f L[k] = (L.map f).sum + f x := by
  induction L generalizing k with
  | nil => simp at hk
  | cons a as ih =>
      cases k with
      | zero => simp; omega
      | succ k =>
          have hk' : k < as.length := Nat.lt_of_succ_lt_succ hk
          have h := ih k hk'
          simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
          omega

theorem list_sum_eq_zero_iff {α : Type} (L : List α) (f : α → Nat) :
    (L.map f).sum = 0 ↔ ∀ x ∈ L, f x = 0 := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.mem_cons, Nat.add_eq_zero_iff, ih]
      constructor
      · rintro ⟨h1, h2⟩ y (rfl | hy)
        · exact h1
        · exact h2 y hy
      · intro h
        exact ⟨h x (Or.inl rfl), fun y hy => h y (Or.inr hy)⟩

/-! ### Wire-substitution helpers on `ExtSig`, `ExtGate`, `ExtOut` -/

def substSig (k : Nat) (repl : ExtSig n) : ExtSig n → ExtSig n
  | .gate j => if j == k then repl else .gate j
  | s       => s

def substGate (k : Nat) (repl : ExtSig n) (flip : Bool) (g : ExtGate n) : ExtGate n :=
  let op1 := if flip && (g.l == .gate k) then g.op.flipL else g.op
  let op2 := if flip && (g.r == .gate k) then op1.flipR else op1
  ⟨op2, substSig k repl g.l, substSig k repl g.r⟩

def substOut (k : Nat) (repl : ExtSig n) (flip : Bool) : ExtOut n → ExtOut n
  | .gate j pol =>
      if j == k then
        let pol' := if flip then !pol else pol
        match repl with
        | .const b  => .const (if pol' then b else !b)
        | .inp v p  => .inp v (if pol' then p else !p)
        | .gate u   => .gate u pol'
      else .gate j pol
  | o => o

theorem Basis.allowsOp_flipL {B : Basis} {op : GateOp} (hflip : B = .U2 ∨ B = .B2)
    (hop : B.allowsOp op) : B.allowsOp op.flipL := by
  rcases hflip with rfl | rfl <;> cases op <;> simp [Basis.allowsOp] at hop ⊢

theorem Basis.allowsOp_flipR {B : Basis} {op : GateOp} (hflip : B = .U2 ∨ B = .B2)
    (hop : B.allowsOp op) : B.allowsOp op.flipR := by
  rcases hflip with rfl | rfl <;> cases op <;> simp [Basis.allowsOp] at hop ⊢

theorem eval_substSig (α : Fin n → Bool) (vals1 vals2 : List Bool) (k : Nat) (repl : ExtSig n)
    (flip : Bool) (s : ExtSig n)
    (hagree : ∀ j, j ≠ k → vals2.getD j false = vals1.getD j false)
    (hkval : vals1.getD k false = xor (evalExtSig α vals2 repl) flip) :
    (if flip && (s == .gate k) then !(evalExtSig α vals2 (substSig k repl s))
     else evalExtSig α vals2 (substSig k repl s)) = evalExtSig α vals1 s := by
  cases s with
  | const b => simp [substSig, evalExtSig]
  | inp v p => simp [substSig, evalExtSig]
  | gate j =>
      by_cases hjk : j = k
      · subst hjk
        simp only [substSig, beq_self_eq_true, ite_true, Bool.and_true]
        rw [evalExtSig, hkval]
        cases flip <;> cases evalExtSig α vals2 repl <;> simp
      · have hne : (j == k) = false := by simp [hjk]
        have hne2 : (ExtSig.gate j == (ExtSig.gate k : ExtSig n)) = false := by simp [hjk]
        simp only [substSig, hne, hne2, Bool.and_false, Bool.false_eq_true, ite_false, evalExtSig]
        exact hagree j hjk

theorem eval_substGate (α : Fin n → Bool) (vals1 vals2 : List Bool) (k : Nat) (repl : ExtSig n)
    (flip : Bool) (g : ExtGate n)
    (hagree : ∀ j, j ≠ k → vals2.getD j false = vals1.getD j false)
    (hkval : vals1.getD k false = xor (evalExtSig α vals2 repl) flip) :
    let g' := substGate k repl flip g
    g'.op.eval (evalExtSig α vals2 g'.l) (evalExtSig α vals2 g'.r) =
      g.op.eval (evalExtSig α vals1 g.l) (evalExtSig α vals1 g.r) := by
  dsimp only [substGate]
  have hl := eval_substSig α vals1 vals2 k repl flip g.l hagree hkval
  have hr := eval_substSig α vals1 vals2 k repl flip g.r hagree hkval
  cases h1 : (flip && (g.l == .gate k)) <;> cases h2 : (flip && (g.r == .gate k)) <;>
    simp only [h1, h2, Bool.false_eq_true, ite_true, ite_false] at hl hr ⊢
  · rw [hl, hr]
  · rw [GateOp.eval_flipR, hl, hr]
  · rw [GateOp.eval_flipL, hl, hr]
  · rw [GateOp.eval_flipR, GateOp.eval_flipL, hl, hr]

/-! ### Out-degree and `W_in` accounting under `substGate` / `substOut` -/

theorem substSig_isInpNat (k : Nat) (repl s : ExtSig n) :
    (substSig k repl s).isInpNat = s.isInpNat + s.isGateNat k * repl.isInpNat := by
  cases s with
  | const _ => simp [substSig, ExtSig.isInpNat, ExtSig.isGateNat]
  | inp _ _ => simp [substSig, ExtSig.isInpNat, ExtSig.isGateNat]
  | gate j =>
      by_cases hjk : j = k
      · subst hjk; simp [substSig, ExtSig.isInpNat, ExtSig.isGateNat]
      · have hne : (j == k) = false := by simp [hjk]
        simp [substSig, hne, ExtSig.isInpNat, ExtSig.isGateNat]

theorem substOut_isInpNat (k : Nat) (repl : ExtSig n) (flip : Bool) (o : ExtOut n) :
    (substOut k repl flip o).isInpNat = o.isInpNat + o.isGateNat k * repl.isInpNat := by
  cases o with
  | const _ => simp [substOut, ExtOut.isInpNat, ExtOut.isGateNat]
  | inp _ _ => simp [substOut, ExtOut.isInpNat, ExtOut.isGateNat]
  | gate j pol =>
      by_cases hjk : j = k
      · subst hjk
        cases repl <;> simp [substOut, ExtOut.isInpNat, ExtOut.isGateNat, ExtSig.isInpNat]
      · have hne : (j == k) = false := by simp [hjk]
        simp [substOut, hne, ExtOut.isInpNat, ExtOut.isGateNat]

theorem substSig_isGateNat (k m : Nat) (repl s : ExtSig n) (hrepl : repl ≠ .gate k) :
    (substSig k repl s).isGateNat m =
      if m == k then 0 else s.isGateNat m + s.isGateNat k * repl.isGateNat m := by
  cases s with
  | const _ =>
      by_cases hmk : m = k
      · subst hmk; simp [substSig, ExtSig.isGateNat]
      · have hne : (m == k) = false := by simp [hmk]
        simp [substSig, hne, ExtSig.isGateNat]
  | inp _ _ =>
      by_cases hmk : m = k
      · subst hmk; simp [substSig, ExtSig.isGateNat]
      · have hne : (m == k) = false := by simp [hmk]
        simp [substSig, hne, ExtSig.isGateNat]
  | gate j =>
      by_cases hjk : j = k
      · subst hjk
        by_cases hmk : m = j
        · subst hmk
          cases repl with
          | const _ => simp [substSig, ExtSig.isGateNat]
          | inp _ _ => simp [substSig, ExtSig.isGateNat]
          | gate u =>
              have huk : u ≠ m := fun h => hrepl (by rw [h])
              have hne : (u == m) = false := by simp [huk]
              simp [substSig, ExtSig.isGateNat, hne]
        · have hne : (m == j) = false := by simp [hmk]
          have hne2 : (j == m) = false := by simp [Ne.symm hmk]
          simp [substSig, ExtSig.isGateNat, hne, hne2]
      · have hne : (j == k) = false := by simp [hjk]
        by_cases hmk : m = k
        · subst hmk
          simp [substSig, ExtSig.isGateNat, hne]
        · have hne2 : (m == k) = false := by simp [hmk]
          simp [substSig, ExtSig.isGateNat, hne, hne2]

theorem substOut_isGateNat (k m : Nat) (repl : ExtSig n) (flip : Bool) (o : ExtOut n)
    (hrepl : repl ≠ .gate k) :
    (substOut k repl flip o).isGateNat m =
      if m == k then 0 else o.isGateNat m + o.isGateNat k * repl.isGateNat m := by
  cases o with
  | const _ =>
      by_cases hmk : m = k
      · subst hmk; simp [substOut, ExtOut.isGateNat]
      · have hne : (m == k) = false := by simp [hmk]
        simp [substOut, hne, ExtOut.isGateNat]
  | inp _ _ =>
      by_cases hmk : m = k
      · subst hmk; simp [substOut, ExtOut.isGateNat]
      · have hne : (m == k) = false := by simp [hmk]
        simp [substOut, hne, ExtOut.isGateNat]
  | gate j pol =>
      by_cases hjk : j = k
      · subst hjk
        by_cases hmk : m = j
        · subst hmk
          cases repl with
          | const _ => simp [substOut, ExtOut.isGateNat]
          | inp _ _ => simp [substOut, ExtOut.isGateNat]
          | gate u =>
              have huk : u ≠ m := fun h => hrepl (by rw [h])
              have hne : (u == m) = false := by simp [huk]
              simp [substOut, ExtOut.isGateNat, hne]
        · have hne : (m == j) = false := by simp [hmk]
          have hne2 : (j == m) = false := by simp [Ne.symm hmk]
          cases repl <;> simp [substOut, ExtOut.isGateNat, ExtSig.isGateNat, hne, hne2]
      · have hne : (j == k) = false := by simp [hjk]
        by_cases hmk : m = k
        · subst hmk; simp [substOut, ExtOut.isGateNat, hne]
        · have hne2 : (m == k) = false := by simp [hmk]
          simp [substOut, ExtOut.isGateNat, hne, hne2]

/-! ### Generic single-gate elimination `elimGate` (unifies Moves 1, 2, 3!) -/

/-- Eliminate active gate `k` (with `D.gates[k] = some gk`), substituting every reference
to `gate k` with `repl` (and polarity flip `flip`). -/
def SimpDAG.elimGate (D : SimpDAG B n) (k : Nat) (hk : k < D.gates.length)
    (gk : ExtGate n) (hgk : D.gates[k] = some gk)
    (repl : ExtSig n) (flip : Bool)
    (hflip_ok : flip = true → B = .U2 ∨ B = .B2)
    (hrepl_sig : B.allowsExtSig repl)
    (hrepl_wf : repl.wf k D.gates) : SimpDAG B n where
  gates := (D.gates.set k none).map (Option.map (substGate k repl flip))
  out := substOut k repl flip D.out
  wfGates := fun i hi => by
    have hlen : ((D.gates.set k none).map (Option.map (substGate k repl flip))).length = D.gates.length := by
      simp
    have hi0 : i < D.gates.length := by omega
    rw [List.getElem_map]
    by_cases hik : i = k
    · subst hik
      simp
    · rw [List.getElem_set_ne (Ne.symm hik)]
      have hwf := D.wfGates i hi0
      cases hgi : D.gates[i] with
      | none => simp
      | some g =>
          rw [hgi] at hwf
          have ⟨hop, hsl, hsr, hwl, hwr⟩ := hwf
          simp only [Option.map_some, substGate]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · have h1 : B.allowsOp (if flip && (g.l == .gate k) then g.op.flipL else g.op) := by
              split
              · rename_i hc; simp only [Bool.and_eq_true] at hc
                exact Basis.allowsOp_flipL (hflip_ok hc.1) hop
              · exact hop
            split
            · rename_i hc; simp only [Bool.and_eq_true] at hc
              exact Basis.allowsOp_flipR (hflip_ok hc.1) h1
            · exact h1
          · cases hgl : g.l with
            | const _ => simp [substSig, Basis.allowsExtSig]
            | inp v p => rw [hgl] at hsl; simpa [substSig] using hsl
            | gate j =>
                simp only [substSig]
                by_cases hjk : j = k
                · subst hjk; simpa using hrepl_sig
                · have hne : (j == k) = false := by simp [hjk]
                  simp [hne, Basis.allowsExtSig]
          · cases hgr : g.r with
            | const _ => simp [substSig, Basis.allowsExtSig]
            | inp v p => rw [hgr] at hsr; simpa [substSig] using hsr
            | gate j =>
                simp only [substSig]
                by_cases hjk : j = k
                · subst hjk; simpa using hrepl_sig
                · have hne : (j == k) = false := by simp [hjk]
                  simp [hne, Basis.allowsExtSig]
          · -- wf of substSig k repl g.l
            have hsub : ∀ s : ExtSig n, s.wf i D.gates →
                (substSig k repl s).wf i ((D.gates.set k none).map (Option.map (substGate k repl flip))) := by
              intro s hs
              cases s with
              | const _ => trivial
              | inp _ _ => trivial
              | gate j =>
                  by_cases hjk : j = k
                  · subst hjk
                    simp only [substSig, beq_self_eq_true, ite_true]
                    have hki : j < i := hs.1
                    cases hrv : repl with
                    | const _ => trivial
                    | inp _ _ => trivial
                    | gate u =>
                        rw [hrv] at hrepl_wf
                        have hu1 : u < j := hrepl_wf.1
                        have hu_ne : u ≠ j := Nat.ne_of_lt hu1
                        refine ⟨Nat.lt_trans hu1 hki, ?_⟩
                        have hu_len : u < D.gates.length := Nat.lt_trans hu1 hk
                        simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
                          List.getElem?_set_ne (Ne.symm hu_ne)]
                        have hget := hrepl_wf.2
                        simp only [List.getD_eq_getElem?_getD] at hget
                        cases hdu : D.gates[u]? with
                        | none => rw [hdu] at hget; simp at hget
                        | some og =>
                            rw [hdu] at hget
                            cases og with
                            | none => simp at hget
                            | some g' => simp
                  · have hne : (j == k) = false := by simp [hjk]
                    simp only [substSig, hne, Bool.false_eq_true, ite_false]
                    refine ⟨hs.1, ?_⟩
                    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
                      List.getElem?_set_ne (Ne.symm hjk)]
                    have hget := hs.2
                    simp only [List.getD_eq_getElem?_getD] at hget
                    cases hdj : D.gates[j]? with
                    | none => rw [hdj] at hget; simp at hget
                    | some og =>
                        rw [hdj] at hget
                        cases og with
                        | none => simp at hget
                        | some g' => simp
            exact hsub g.l hwl
          · have hsub : ∀ s : ExtSig n, s.wf i D.gates →
                (substSig k repl s).wf i ((D.gates.set k none).map (Option.map (substGate k repl flip))) := by
              intro s hs
              cases s with
              | const _ => trivial
              | inp _ _ => trivial
              | gate j =>
                  by_cases hjk : j = k
                  · subst hjk
                    simp only [substSig, beq_self_eq_true, ite_true]
                    have hki : j < i := hs.1
                    cases hrv : repl with
                    | const _ => trivial
                    | inp _ _ => trivial
                    | gate u =>
                        rw [hrv] at hrepl_wf
                        have hu1 : u < j := hrepl_wf.1
                        have hu_ne : u ≠ j := Nat.ne_of_lt hu1
                        refine ⟨Nat.lt_trans hu1 hki, ?_⟩
                        simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
                          List.getElem?_set_ne (Ne.symm hu_ne)]
                        have hget := hrepl_wf.2
                        simp only [List.getD_eq_getElem?_getD] at hget
                        cases hdu : D.gates[u]? with
                        | none => rw [hdu] at hget; simp at hget
                        | some og =>
                            rw [hdu] at hget
                            cases og with
                            | none => simp at hget
                            | some g' => simp
                  · have hne : (j == k) = false := by simp [hjk]
                    simp only [substSig, hne, Bool.false_eq_true, ite_false]
                    refine ⟨hs.1, ?_⟩
                    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
                      List.getElem?_set_ne (Ne.symm hjk)]
                    have hget := hs.2
                    simp only [List.getD_eq_getElem?_getD] at hget
                    cases hdj : D.gates[j]? with
                    | none => rw [hdj] at hget; simp at hget
                    | some og =>
                        rw [hdj] at hget
                        cases og with
                        | none => simp at hget
                        | some g' => simp
            exact hsub g.r hwr
  wfOut := by
    have ⟨ho1, ho2⟩ := D.wfOut
    refine ⟨?_, ?_⟩
    · cases hout : D.out with
      | const _ => simp [substOut, Basis.allowsExtOut]
      | inp v p => rw [hout] at ho1; simpa [substOut] using ho1
      | gate j pol =>
          rw [hout] at ho1
          simp only [substOut]
          by_cases hjk : j = k
          · subst hjk
            simp only [beq_self_eq_true, ite_true]
            cases hrv : repl with
            | const _ => simp [Basis.allowsExtOut]
            | inp v p =>
                cases B with
                | Bm =>
                    have hpol : pol = true := ho1
                    have hf : flip = false := by
                      cases hf' : flip
                      · rfl
                      · rcases hflip_ok hf' with h | h <;> cases h
                    rw [hrv] at hrepl_sig
                    have hp : p = true := hrepl_sig
                    simp [hpol, hf, hp, Basis.allowsExtOut]
                | DM0 => simp [Basis.allowsExtOut]
                | U2  => simp [Basis.allowsExtOut]
                | B2  => simp [Basis.allowsExtOut]
            | gate u =>
                cases B with
                | Bm =>
                    have hpol : pol = true := ho1
                    have hf : flip = false := by
                      cases hf' : flip
                      · rfl
                      · rcases hflip_ok hf' with h | h <;> cases h
                    simp [hpol, hf, Basis.allowsExtOut]
                | DM0 =>
                    have hpol : pol = true := ho1
                    have hf : flip = false := by
                      cases hf' : flip
                      · rfl
                      · rcases hflip_ok hf' with h | h <;> cases h
                    simp [hpol, hf, Basis.allowsExtOut]
                | U2 => simp [Basis.allowsExtOut]
                | B2 => simp [Basis.allowsExtOut]
          · have hne : (j == k) = false := by simp [hjk]
            simp only [hne, Bool.false_eq_true, ite_false]
            exact ho1
    · simp only [List.length_map, List.length_set]
      cases hout : D.out with
      | const _ => trivial
      | inp _ _ => trivial
      | gate j pol =>
          rw [hout] at ho2
          simp only [substOut]
          by_cases hjk : j = k
          · subst hjk
            simp only [beq_self_eq_true, ite_true]
            cases hrv : repl with
            | const _ => trivial
            | inp _ _ => trivial
            | gate u =>
                rw [hrv] at hrepl_wf
                have hu1 : u < j := hrepl_wf.1
                have hu_ne : u ≠ j := Nat.ne_of_lt hu1
                refine ⟨Nat.lt_trans hu1 hk, ?_⟩
                simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
                  List.getElem?_set_ne (Ne.symm hu_ne)]
                have hget := hrepl_wf.2
                simp only [List.getD_eq_getElem?_getD] at hget
                cases hdu : D.gates[u]? with
                | none => rw [hdu] at hget; simp at hget
                | some og =>
                    rw [hdu] at hget
                    cases og with
                    | none => simp at hget
                    | some g' => simp
          · have hne : (j == k) = false := by simp [hjk]
            simp only [hne, Bool.false_eq_true, ite_false]
            refine ⟨ho2.1, ?_⟩
            simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_set_ne (Ne.symm hjk)]
            have hget := ho2.2
            simp only [List.getD_eq_getElem?_getD] at hget
            cases hdj : D.gates[j]? with
            | none => rw [hdj] at hget; simp at hget
            | some og =>
                rw [hdj] at hget
                cases og with
                | none => simp at hget
                | some g' => simp

theorem SimpDAG.elimGate_activeSize (D : SimpDAG B n) (k : Nat) (hk : k < D.gates.length)
    (gk : ExtGate n) (hgk : D.gates[k] = some gk)
    (repl : ExtSig n) (flip : Bool)
    (hflip_ok : flip = true → B = .U2 ∨ B = .B2)
    (hrepl_sig : B.allowsExtSig repl) (hrepl_wf : repl.wf k D.gates) :
    (D.elimGate k hk gk hgk repl flip hflip_ok hrepl_sig hrepl_wf).activeSize + 1 = D.activeSize := by
  simp only [SimpDAG.activeSize, SimpDAG.elimGate, List.map_map]
  have hfn : (fun x : Option (ExtGate n) => if (Option.map (substGate k repl flip) x).isSome then 1 else 0) =
             (fun x : Option (ExtGate n) => if x.isSome then 1 else 0) := by
    funext x; cases x <;> rfl
  simp only [Function.comp_def]
  have hmap : ((D.gates.set k none).map (fun x => if (Option.map (substGate k repl flip) x).isSome then 1 else 0)) =
              ((D.gates.set k none).map (fun x => if x.isSome then 1 else 0)) := by
    apply List.map_congr_left
    intro x _; cases x <;> rfl
  rw [hmap]
  have h := list_sum_map_set D.gates k hk none (fun x => if x.isSome then 1 else 0)
  rw [hgk] at h
  simpa using h

theorem SimpDAG.elimGate_eval (D : SimpDAG B n) (k : Nat) (hk : k < D.gates.length)
    (gk : ExtGate n) (hgk : D.gates[k] = some gk)
    (repl : ExtSig n) (flip : Bool)
    (hflip_ok : flip = true → B = .U2 ∨ B = .B2)
    (hrepl_sig : B.allowsExtSig repl) (hrepl_wf : repl.wf k D.gates)
    (hsem : ∀ α, (D.gateVals α).getD k false = xor (evalExtSig α (D.gateVals α) repl) flip)
    (α : Fin n → Bool) :
    (D.elimGate k hk gk hgk repl flip hflip_ok hrepl_sig hrepl_wf).eval α = D.eval α := by
  let D' := D.elimGate k hk gk hgk repl flip hflip_ok hrepl_sig hrepl_wf
  have hlen : D'.gates.length = D.gates.length := by simp [D', SimpDAG.elimGate]
  -- Prove by strong induction on i that for all i < D.gates.length with i ≠ k and D.gates[i].isSome,
  -- (D'.gateVals α).getD i false = (D.gateVals α).getD i false.
  have hvals : ∀ i (hi : i < D.gates.length), i ≠ k → (D.gates[i]).isSome = true →
      (D'.gateVals α).getD i false = (D.gateVals α).getD i false := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
        intro hi hik his
        cases hgi : D.gates[i] with
        | none => rw [hgi] at his; simp at his
        | some g =>
            have hgi' : D'.gates[i] = some (substGate k repl flip g) := by
              simp only [D', SimpDAG.elimGate, List.getElem_map, List.getElem_set_ne (Ne.symm hik), hgi, Option.map_some]
            have hi' : i < D'.gates.length := by rw [hlen]; exact hi
            rw [D'.gateVals_getD_some α i hi' _ hgi', D.gateVals_getD_some α i hi _ hgi]
            have hwf := D.wfGates i hi
            rw [hgi] at hwf
            have ⟨_, _, _, hwl, hwr⟩ := hwf
            have hsig_eval : ∀ s : ExtSig n, s.wf i D.gates →
                (if flip && (s == .gate k) then !(evalExtSig α (D'.gateVals α) (substSig k repl s))
                 else evalExtSig α (D'.gateVals α) (substSig k repl s)) =
                evalExtSig α (D.gateVals α) s := by
              intro s hs
              cases s with
              | const _ => simp [substSig, evalExtSig]
              | inp _ _ => simp [substSig, evalExtSig]
              | gate j =>
                  by_cases hjk : j = k
                  · subst hjk
                    have hji : j < i := hs.1
                    have hreq : evalExtSig α (D'.gateVals α) repl = evalExtSig α (D.gateVals α) repl := by
                      cases hrv : repl with
                      | const _ => rfl
                      | inp _ _ => rfl
                      | gate u =>
                          rw [hrv] at hrepl_wf
                          have hu_len : u < D.gates.length := Nat.lt_trans hrepl_wf.1 hk
                          have hu_is : (D.gates[u]).isSome = true := by
                            have h2 := hrepl_wf.2
                            simpa [List.getD_eq_getElem?_getD, hu_len] using h2
                          exact ih u (Nat.lt_trans hrepl_wf.1 hji) hu_len (Nat.ne_of_lt hrepl_wf.1) hu_is
                    simp only [substSig, beq_self_eq_true, ite_true, Bool.and_true]
                    rw [evalExtSig, hreq, hsem α]
                    cases flip <;> cases evalExtSig α (D.gateVals α) repl <;> simp
                  · have hne : (j == k) = false := by simp [hjk]
                    have hne2 : (ExtSig.gate j == (ExtSig.gate k : ExtSig n)) = false := by simp [hjk]
                    have hj_len : j < D.gates.length := Nat.lt_trans hs.1 hi
                    have hj_is : (D.gates[j]).isSome = true := by
                      have h2 := hs.2
                      simpa [List.getD_eq_getElem?_getD, hj_len] using h2
                    simp only [substSig, hne, hne2, Bool.and_false, Bool.false_eq_true, ite_false, evalExtSig]
                    exact ih j hs.1 hj_len hjk hj_is
            have hl := hsig_eval g.l hwl
            have hr := hsig_eval g.r hwr
            dsimp only [substGate]
            cases h1 : (flip && (g.l == .gate k)) <;> cases h2 : (flip && (g.r == .gate k)) <;>
              simp only [h1, h2, Bool.false_eq_true, ite_true, ite_false] at hl hr ⊢
            · rw [hl, hr]
            · rw [GateOp.eval_flipR, hl, hr]
            · rw [GateOp.eval_flipL, hl, hr]
            · rw [GateOp.eval_flipR, GateOp.eval_flipL, hl, hr]
  -- Now verify output matches
  have ho := D.wfOut.2
  have hD'out : D'.out = substOut k repl flip D.out := rfl
  change evalExtOut α (D'.gateVals α) D'.out = evalExtOut α (D.gateVals α) D.out
  rw [hD'out]
  cases hout : D.out with
  | const b => rfl
  | inp v p => rfl
  | gate j pol =>
      rw [hout] at ho
      simp only [substOut, evalExtOut]
      by_cases hjk : j = k
      · subst hjk
        simp only [beq_self_eq_true, ite_true]
        have hreq : evalExtSig α (D'.gateVals α) repl = evalExtSig α (D.gateVals α) repl := by
          cases hrv : repl with
          | const _ => rfl
          | inp _ _ => rfl
          | gate u =>
              rw [hrv] at hrepl_wf
              have hu_len : u < D.gates.length := Nat.lt_trans hrepl_wf.1 hk
              have hu_is : (D.gates[u]).isSome = true := by
                have h2 := hrepl_wf.2
                simpa [List.getD_eq_getElem?_getD, hu_len] using h2
              exact hvals u hu_len (Nat.ne_of_lt hrepl_wf.1) hu_is
        have hsem_a := hsem α
        cases hrv : repl with
        | const b =>
            rw [hrv] at hsem_a
            simp only [evalExtSig] at hsem_a
            rw [hsem_a]
            cases pol <;> cases flip <;> cases b <;> rfl
        | inp v p =>
            rw [hrv] at hsem_a
            simp only [evalExtSig] at hsem_a
            rw [hsem_a]
            simp only
            cases pol <;> cases flip <;> cases p <;> cases α v <;> rfl
        | gate u =>
            rw [hrv] at hsem_a hreq
            simp only [evalExtSig] at hsem_a hreq
            rw [hsem_a, ← hreq]
            simp only
            cases pol <;> cases flip <;> cases (D'.gateVals α).getD u false <;> rfl
      · have hne : (j == k) = false := by simp [hjk]
        simp only [hne, Bool.false_eq_true, ite_false]
        have hj_is : (D.gates[j]'ho.1).isSome = true := by
          have h2 := ho.2
          simpa [List.getD_eq_getElem?_getD, ho.1] using h2
        rw [hvals j ho.1 hjk hj_is]

theorem SimpDAG.elimGate_getElem_ne (D : SimpDAG B n) (k : Nat) (hk : k < D.gates.length)
    (gk : ExtGate n) (hgk : D.gates[k] = some gk)
    (repl : ExtSig n) (flip : Bool)
    (hflip_ok : flip = true → B = .U2 ∨ B = .B2)
    (hrepl_sig : B.allowsExtSig repl) (hrepl_wf : repl.wf k D.gates)
    (j : Nat) (hj : j < D.gates.length) (hne : k ≠ j)
    (gj : ExtGate n) (hgj : D.gates[j] = some gj) :
    (D.elimGate k hk gk hgk repl flip hflip_ok hrepl_sig hrepl_wf).gates[j]'(by simp [SimpDAG.elimGate]; exact hj) =
      some (substGate k repl flip gj) := by
  simp only [SimpDAG.elimGate, List.getElem_map, List.getElem_set_ne hne, hgj, Option.map_some]

/-! ### Exact `W_in`, `outDeg`, `reuse`, and Potential `Φ` bounds under `elimGate` -/

theorem SimpDAG.elimGate_W_in (D : SimpDAG B n) (k : Nat) (hk : k < D.gates.length)
    (gk : ExtGate n) (hgk : D.gates[k] = some gk)
    (repl : ExtSig n) (flip : Bool)
    (hflip_ok : flip = true → B = .U2 ∨ B = .B2)
    (hrepl_sig : B.allowsExtSig repl) (hrepl_wf : repl.wf k D.gates) :
    (D.elimGate k hk gk hgk repl flip hflip_ok hrepl_sig hrepl_wf).W_in + gk.W_in =
      D.W_in + D.outDeg k * repl.isInpNat := by
  have hgk_no_k : gk.gateCount k = 0 := by
    have hwf := D.wfGates k hk
    rw [hgk] at hwf
    have ⟨_, _, _, hwl, hwr⟩ := hwf
    have h1 : ∀ s : ExtSig n, s.wf k D.gates → s.isGateNat k = 0 := by
      intro s hs; cases s with
      | const _ => rfl
      | inp _ _ => rfl
      | gate j =>
          have hne : (j == k) = false := by simp; exact Nat.ne_of_lt hs.1
          simp [ExtSig.isGateNat, hne]
    simp [ExtGate.gateCount, h1 _ hwl, h1 _ hwr]
  simp only [SimpDAG.W_in, SimpDAG.outDeg, SimpDAG.elimGate, List.map_map]
  have hmap : ∀ L : List (Option (ExtGate n)),
      (L.map (fun og => match Option.map (substGate k repl flip) og with | none => 0 | some g => g.W_in)).sum =
      (L.map (fun og => match og with | none => 0 | some g => g.W_in)).sum +
      (L.map (fun og => match og with | none => 0 | some g => g.gateCount k)).sum * repl.isInpNat := by
    intro L
    induction L with
    | nil => simp
    | cons og gs ih =>
        cases og with
        | none => simp [ih]
        | some g =>
            simp only [Option.map_some, List.map_cons, List.sum_cons, ih, substGate]
            change (substSig k repl g.l).isInpNat + (substSig k repl g.r).isInpNat + _ =
              (g.l.isInpNat + g.r.isInpNat) + _ + ((g.l.isGateNat k + g.r.isGateNat k) + _) * repl.isInpNat
            rw [substSig_isInpNat, substSig_isInpNat, Nat.add_mul, Nat.add_mul]
            omega
  have h1 := hmap (D.gates.set k none)
  simp only [Function.comp_def]
  rw [h1]
  have hset1 := list_sum_map_set D.gates k hk none (fun og => match og with | none => 0 | some g => g.W_in)
  have hset2 := list_sum_map_set D.gates k hk none (fun og => match og with | none => 0 | some g => g.gateCount k)
  rw [hgk] at hset1 hset2
  simp only at hset1 hset2
  rw [hgk_no_k, Nat.add_zero, Nat.add_zero] at hset2
  rw [hset2, substOut_isInpNat]
  rw [Nat.add_mul]
  omega

theorem SimpDAG.elimGate_outDeg (D : SimpDAG B n) (k m : Nat) (hk : k < D.gates.length)
    (gk : ExtGate n) (hgk : D.gates[k] = some gk)
    (repl : ExtSig n) (flip : Bool)
    (hflip_ok : flip = true → B = .U2 ∨ B = .B2)
    (hrepl_sig : B.allowsExtSig repl) (hrepl_wf : repl.wf k D.gates) :
    (D.elimGate k hk gk hgk repl flip hflip_ok hrepl_sig hrepl_wf).outDeg m +
      (if m == k then 0 else gk.gateCount m) =
      if m == k then 0 else D.outDeg m + D.outDeg k * repl.isGateNat m := by
  have hrepl_ne : repl ≠ .gate k := by
    intro h; rw [h] at hrepl_wf; exact Nat.lt_irrefl k hrepl_wf.1
  have hgk_no_k : gk.gateCount k = 0 := by
    have hwf := D.wfGates k hk
    rw [hgk] at hwf
    have ⟨_, _, _, hwl, hwr⟩ := hwf
    have h1 : ∀ s : ExtSig n, s.wf k D.gates → s.isGateNat k = 0 := by
      intro s hs; cases s with
      | const _ => rfl
      | inp _ _ => rfl
      | gate j =>
          have hne : (j == k) = false := by simp; exact Nat.ne_of_lt hs.1
          simp [ExtSig.isGateNat, hne]
    simp [ExtGate.gateCount, h1 _ hwl, h1 _ hwr]
  simp only [SimpDAG.outDeg, SimpDAG.elimGate, List.map_map, Function.comp_def]
  by_cases hmk : m = k
  · subst hmk
    simp only [beq_self_eq_true, ite_true, Nat.add_zero]
    have h0 : ∀ L : List (Option (ExtGate n)),
        (L.map (fun og => match Option.map (substGate m repl flip) og with | none => 0 | some g => g.gateCount m)).sum = 0 := by
      intro L
      induction L with
      | nil => simp
      | cons og gs ih =>
          cases og with
          | none => simp [ih]
          | some g =>
              simp only [Option.map_some, List.map_cons, List.sum_cons, ih, substGate]
              change (substSig m repl g.l).isGateNat m + (substSig m repl g.r).isGateNat m + 0 = 0
              rw [substSig_isGateNat m m repl g.l hrepl_ne, substSig_isGateNat m m repl g.r hrepl_ne]
              simp
    rw [h0, substOut_isGateNat m m repl flip D.out hrepl_ne]
    simp
  · have hne : (m == k) = false := by simp [hmk]
    simp only [hne, Bool.false_eq_true, ite_false]
    have hmap : ∀ L : List (Option (ExtGate n)),
        (L.map (fun og => match Option.map (substGate k repl flip) og with | none => 0 | some g => g.gateCount m)).sum =
        (L.map (fun og => match og with | none => 0 | some g => g.gateCount m)).sum +
        (L.map (fun og => match og with | none => 0 | some g => g.gateCount k)).sum * repl.isGateNat m := by
      intro L
      induction L with
      | nil => simp
      | cons og gs ih =>
          cases og with
          | none => simp [ih]
          | some g =>
              simp only [Option.map_some, List.map_cons, List.sum_cons, ih, substGate]
              change (substSig k repl g.l).isGateNat m + (substSig k repl g.r).isGateNat m + _ =
                (g.l.isGateNat m + g.r.isGateNat m) + _ + ((g.l.isGateNat k + g.r.isGateNat k) + _) * repl.isGateNat m
              rw [substSig_isGateNat k m repl g.l hrepl_ne, substSig_isGateNat k m repl g.r hrepl_ne]
              simp only [hne, Bool.false_eq_true, ite_false]
              rw [Nat.add_mul, Nat.add_mul]
              omega
    rw [hmap]
    have hset1 := list_sum_map_set D.gates k hk none (fun og => match og with | none => 0 | some g => g.gateCount m)
    have hset2 := list_sum_map_set D.gates k hk none (fun og => match og with | none => 0 | some g => g.gateCount k)
    rw [hgk] at hset1 hset2
    simp only at hset1 hset2
    rw [hgk_no_k, Nat.add_zero, Nat.add_zero] at hset2
    rw [hset2, substOut_isGateNat k m repl flip D.out hrepl_ne]
    simp only [hne, Bool.false_eq_true, ite_false]
    rw [Nat.add_mul]
    omega

/-- Range-sum split at a single index `k < s`. -/
theorem sum_range_split_at (s k : Nat) (hk : k < s) (f : Nat → Nat) :
    ((List.range s).map f).sum =
      ((List.range s).map (fun m => if m == k then 0 else f m)).sum + f k := by
  have h : ∀ t, ((List.range t).map f).sum =
      ((List.range t).map (fun m => if m == k then 0 else f m)).sum + if k < t then f k else 0 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_append, List.sum_append, ih]
        simp only [List.map_singleton, List.sum_singleton]
        by_cases hkt : k < t
        · have hne : (t == k) = false := by simp; omega
          have hkts : k < t + 1 := by omega
          simp [hkt, hne, hkts]; omega
        · by_cases heq : k = t
          · subst heq; simp
          · have hne : (t == k) = false := by simp; omega
            have hkts : ¬ k < t + 1 := by omega
            simp [hkt, hne, hkts]
  rw [h s]
  simp [hk]

/-- Monotonicity of `reuse` and potential `Φ = W_in + reuse` for all three moves:
1. Dead gate (`D.outDeg k = 0`),
2. Constant collapse (`repl = .const b`),
3. Unary bypass (`repl ∈ {gk.l, gk.r}`, `1 ≤ D.outDeg k`). -/
theorem SimpDAG.elimGate_reuse_and_potential (D : SimpDAG B n) (k : Nat) (hk : k < D.gates.length)
    (gk : ExtGate n) (hgk : D.gates[k] = some gk)
    (repl : ExtSig n) (flip : Bool)
    (hflip_ok : flip = true → B = .U2 ∨ B = .B2)
    (hrepl_sig : B.allowsExtSig repl) (hrepl_wf : repl.wf k D.gates)
    (hmove : D.outDeg k = 0 ∨ (∃ b, repl = .const b) ∨ (repl = gk.l ∨ repl = gk.r)) :
    let D' := D.elimGate k hk gk hgk repl flip hflip_ok hrepl_sig hrepl_wf
    D'.reuse ≤ D.reuse ∧ D'.potential ≤ D.potential := by
  cases repl with
  | const b =>
      dsimp only
      let D' := D.elimGate k hk gk hgk (.const b) flip hflip_ok hrepl_sig hrepl_wf
      have hlen : D'.gates.length = D.gates.length := by simp [D', SimpDAG.elimGate]
      have hwin : D'.W_in + gk.W_in = D.W_in + D.outDeg k * (ExtSig.const b : ExtSig n).isInpNat :=
        D.elimGate_W_in k hk gk hgk (.const b) flip hflip_ok hrepl_sig hrepl_wf
      have hout : ∀ m, D'.outDeg m + (if m == k then 0 else gk.gateCount m) =
          if m == k then 0 else D.outDeg m + D.outDeg k * (ExtSig.const b : ExtSig n).isGateNat m :=
        fun m => D.elimGate_outDeg k m hk gk hgk (.const b) flip hflip_ok hrepl_sig hrepl_wf
      have h_outk_0 : D'.outDeg k = 0 := by have h := hout k; simp at h; exact h
      have hR_D : D.reuse = ((List.range D.gates.length).map (fun m => if m == k then 0 else D.outDeg m - 1)).sum + (D.outDeg k - 1) :=
        sum_range_split_at D.gates.length k hk (fun m => D.outDeg m - 1)
      have hR_D' : D'.reuse = ((List.range D.gates.length).map (fun m => if m == k then 0 else D'.outDeg m - 1)).sum := by
        simp only [SimpDAG.reuse, hlen]
        rw [sum_range_split_at D.gates.length k hk (fun m => D'.outDeg m - 1), h_outk_0]
        simp
      have hpw : ∀ m ∈ List.range D.gates.length,
          (if m == k then 0 else D'.outDeg m - 1) ≤ (if m == k then 0 else D.outDeg m - 1) := by
        intro m _
        by_cases hmk : m = k
        · subst hmk; simp
        · have hne : (m == k) = false := by simp [hmk]
          have hm := hout m
          simp only [hne, Bool.false_eq_true, ite_false, ExtSig.isGateNat, Nat.mul_zero, Nat.add_zero] at hm ⊢
          omega
      have hsum_le := list_sum_le_sum (List.range D.gates.length) _ _ hpw
      simp only [ExtSig.isInpNat, Nat.mul_zero, Nat.add_zero] at hwin
      change D'.reuse ≤ D.reuse ∧ D'.potential ≤ D.potential
      simp only [SimpDAG.potential]
      omega
  | inp v p =>
      dsimp only
      let D' := D.elimGate k hk gk hgk (.inp v p) flip hflip_ok hrepl_sig hrepl_wf
      have hlen : D'.gates.length = D.gates.length := by simp [D', SimpDAG.elimGate]
      have hwin : D'.W_in + gk.W_in = D.W_in + D.outDeg k * (ExtSig.inp v p : ExtSig n).isInpNat :=
        D.elimGate_W_in k hk gk hgk (.inp v p) flip hflip_ok hrepl_sig hrepl_wf
      have hout : ∀ m, D'.outDeg m + (if m == k then 0 else gk.gateCount m) =
          if m == k then 0 else D.outDeg m + D.outDeg k * (ExtSig.inp v p : ExtSig n).isGateNat m :=
        fun m => D.elimGate_outDeg k m hk gk hgk (.inp v p) flip hflip_ok hrepl_sig hrepl_wf
      have h_outk_0 : D'.outDeg k = 0 := by have h := hout k; simp at h; exact h
      have hR_D : D.reuse = ((List.range D.gates.length).map (fun m => if m == k then 0 else D.outDeg m - 1)).sum + (D.outDeg k - 1) :=
        sum_range_split_at D.gates.length k hk (fun m => D.outDeg m - 1)
      have hR_D' : D'.reuse = ((List.range D.gates.length).map (fun m => if m == k then 0 else D'.outDeg m - 1)).sum := by
        simp only [SimpDAG.reuse, hlen]
        rw [sum_range_split_at D.gates.length k hk (fun m => D'.outDeg m - 1), h_outk_0]
        simp
      have hpw : ∀ m ∈ List.range D.gates.length,
          (if m == k then 0 else D'.outDeg m - 1) ≤ (if m == k then 0 else D.outDeg m - 1) := by
        intro m _
        by_cases hmk : m = k
        · subst hmk; simp
        · have hne : (m == k) = false := by simp [hmk]
          have hm := hout m
          simp only [hne, Bool.false_eq_true, ite_false, ExtSig.isGateNat, Nat.mul_zero, Nat.add_zero] at hm ⊢
          omega
      have hsum_le := list_sum_le_sum (List.range D.gates.length) _ _ hpw
      simp only [ExtSig.isInpNat, Nat.mul_one] at hwin
      have hreuse_le : D'.reuse ≤ D.reuse := by omega
      have hpot_le : D'.potential ≤ D.potential := by
        simp only [SimpDAG.potential]
        rcases hmove with hdead | ⟨b, hb⟩ | hlr
        · omega
        · cases hb
        · have hgk_win : 1 ≤ gk.W_in := by
            rcases hlr with h | h <;> simp [ExtGate.W_in, ← h, ExtSig.isInpNat]
          omega
      exact ⟨hreuse_le, hpot_le⟩
  | gate u =>
      dsimp only
      let D' := D.elimGate k hk gk hgk (.gate u) flip hflip_ok hrepl_sig hrepl_wf
      have hlen : D'.gates.length = D.gates.length := by simp [D', SimpDAG.elimGate]
      have hwin : D'.W_in + gk.W_in = D.W_in + D.outDeg k * (ExtSig.gate u : ExtSig n).isInpNat :=
        D.elimGate_W_in k hk gk hgk (.gate u) flip hflip_ok hrepl_sig hrepl_wf
      have hout : ∀ m, D'.outDeg m + (if m == k then 0 else gk.gateCount m) =
          if m == k then 0 else D.outDeg m + D.outDeg k * (ExtSig.gate u : ExtSig n).isGateNat m :=
        fun m => D.elimGate_outDeg k m hk gk hgk (.gate u) flip hflip_ok hrepl_sig hrepl_wf
      have h_outk_0 : D'.outDeg k = 0 := by have h := hout k; simp at h; exact h
      have hR_D : D.reuse = ((List.range D.gates.length).map (fun m => if m == k then 0 else D.outDeg m - 1)).sum + (D.outDeg k - 1) :=
        sum_range_split_at D.gates.length k hk (fun m => D.outDeg m - 1)
      have hR_D' : D'.reuse = ((List.range D.gates.length).map (fun m => if m == k then 0 else D'.outDeg m - 1)).sum := by
        simp only [SimpDAG.reuse, hlen]
        rw [sum_range_split_at D.gates.length k hk (fun m => D'.outDeg m - 1), h_outk_0]
        simp
      have hu_lt_k : u < k := hrepl_wf.1
      have hu_len : u < D.gates.length := Nat.lt_trans hu_lt_k hk
      have hu_ne_k : u ≠ k := Nat.ne_of_lt hu_lt_k
      have hsplit_D := sum_range_split_at D.gates.length u hu_len (fun m => if m == k then 0 else D.outDeg m - 1)
      have hsplit_D' := sum_range_split_at D.gates.length u hu_len (fun m => if m == k then 0 else D'.outDeg m - 1)
      have hne_uk : (u == k) = false := by simp [hu_ne_k]
      simp only [hne_uk, Bool.false_eq_true, ite_false] at hsplit_D hsplit_D'
      have hpw : ∀ m ∈ List.range D.gates.length,
          (if m == u then 0 else if m == k then 0 else D'.outDeg m - 1) ≤
          (if m == u then 0 else if m == k then 0 else D.outDeg m - 1) := by
        intro m _
        by_cases hmu : m = u
        · subst hmu; simp
        · by_cases hmk : m = k
          · subst hmk; simp
          · have hne1 : (m == u) = false := by simp [hmu]
            have hne2 : (m == k) = false := by simp [hmk]
            have hne3 : (u == m) = false := by simp [Ne.symm hmu]
            have hm := hout m
            simp only [hne1, hne2, hne3, Bool.false_eq_true, ite_false, ExtSig.isGateNat, Nat.mul_zero, Nat.add_zero] at hm ⊢
            omega
      have hsum_le := list_sum_le_sum (List.range D.gates.length) _ _ hpw
      have hu_eq := hout u
      simp only [hne_uk, Bool.false_eq_true, ite_false, ExtSig.isGateNat, beq_self_eq_true, ite_true,
        Nat.mul_one, ExtSig.isInpNat, Nat.mul_zero, Nat.add_zero] at hu_eq hwin
      have hreuse_le : D'.reuse ≤ D.reuse := by
        rcases hmove with hdead | ⟨b, hb⟩ | hlr
        · omega
        · cases hb
        · have hgk_u : 1 ≤ gk.gateCount u := by
            rcases hlr with h | h <;> simp [ExtGate.gateCount, ← h, ExtSig.isGateNat]
          have hdu_ge : gk.gateCount u ≤ D.outDeg u := by
            have h1 := list_sum_map_set D.gates k hk none (fun og => match og with | none => 0 | some g => g.gateCount u)
            rw [hgk] at h1
            simp only at h1
            simp only [SimpDAG.outDeg]
            omega
          omega
      have hpot_le : D'.potential ≤ D.potential := by
        simp only [SimpDAG.potential]
        omega
      exact ⟨hreuse_le, hpot_le⟩

/-! ### Conversion between `Circuit` and `SimpDAG` (`toSimpDAG` and `compact`) -/

def Sig.toExt : Sig n → ExtSig n
  | .inp v p => .inp v p
  | .gate k  => .gate k

def OutWire.toExt : OutWire n → ExtOut n
  | .inp v p  => .inp v p
  | .gate k p => .gate k p

def Gate.toExt (g : Gate n) : ExtGate n := ⟨g.op, g.l.toExt, g.r.toExt⟩

theorem Basis.allowsExtSig_toExt {B : Basis} {s : Sig n} (h : B.allowsSig s) :
    B.allowsExtSig s.toExt := by
  cases B <;> cases s <;> exact h

theorem Basis.allowsExtOut_toExt {B : Basis} {o : OutWire n} (h : B.allowsOut o) :
    B.allowsExtOut o.toExt := by
  cases B <;> cases o <;> exact h

def Circuit.toSimpDAG (C : Circuit B n) : SimpDAG B n where
  gates := C.gates.map (fun g => some g.toExt)
  out := C.out.toExt
  wfGates := fun i hi => by
    have hi' : i < C.gates.length := by simpa using hi
    have ⟨h1, h2, h3, h4, h5⟩ := C.wfGates i hi'
    rw [List.getElem_map]
    simp only [Gate.toExt]
    refine ⟨h1, Basis.allowsExtSig_toExt h2, Basis.allowsExtSig_toExt h3, ?_, ?_⟩
    · cases hgl : C.gates[i].l with
      | inp _ _ => simp [Sig.toExt, ExtSig.wf]
      | gate k =>
          rw [hgl] at h4
          simp only [Sig.toExt, ExtSig.wf]
          refine ⟨h4, ?_⟩
          have hk' : k < C.gates.length := Nat.lt_trans h4 hi'
          simp [List.getD_eq_getElem?_getD, hk']
    · cases hgr : C.gates[i].r with
      | inp _ _ => simp [Sig.toExt, ExtSig.wf]
      | gate k =>
          rw [hgr] at h5
          simp only [Sig.toExt, ExtSig.wf]
          refine ⟨h5, ?_⟩
          have hk' : k < C.gates.length := Nat.lt_trans h5 hi'
          simp [List.getD_eq_getElem?_getD, hk']
  wfOut := by
    have ⟨h1, h2⟩ := C.wfOut
    refine ⟨Basis.allowsExtOut_toExt h1, ?_⟩
    cases ho : C.out with
    | inp _ _ => simp [OutWire.toExt, ExtOut.wf]
    | gate k p =>
        rw [ho] at h2
        simp only [List.length_map, OutWire.toExt, ExtOut.wf]
        refine ⟨h2, ?_⟩
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem Circuit.toSimpDAG_activeSize (C : Circuit B n) : C.toSimpDAG.activeSize = C.size := by
  simp only [SimpDAG.activeSize, Circuit.toSimpDAG, Circuit.size, List.map_map, Function.comp_def]
  have h : ∀ L : List (Gate n), (L.map (fun _ => (1 : Nat))).sum = L.length := by
    intro L; induction L with | nil => rfl | cons _ xs ih => simp [ih]; omega
  simpa using h C.gates

theorem Circuit.toSimpDAG_W_in (C : Circuit B n) : C.toSimpDAG.W_in = C.W_in := by
  simp only [SimpDAG.W_in, Circuit.W_in, Circuit.toSimpDAG, List.map_map, Function.comp_def]
  have hout : C.out.toExt.isInpNat = C.out.isInpNat := by cases C.out <;> rfl
  have hsig : ∀ s : Sig n, s.toExt.isInpNat = s.isInpNat := by intro s; cases s <;> rfl
  rw [hout]
  congr 1
  congr 1
  apply List.map_congr_left
  intro g _
  simp [Gate.toExt, ExtGate.W_in, hsig]

theorem Circuit.toSimpDAG_outDeg (C : Circuit B n) (k : Nat) : C.toSimpDAG.outDeg k = C.outDeg k := by
  simp only [SimpDAG.outDeg, Circuit.outDeg, Circuit.toSimpDAG, List.map_map, Function.comp_def]
  have hout : C.out.toExt.isGateNat k = C.out.isGateNat k := by cases C.out <;> rfl
  have hsig : ∀ s : Sig n, s.toExt.isGateNat k = s.isGateNat k := by intro s; cases s <;> rfl
  rw [hout]
  congr 1
  congr 1
  apply List.map_congr_left
  intro g _
  simp [Gate.toExt, ExtGate.gateCount, hsig]

theorem Circuit.toSimpDAG_reuse (C : Circuit B n) : C.toSimpDAG.reuse = C.reuse := by
  have hlen : C.toSimpDAG.gates.length = C.size := by simp [Circuit.toSimpDAG, Circuit.size]
  simp only [SimpDAG.reuse, Circuit.reuse, hlen]
  congr 1
  apply List.map_congr_left
  intro k _
  rw [C.toSimpDAG_outDeg]

theorem Circuit.toSimpDAG_eval (C : Circuit B n) (α : Fin n → Bool) :
    C.toSimpDAG.eval α = C.eval α := by
  have haux : ∀ (gs : List (Gate n)) (acc : List Bool),
      evalExtGatesAux α (gs.map (fun g => some g.toExt)) acc = evalGatesAux α gs acc := by
    intro gs
    induction gs with
    | nil => intro acc; rfl
    | cons g gs ih =>
        intro acc
        have hs : ∀ s : Sig n, evalExtSig α acc s.toExt = evalSig α acc s := by
          intro s; cases s <;> rfl
        simp only [List.map_cons, evalExtGatesAux, evalGatesAux, Gate.toExt, hs]
        exact ih _
  have hgv : C.toSimpDAG.gateVals α = C.gateVals α := haux C.gates []
  have hout : C.toSimpDAG.out = C.out.toExt := rfl
  simp only [SimpDAG.eval, Circuit.eval, hgv, hout]
  cases C.out <;> rfl

/-! ### Compaction of a constant-free, dead-free `SimpDAG` back to a `Circuit` -/

def SimpDAG.NoConsts (D : SimpDAG B n) : Prop :=
  (∀ i (hi : i < D.gates.length), match D.gates[i] with
    | none => True
    | some g => (∀ b, g.l ≠ .const b) ∧ (∀ b, g.r ≠ .const b)) ∧
  (∀ b, D.out ≠ .const b)

def SimpDAG.IsDeadFree (D : SimpDAG B n) : Prop :=
  ∀ k (hk : k < D.gates.length), (D.gates[k]).isSome = true → 1 ≤ D.outDeg k

def rankOf (gs : List (Option (ExtGate n))) (k : Nat) : Nat :=
  ((gs.take k).map (fun og => if og.isSome then 1 else 0)).sum

def compactSig (gs : List (Option (ExtGate n))) : ExtSig n → Sig n
  | .const _ => .gate 0 -- unreachable under NoConsts
  | .inp v p => .inp v p
  | .gate k  => .gate (rankOf gs k)

def compactOut (gs : List (Option (ExtGate n))) : ExtOut n → OutWire n
  | .const _  => .gate 0 true -- unreachable under NoConsts
  | .inp v p  => .inp v p
  | .gate k p => .gate (rankOf gs k) p

def compactGate (gs : List (Option (ExtGate n))) (g : ExtGate n) : Gate n :=
  ⟨g.op, compactSig gs g.l, compactSig gs g.r⟩

def compactList (gs : List (Option (ExtGate n))) : List (Gate n) :=
  gs.filterMap (Option.map (compactGate gs))

theorem rankOf_lt_of_lt (gs : List (Option (ExtGate n))) {j i : Nat} (hji : j < i)
    (hi : i ≤ gs.length) (hj_act : (gs.getD j none).isSome = true) :
    rankOf gs j < rankOf gs i := by
  have hj_len : j < gs.length := Nat.lt_of_lt_of_le hji hi
  have htake : gs.take i = gs.take j ++ [gs[j]] ++ (gs.drop (j + 1)).take (i - (j + 1)) := by
    have h1 : gs.take i = (gs.take i).take (j + 1) ++ (gs.take i).drop (j + 1) :=
      (List.take_append_drop (j + 1) (gs.take i)).symm
    rw [h1]
    have h2 : (gs.take i).take (j + 1) = gs.take (j + 1) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [h2, List.take_succ_eq_append_getElem hj_len]
    have h3 : (gs.take i).drop (j + 1) = (gs.drop (j + 1)).take (i - (j + 1)) := by
      rw [List.drop_take]
    rw [h3]
  simp only [rankOf]
  rw [htake, List.map_append, List.sum_append, List.map_append, List.sum_append]
  simp only [List.map_singleton, List.sum_singleton]
  have hjs : (gs[j]).isSome = true := by
    simpa [List.getD_eq_getElem?_getD, hj_len] using hj_act
  rw [hjs]
  simp
  omega

theorem rankOf_inj (gs : List (Option (ExtGate n))) {j1 j2 : Nat}
    (h1 : j1 < gs.length) (h2 : j2 < gs.length)
    (ha1 : (gs.getD j1 none).isSome = true) (ha2 : (gs.getD j2 none).isSome = true)
    (heq : rankOf gs j1 = rankOf gs j2) : j1 = j2 := by
  by_cases hlt : j1 < j2
  · have := rankOf_lt_of_lt gs hlt (Nat.le_of_lt h2) ha1; omega
  · by_cases hgt : j2 < j1
    · have := rankOf_lt_of_lt gs hgt (Nat.le_of_lt h1) ha2; omega
    · omega

theorem compactList_length_eq (gs : List (Option (ExtGate n))) :
    (compactList gs).length = (gs.map (fun og => if og.isSome then 1 else 0)).sum := by
  simp only [compactList]
  have h : ∀ (L : List (Option (ExtGate n))) (f : ExtGate n → Gate n),
      (L.filterMap (Option.map f)).length = (L.map (fun og => if og.isSome then 1 else 0)).sum := by
    intro L f
    induction L with
    | nil => simp
    | cons og xs ih =>
        cases og with
        | none => simp [ih]
        | some g => simp [ih]; omega
  exact h gs (compactGate gs)

theorem rankOf_lt_length (gs : List (Option (ExtGate n))) {j : Nat}
    (hj : j < gs.length) (hja : (gs.getD j none).isSome = true) :
    rankOf gs j < (compactList gs).length := by
  rw [compactList_length_eq]
  have h := rankOf_lt_of_lt gs hj (Nat.le_refl _) hja
  simpa [rankOf, List.take_length] using h

theorem filterMap_getElem_rankOf {α β : Type} (f : α → β) :
    ∀ (L : List (Option α)) (i : Nat) (hi : i < L.length) (a : α) (ha : L[i] = some a),
      let r := ((L.take i).map (fun og => if og.isSome then 1 else 0)).sum
      ∃ hr : r < (L.filterMap (Option.map f)).length,
        (L.filterMap (Option.map f))[r] = f a := by
  intro L
  induction L with
  | nil => intro i hi; simp at hi
  | cons og xs ih =>
      intro i hi a ha
      cases i with
      | zero =>
          simp only [List.getElem_cons_zero] at ha
          subst ha
          refine ⟨by simp, by simp⟩
      | succ i =>
          simp only [List.getElem_cons_succ] at ha
          have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
          obtain ⟨hr, heq⟩ := ih i hi' a ha
          cases og with
          | none =>
              exact ⟨by simpa using hr, by simpa using heq⟩
          | some g0 =>
              refine ⟨by simp only [List.take_succ_cons, List.map_cons, List.sum_cons, Option.isSome_some,
                ite_true, List.filterMap_cons, Option.map_some, List.length_cons]; omega, ?_⟩
              simp only [List.take_succ_cons, List.map_cons, List.sum_cons, Option.isSome_some,
                ite_true, List.filterMap_cons, Option.map_some]
              have hidx : 1 + ((xs.take i).map (fun og => if og.isSome then 1 else 0)).sum =
                  ((xs.take i).map (fun og => if og.isSome then 1 else 0)).sum + 1 := by omega
              simp only [hidx, List.getElem_cons_succ]
              exact heq

theorem exists_index_of_filterMap {α β : Type} (f : α → β) :
    ∀ (L : List (Option α)) (r : Nat) (hr : r < (L.filterMap (Option.map f)).length),
      ∃ i, ∃ hi : i < L.length, ∃ a : α,
        L[i] = some a ∧
        ((L.take i).map (fun og => if og.isSome then 1 else 0)).sum = r ∧
        (L.filterMap (Option.map f))[r] = f a := by
  intro L
  induction L with
  | nil => intro r hr; simp at hr
  | cons og xs ih =>
      intro r hr
      cases og with
      | none =>
          simp only [List.filterMap_cons, Option.map_none] at hr ⊢
          obtain ⟨i, hi, a, ha, hr_eq, hval⟩ := ih r hr
          exact ⟨i + 1, Nat.succ_lt_succ hi, a, ha, by simpa using hr_eq, hval⟩
      | some g0 =>
          simp only [List.filterMap_cons, Option.map_some] at hr ⊢
          cases r with
          | zero =>
              exact ⟨0, Nat.zero_lt_succ _, g0, rfl, by simp, rfl⟩
          | succ r =>
              have hr' : r < (xs.filterMap (Option.map f)).length := by
                simp at hr; omega
              obtain ⟨i, hi, a, ha, hr_eq, hval⟩ := ih r hr'
              refine ⟨i + 1, Nat.succ_lt_succ hi, a, ha, ?_, hval⟩
              simp only [List.take_succ_cons, List.map_cons, List.sum_cons, Option.isSome_some,
                ite_true, hr_eq]
              omega

/-- Compact a constant-free `SimpDAG` into a standard `Circuit`. -/
def SimpDAG.compact (D : SimpDAG B n) (hnc : D.NoConsts) : Circuit B n where
  gates := compactList D.gates
  out := compactOut D.gates D.out
  wfGates := fun r hr => by
    obtain ⟨i, hi, g, hgi, hr_eq, hval⟩ := exists_index_of_filterMap (compactGate D.gates) D.gates r hr
    have hwf := D.wfGates i hi
    have hnc_i := hnc.1 i hi
    rw [hgi] at hwf hnc_i
    have ⟨hop, hsl, hsr, hwl, hwr⟩ := hwf
    dsimp only [compactList]
    rw [hval]
    simp only [compactGate]
    refine ⟨hop, ?_, ?_, ?_, ?_⟩
    · cases hgl : g.l with
      | const b => exact False.elim (hnc_i.1 b hgl)
      | inp v p => rw [hgl] at hsl; cases B <;> exact hsl
      | gate j => cases B <;> trivial
    · cases hgr : g.r with
      | const b => exact False.elim (hnc_i.2 b hgr)
      | inp v p => rw [hgr] at hsr; cases B <;> exact hsr
      | gate j => cases B <;> trivial
    · cases hgl : g.l with
      | const b => exact False.elim (hnc_i.1 b hgl)
      | inp v p => trivial
      | gate j =>
          rw [hgl] at hwl
          simp only [compactSig, Sig.wf]
          rw [← hr_eq]
          exact rankOf_lt_of_lt D.gates hwl.1 (Nat.le_of_lt hi) hwl.2
    · cases hgr : g.r with
      | const b => exact False.elim (hnc_i.2 b hgr)
      | inp v p => trivial
      | gate j =>
          rw [hgr] at hwr
          simp only [compactSig, Sig.wf]
          rw [← hr_eq]
          exact rankOf_lt_of_lt D.gates hwr.1 (Nat.le_of_lt hi) hwr.2
  wfOut := by
    have ⟨ho1, ho2⟩ := D.wfOut
    refine ⟨?_, ?_⟩
    · cases hout : D.out with
      | const b => exact False.elim (hnc.2 b hout)
      | inp v p => rw [hout] at ho1; cases B <;> exact ho1
      | gate j p => rw [hout] at ho1; cases B <;> exact ho1
    · cases hout : D.out with
      | const b => exact False.elim (hnc.2 b hout)
      | inp v p => trivial
      | gate j p =>
          rw [hout] at ho2
          exact rankOf_lt_length D.gates ho2.1 ho2.2

theorem SimpDAG.compact_size (D : SimpDAG B n) (hnc : D.NoConsts) :
    (D.compact hnc).size = D.activeSize :=
  compactList_length_eq D.gates

theorem SimpDAG.compact_W_in (D : SimpDAG B n) (hnc : D.NoConsts) :
    (D.compact hnc).W_in = D.W_in := by
  simp only [Circuit.W_in, SimpDAG.W_in, SimpDAG.compact, compactList]
  have hout : (compactOut D.gates D.out).isInpNat = D.out.isInpNat := by
    cases hout' : D.out with
    | const b => exact False.elim (hnc.2 b hout')
    | inp v p => rfl
    | gate k p => rfl
  rw [hout]
  congr 1
  have hsum : ∀ (L : List (Option (ExtGate n))),
      (∀ g, some g ∈ L → (∀ b, g.l ≠ .const b) ∧ (∀ b, g.r ≠ .const b)) →
      ((L.filterMap (Option.map (compactGate D.gates))).map (fun g => g.l.isInpNat + g.r.isInpNat)).sum =
      (L.map (fun og => match og with | none => 0 | some g => g.W_in)).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons og xs ih =>
        cases og with
        | none =>
            simp only [List.filterMap_cons, Option.map_none, List.map_cons, List.sum_cons, Nat.zero_add]
            exact ih (fun g hg => hL g (by simp [hg]))
        | some g =>
            have hg := hL g (by simp)
            have ih' := ih (fun g' hg' => hL g' (by simp [hg']))
            have hsig : ∀ s : ExtSig n, (∀ b, s ≠ .const b) → (compactSig D.gates s).isInpNat = s.isInpNat := by
              intro s hs; cases s with
              | const b => exact False.elim (hs b rfl)
              | inp _ _ => rfl
              | gate _ => rfl
            simp only [List.filterMap_cons, Option.map_some, List.map_cons, List.sum_cons,
              compactGate, ExtGate.W_in, hsig g.l hg.1, hsig g.r hg.2, ih']
  apply hsum D.gates
  intro g hg
  obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem hg
  have h := hnc.1 i hi
  rw [hgi] at h
  exact h

theorem SimpDAG.compact_outDeg_rankOf (D : SimpDAG B n) (hnc : D.NoConsts)
    (k : Nat) (hk : k < D.gates.length) (hka : (D.gates[k]).isSome = true) :
    (D.compact hnc).outDeg (rankOf D.gates k) = D.outDeg k := by
  have hka_d : (D.gates.getD k none).isSome = true := by
    simpa [List.getD_eq_getElem?_getD, hk] using hka
  have hsig : ∀ s : ExtSig n, s.wf D.gates.length D.gates → (∀ b, s ≠ .const b) →
      (compactSig D.gates s).isGateNat (rankOf D.gates k) = s.isGateNat k := by
    intro s hwf hns
    cases s with
    | const b => exact False.elim (hns b rfl)
    | inp _ _ => rfl
    | gate j =>
        simp only [compactSig, Sig.isGateNat, ExtSig.isGateNat]
        by_cases hjk : j = k
        · subst hjk; simp
        · have hne1 : (j == k) = false := by simp [hjk]
          have hne2 : (rankOf D.gates j == rankOf D.gates k) = false := by
            simp only [beq_eq_false_iff_ne]
            intro heq
            exact hjk (rankOf_inj D.gates hwf.1 hk hwf.2 hka_d heq)
          simp [hne1, hne2]
  have hout : (compactOut D.gates D.out).isGateNat (rankOf D.gates k) = D.out.isGateNat k := by
    cases ho : D.out with
    | const b => exact False.elim (hnc.2 b ho)
    | inp _ _ => rfl
    | gate j p =>
        have hwf := D.wfOut.2
        rw [ho] at hwf
        simp only [compactOut, OutWire.isGateNat, ExtOut.isGateNat]
        by_cases hjk : j = k
        · subst hjk; simp
        · have hne1 : (j == k) = false := by simp [hjk]
          have hne2 : (rankOf D.gates j == rankOf D.gates k) = false := by
            simp only [beq_eq_false_iff_ne]
            intro heq
            exact hjk (rankOf_inj D.gates hwf.1 hk hwf.2 hka_d heq)
          simp [hne1, hne2]
  simp only [Circuit.outDeg, SimpDAG.outDeg, SimpDAG.compact, compactList, hout]
  congr 1
  have hsum : ∀ (L : List (Option (ExtGate n))),
      (∀ g, some g ∈ L → g.l.wf D.gates.length D.gates ∧ g.r.wf D.gates.length D.gates ∧
          (∀ b, g.l ≠ .const b) ∧ (∀ b, g.r ≠ .const b)) →
      ((L.filterMap (Option.map (compactGate D.gates))).map
        (fun g => g.l.isGateNat (rankOf D.gates k) + g.r.isGateNat (rankOf D.gates k))).sum =
      (L.map (fun og => match og with | none => 0 | some g => g.gateCount k)).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons og xs ih =>
        cases og with
        | none =>
            simp only [List.filterMap_cons, Option.map_none, List.map_cons, List.sum_cons, Nat.zero_add]
            exact ih (fun g hg => hL g (by simp [hg]))
        | some g =>
            have ⟨h1, h2, h3, h4⟩ := hL g (by simp)
            have ih' := ih (fun g' hg' => hL g' (by simp [hg']))
            simp only [List.filterMap_cons, Option.map_some, List.map_cons, List.sum_cons,
              compactGate, ExtGate.gateCount, hsig g.l h1 h3, hsig g.r h2 h4, ih']
  apply hsum D.gates
  intro g hg
  obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem hg
  have hwf := D.wfGates i hi
  have hnc_i := hnc.1 i hi
  rw [hgi] at hwf hnc_i
  have hmono : ∀ s : ExtSig n, s.wf i D.gates → s.wf D.gates.length D.gates := by
    intro s hs; cases s with
    | const _ => trivial
    | inp _ _ => trivial
    | gate j => exact ⟨Nat.lt_trans hs.1 hi, hs.2⟩
  exact ⟨hmono g.l hwf.2.2.2.1, hmono g.r hwf.2.2.2.2, hnc_i.1, hnc_i.2⟩

theorem SimpDAG.compact_reuse (D : SimpDAG B n) (hnc : D.NoConsts) :
    (D.compact hnc).reuse = D.reuse := by
  have haux : ∀ (t : Nat), t ≤ D.gates.length →
      ((List.range (rankOf D.gates t)).map (fun r => (D.compact hnc).outDeg r - 1)).sum =
      ((List.range t).map (fun k => D.outDeg k - 1)).sum := by
    intro t
    induction t with
    | zero => intro _; simp [rankOf]
    | succ t ih =>
        intro hts
        have ht : t < D.gates.length := Nat.lt_of_succ_le hts
        have hstep : rankOf D.gates (t + 1) = rankOf D.gates t + (if (D.gates[t]).isSome then 1 else 0) := by
          simp only [rankOf, List.take_succ_eq_append_getElem ht, List.map_append, List.sum_append,
            List.map_singleton, List.sum_singleton]
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        rw [hstep]
        cases hgt : D.gates[t] with
        | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Nat.add_zero]
            -- Since D.gates[t] = none, no active gate or out references t, so D.outDeg t = 0
            have h0 : D.outDeg t = 0 := by
              have hout0 : D.out.isGateNat t = 0 := by
                cases ho : D.out with
                | const _ => rfl
                | inp _ _ => rfl
                | gate j p =>
                    have hwf := D.wfOut.2; rw [ho] at hwf
                    by_cases hjt : j = t
                    · subst hjt; have h2 := hwf.2
                      simp [List.getD_eq_getElem?_getD, ht, hgt] at h2
                    · have hne : (j == t) = false := by simp [hjt]
                      simp [ExtOut.isGateNat, hne]
              have hgs0 : (D.gates.map (fun og => match og with | none => 0 | some g => g.gateCount t)).sum = 0 := by
                rw [list_sum_eq_zero_iff]
                intro og hog
                cases og with
                | none => rfl
                | some g =>
                    obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem hog
                    have hwf := D.wfGates i hi; rw [hgi] at hwf
                    have h1 : ∀ s : ExtSig n, s.wf i D.gates → s.isGateNat t = 0 := by
                      intro s hs; cases s with
                      | const _ => rfl
                      | inp _ _ => rfl
                      | gate j =>
                          by_cases hjt : j = t
                          · subst hjt; have h2 := hs.2
                            simp [List.getD_eq_getElem?_getD, ht, hgt] at h2
                          · have hne : (j == t) = false := by simp [hjt]
                            simp [ExtSig.isGateNat, hne]
                    simp [ExtGate.gateCount, h1 _ hwf.2.2.2.1, h1 _ hwf.2.2.2.2]
              simp [SimpDAG.outDeg, hgs0, hout0]
            rw [h0]
            simpa using ih (Nat.le_of_lt ht)
        | some g =>
            simp only [Option.isSome_some, ite_true]
            rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
            rw [ih (Nat.le_of_lt ht)]
            rw [D.compact_outDeg_rankOf hnc t ht (by simp [hgt])]
  have h := haux D.gates.length (Nat.le_refl _)
  have hlen : rankOf D.gates D.gates.length = (D.compact hnc).size := by
    rw [D.compact_size hnc]
    simp [rankOf, SimpDAG.activeSize, List.take_length]
  simpa [Circuit.reuse, SimpDAG.reuse, hlen] using h

theorem SimpDAG.compact_isDeadFree (D : SimpDAG B n) (hnc : D.NoConsts) (hdf : D.IsDeadFree) :
    (D.compact hnc).IsDeadFree := by
  intro r hr
  obtain ⟨i, hi, g, hgi, hr_eq, _⟩ := exists_index_of_filterMap (compactGate D.gates) D.gates r hr
  have h1 := hdf i hi (by simp [hgi])
  rw [← hr_eq]
  change 1 ≤ (D.compact hnc).outDeg (rankOf D.gates i)
  rw [D.compact_outDeg_rankOf hnc i hi (by simp [hgi])]
  exact h1

theorem SimpDAG.compact_eval (D : SimpDAG B n) (hnc : D.NoConsts) (α : Fin n → Bool) :
    (D.compact hnc).eval α = D.eval α := by
  let C := D.compact hnc
  have hvals : ∀ i (hi : i < D.gates.length), (D.gates[i]).isSome = true →
      (C.gateVals α).getD (rankOf D.gates i) false = (D.gateVals α).getD i false := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
        intro hi his
        cases hgi : D.gates[i] with
        | none => rw [hgi] at his; simp at his
        | some g =>
            obtain ⟨hr, hcg⟩ := filterMap_getElem_rankOf (compactGate D.gates) D.gates i hi g hgi
            have hwf := D.wfGates i hi
            have hnc_i := hnc.1 i hi
            rw [hgi] at hwf hnc_i
            have h1 := C.gateVals_getD α (rankOf D.gates i) hr
            have h2 := D.gateVals_getD_some α i hi g hgi
            rw [h1, h2]
            have hce : C.gates[rankOf D.gates i] = compactGate D.gates g := hcg
            dsimp only
            rw [hce]
            have hsig : ∀ s : ExtSig n, s.wf i D.gates → (∀ b, s ≠ .const b) →
                evalSig α (C.gateVals α) (compactSig D.gates s) =
                evalExtSig α (D.gateVals α) s := by
              intro s hs hns
              cases s with
              | const b => exact False.elim (hns b rfl)
              | inp v p => rfl
              | gate j =>
                  have hj_len : j < D.gates.length := Nat.lt_trans hs.1 hi
                  have hj_is : (D.gates[j]).isSome = true := by
                    have h := hs.2; simpa [List.getD_eq_getElem?_getD, hj_len] using h
                  exact ih j hs.1 hj_len hj_is
            simp only [compactGate]
            rw [hsig g.l hwf.2.2.2.1 hnc_i.1, hsig g.r hwf.2.2.2.2 hnc_i.2]
  have hout : (D.compact hnc).out = compactOut D.gates D.out := rfl
  simp only [Circuit.eval, SimpDAG.eval, hout]
  cases ho : D.out with
  | const b => exact False.elim (hnc.2 b ho)
  | inp v p => rfl
  | gate j p =>
      have hwf := D.wfOut.2; rw [ho] at hwf
      have hj_is : (D.gates[j]'hwf.1).isSome = true := by
        have h := hwf.2; simpa [List.getD_eq_getElem?_getD, hwf.1] using h
      simp only [compactOut, evalExtOut]
      rw [hvals j hwf.1 hj_is]

/-! ### Full simplification loop `simplifyAll` -/

/-- Check if a gate `g` has a constant input, and return the simplification `(repl, flip)`
plus a proof of semantic equivalence and basis safety. -/
def constInputAction (g : ExtGate n) : Option (ExtSig n × Bool) :=
  match g.l, g.r with
  | .const b, r =>
      match g.op with
      | .and2 na nb => if xor b na then some (r, nb) else some (.const false, false)
      | .or2  na nb => if xor b na then some (.const true, false) else some (r, nb)
      | .xor2 inv   => some (r, xor b inv)
  | l, .const b =>
      match g.op with
      | .and2 na nb => if xor b nb then some (l, na) else some (.const false, false)
      | .or2  na nb => if xor b nb then some (.const true, false) else some (l, na)
      | .xor2 inv   => some (l, xor b inv)
  | _, _ => none

theorem constInputAction_isSome_iff (g : ExtGate n) :
    (constInputAction g).isSome = true ↔
      (∃ b, g.l = .const b) ∨ (∃ b, g.r = .const b) := by
  cases g with
  | mk op l r =>
      cases l with
      | const b =>
          cases op with
          | and2 na nb => simp only [constInputAction]; cases xor b na <;> simp
          | or2  na nb => simp only [constInputAction]; cases xor b na <;> simp
          | xor2 inv   => simp [constInputAction]
      | inp _ _ =>
          cases r with
          | const b =>
              cases op with
              | and2 na nb => simp only [constInputAction]; cases xor b nb <;> simp
              | or2  na nb => simp only [constInputAction]; cases xor b nb <;> simp
              | xor2 inv   => simp [constInputAction]
          | inp _ _ => simp [constInputAction]
          | gate _  => simp [constInputAction]
      | gate _ =>
          cases r with
          | const b =>
              cases op with
              | and2 na nb => simp only [constInputAction]; cases xor b nb <;> simp
              | or2  na nb => simp only [constInputAction]; cases xor b nb <;> simp
              | xor2 inv   => simp [constInputAction]
          | inp _ _ => simp [constInputAction]
          | gate _  => simp [constInputAction]

theorem constInputAction_spec (D : SimpDAG B n) (k : Nat) (hk : k < D.gates.length)
    (g : ExtGate n) (hgk : D.gates[k] = some g) (repl : ExtSig n) (flip : Bool)
    (hact : constInputAction g = some (repl, flip)) :
    (flip = true → B = .U2 ∨ B = .B2) ∧
    B.allowsExtSig repl ∧
    repl.wf k D.gates ∧
    ((∃ b, repl = .const b) ∨ repl = g.l ∨ repl = g.r) ∧
    (∀ α, (D.gateVals α).getD k false = xor (evalExtSig α (D.gateVals α) repl) flip) := by
  have hwf := D.wfGates k hk
  rw [hgk] at hwf
  have ⟨hop, hsl, hsr, hwl, hwr⟩ := hwf
  have hval := fun α => D.gateVals_getD_some α k hk g hgk
  cases g with
  | mk op l r =>
      cases l with
      | const b =>
          cases op with
          | and2 na nb =>
              simp only [constInputAction] at hact
              by_cases hbn : xor b na = true
              · simp only [hbn, ite_true, Option.some.injEq, Prod.mk.injEq] at hact
                rcases hact with ⟨rfl, rfl⟩
                refine ⟨?_, hsr, hwr, Or.inr (Or.inr rfl), fun α => ?_⟩
                · intro hnb; cases B <;> simp [Basis.allowsOp, hnb] at hop ⊢
                · rw [hval α]; simp [evalExtSig, hbn]
              · have hbnf : xor b na = false := by cases h : xor b na <;> simp_all
                simp only [hbnf, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hact
                rcases hact with ⟨rfl, rfl⟩
                refine ⟨by simp, by cases B <;> trivial, trivial, Or.inl ⟨false, rfl⟩, fun α => ?_⟩
                rw [hval α]; simp [evalExtSig, hbnf]
          | or2 na nb =>
              simp only [constInputAction] at hact
              by_cases hbn : xor b na = true
              · simp only [hbn, ite_true, Option.some.injEq, Prod.mk.injEq] at hact
                rcases hact with ⟨rfl, rfl⟩
                refine ⟨by simp, by cases B <;> trivial, trivial, Or.inl ⟨true, rfl⟩, fun α => ?_⟩
                rw [hval α]; simp [evalExtSig, hbn]
              · have hbnf : xor b na = false := by cases h : xor b na <;> simp_all
                simp only [hbnf, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hact
                rcases hact with ⟨rfl, rfl⟩
                refine ⟨?_, hsr, hwr, Or.inr (Or.inr rfl), fun α => ?_⟩
                · intro hnb; cases B <;> simp [Basis.allowsOp, hnb] at hop ⊢
                · rw [hval α]; simp [evalExtSig, hbnf]
          | xor2 inv =>
              simp only [constInputAction, Option.some.injEq, Prod.mk.injEq] at hact
              rcases hact with ⟨rfl, rfl⟩
              refine ⟨?_, hsr, hwr, Or.inr (Or.inr rfl), fun α => ?_⟩
              · intro _; cases B <;> simp [Basis.allowsOp] at hop ⊢
              · rw [hval α]; simp only [GateOp.eval]; rw [evalExtSig]
                cases b <;> cases inv <;> cases evalExtSig α (D.gateVals α) r <;> rfl
      | inp v p =>
          cases r with
          | const b =>
              cases op with
              | and2 na nb =>
                  simp only [constInputAction] at hact
                  by_cases hbn : xor b nb = true
                  · simp only [hbn, ite_true, Option.some.injEq, Prod.mk.injEq] at hact
                    rcases hact with ⟨rfl, rfl⟩
                    refine ⟨?_, hsl, hwl, Or.inr (Or.inl rfl), fun α => ?_⟩
                    · intro hna; cases B <;> simp [Basis.allowsOp, hna] at hop ⊢
                    · rw [hval α]; simp [evalExtSig, hbn]
                  · have hbnf : xor b nb = false := by cases h : xor b nb <;> simp_all
                    simp only [hbnf, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hact
                    rcases hact with ⟨rfl, rfl⟩
                    refine ⟨by simp, by cases B <;> trivial, trivial, Or.inl ⟨false, rfl⟩, fun α => ?_⟩
                    rw [hval α]; simp [evalExtSig, hbnf]
              | or2 na nb =>
                  simp only [constInputAction] at hact
                  by_cases hbn : xor b nb = true
                  · simp only [hbn, ite_true, Option.some.injEq, Prod.mk.injEq] at hact
                    rcases hact with ⟨rfl, rfl⟩
                    refine ⟨by simp, by cases B <;> trivial, trivial, Or.inl ⟨true, rfl⟩, fun α => ?_⟩
                    rw [hval α]; simp [evalExtSig, hbn]
                  · have hbnf : xor b nb = false := by cases h : xor b nb <;> simp_all
                    simp only [hbnf, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hact
                    rcases hact with ⟨rfl, rfl⟩
                    refine ⟨?_, hsl, hwl, Or.inr (Or.inl rfl), fun α => ?_⟩
                    · intro hna; cases B <;> simp [Basis.allowsOp, hna] at hop ⊢
                    · rw [hval α]; simp [evalExtSig, hbnf]
              | xor2 inv =>
                  simp only [constInputAction, Option.some.injEq, Prod.mk.injEq] at hact
                  rcases hact with ⟨rfl, rfl⟩
                  refine ⟨?_, hsl, hwl, Or.inr (Or.inl rfl), fun α => ?_⟩
                  · intro _; cases B <;> simp [Basis.allowsOp] at hop ⊢
                  · rw [hval α]; simp only [GateOp.eval]
                    have hb : evalExtSig α (D.gateVals α) (.const b) = b := rfl
                    rw [hb]
                    cases b <;> cases inv <;> cases evalExtSig α (D.gateVals α) (.inp v p) <;> rfl
          | inp _ _ => simp [constInputAction] at hact
          | gate _ => simp [constInputAction] at hact
      | gate j =>
          cases r with
          | const b =>
              cases op with
              | and2 na nb =>
                  simp only [constInputAction] at hact
                  by_cases hbn : xor b nb = true
                  · simp only [hbn, ite_true, Option.some.injEq, Prod.mk.injEq] at hact
                    rcases hact with ⟨rfl, rfl⟩
                    refine ⟨?_, hsl, hwl, Or.inr (Or.inl rfl), fun α => ?_⟩
                    · intro hna; cases B <;> simp [Basis.allowsOp, hna] at hop ⊢
                    · rw [hval α]; simp [evalExtSig, hbn]
                  · have hbnf : xor b nb = false := by cases h : xor b nb <;> simp_all
                    simp only [hbnf, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hact
                    rcases hact with ⟨rfl, rfl⟩
                    refine ⟨by simp, by cases B <;> trivial, trivial, Or.inl ⟨false, rfl⟩, fun α => ?_⟩
                    rw [hval α]; simp [evalExtSig, hbnf]
              | or2 na nb =>
                  simp only [constInputAction] at hact
                  by_cases hbn : xor b nb = true
                  · simp only [hbn, ite_true, Option.some.injEq, Prod.mk.injEq] at hact
                    rcases hact with ⟨rfl, rfl⟩
                    refine ⟨by simp, by cases B <;> trivial, trivial, Or.inl ⟨true, rfl⟩, fun α => ?_⟩
                    rw [hval α]; simp [evalExtSig, hbn]
                  · have hbnf : xor b nb = false := by cases h : xor b nb <;> simp_all
                    simp only [hbnf, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hact
                    rcases hact with ⟨rfl, rfl⟩
                    refine ⟨?_, hsl, hwl, Or.inr (Or.inl rfl), fun α => ?_⟩
                    · intro hna; cases B <;> simp [Basis.allowsOp, hna] at hop ⊢
                    · rw [hval α]; simp [evalExtSig, hbnf]
              | xor2 inv =>
                  simp only [constInputAction, Option.some.injEq, Prod.mk.injEq] at hact
                  rcases hact with ⟨rfl, rfl⟩
                  refine ⟨?_, hsl, hwl, Or.inr (Or.inl rfl), fun α => ?_⟩
                  · intro _; cases B <;> simp [Basis.allowsOp] at hop ⊢
                  · rw [hval α]; simp only [GateOp.eval]
                    have hb : evalExtSig α (D.gateVals α) (.const b) = b := rfl
                    rw [hb]
                    cases b <;> cases inv <;> cases evalExtSig α (D.gateVals α) (.gate j) <;> rfl
          | inp _ _ => simp [constInputAction] at hact
          | gate _ => simp [constInputAction] at hact

/-- Any `SimpDAG` whose output is non-constant reduces (via Moves 1–3) to a dead-free,
constant-free `SimpDAG` preserving `eval`, monotonically reducing `activeSize`, `reuse`,
and potential `Φ = W_in + reuse`, and NEVER activating any previously inactive gate. -/
theorem SimpDAG.exists_simplified (D : SimpDAG B n) (hnc_fn : ¬ IsConstant D.eval) :
    ∃ D' : SimpDAG B n,
      ∃ hlen : D'.gates.length = D.gates.length,
      D'.eval = D.eval ∧
      D'.activeSize ≤ D.activeSize ∧
      D'.reuse ≤ D.reuse ∧
      D'.potential ≤ D.potential ∧
      D'.NoConsts ∧
      D'.IsDeadFree ∧
      (∀ i (hi : i < D.gates.length), D.gates[i] = none → D'.gates[i]'(by omega) = none) := by
  classical
  suffices ∀ s (D : SimpDAG B n), D.activeSize = s → ¬ IsConstant D.eval →
      ∃ D' : SimpDAG B n,
        ∃ hlen : D'.gates.length = D.gates.length,
        D'.eval = D.eval ∧
        D'.activeSize ≤ D.activeSize ∧
        D'.reuse ≤ D.reuse ∧
        D'.potential ≤ D.potential ∧
        D'.NoConsts ∧
        D'.IsDeadFree ∧
        (∀ i (hi : i < D.gates.length), D.gates[i] = none → D'.gates[i]'(by omega) = none) by
    exact this D.activeSize D rfl hnc_fn
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
      intro D hs hnc
      -- Case 1: Is there any dead active gate?
      by_cases hdead : ∃ k, ∃ hk : k < D.gates.length, (D.gates[k]).isSome = true ∧ D.outDeg k = 0
      · obtain ⟨k, hk, his, h0⟩ := hdead
        cases hgk : D.gates[k] with
        | none => rw [hgk] at his; simp at his
        | some g =>
            -- Dead gate: outDeg = 0, so replacing by const false does not change eval!
            let D1 := D.elimGate k hk g hgk (.const false) false (by simp) (by cases B <;> trivial) trivial
            have hsz : D1.activeSize + 1 = D.activeSize :=
              D.elimGate_activeSize k hk g hgk (.const false) false (by simp) (by cases B <;> trivial) trivial
            have hRP : D1.reuse ≤ D.reuse ∧ D1.potential ≤ D.potential :=
              D.elimGate_reuse_and_potential k hk g hgk (.const false) false
                (by simp) (by cases B <;> trivial) trivial (Or.inl h0)
            have ⟨hR, hP⟩ := hRP
            have hev : D1.eval = D.eval := by
              -- Since outDeg k = 0, gate k is never referenced by any gate or out!
              funext α
              -- Prove directly: D1.gates[i] = D.gates[i] for all i ≠ k (no gate references k!)
              have hnoref_out : D.out.isGateNat k = 0 := by simp only [SimpDAG.outDeg] at h0; omega
              have hnoref_gs : ∀ i (hi : i < D.gates.length) g', D.gates[i] = some g' → g'.gateCount k = 0 := by
                intro i hi g' hgi
                have hsum0 : (D.gates.map (fun og => match og with | none => 0 | some g => g.gateCount k)).sum = 0 := by
                  simp only [SimpDAG.outDeg] at h0; omega
                rw [list_sum_eq_zero_iff] at hsum0
                have hmem : some g' ∈ D.gates := by rw [← hgi]; exact List.getElem_mem hi
                exact hsum0 (some g') hmem
              have hlen1 : D1.gates.length = D.gates.length := by simp [D1, SimpDAG.elimGate]
              have hgv : ∀ i (hi : i < D.gates.length), i ≠ k → (D.gates[i]).isSome = true →
                  (D1.gateVals α).getD i false = (D.gateVals α).getD i false := by
                intro i
                induction i using Nat.strongRecOn with
                | ind i ih2 =>
                    intro hi hik his'
                    cases hgi : D.gates[i] with
                    | none => rw [hgi] at his'; simp at his'
                    | some g' =>
                        have hgc := hnoref_gs i hi g' hgi
                        have hnl : g'.l ≠ .gate k := by
                          intro h; simp [ExtGate.gateCount, h, ExtSig.isGateNat] at hgc
                        have hnr : g'.r ≠ .gate k := by
                          intro h; simp [ExtGate.gateCount, h, ExtSig.isGateNat] at hgc
                        have hsub_eq : substGate k (.const false) false g' = g' := by
                          cases g' with | mk op l r =>
                            simp only [substGate, Bool.false_and, Bool.false_eq_true, ite_false]
                            congr 1
                            · cases l with
                              | const _ => rfl
                              | inp _ _ => rfl
                              | gate j =>
                                  have hjk : j ≠ k := fun h => hnl (by rw [h])
                                  have hne : (j == k) = false := by simp [hjk]
                                  simp [substSig, hne]
                            · cases r with
                              | const _ => rfl
                              | inp _ _ => rfl
                              | gate j =>
                                  have hjk : j ≠ k := fun h => hnr (by rw [h])
                                  have hne : (j == k) = false := by simp [hjk]
                                  simp [substSig, hne]
                        have hgi1 : D1.gates[i]'(by omega) = some g' := by
                          simp [D1, SimpDAG.elimGate, List.getElem_set_ne (Ne.symm hik), hgi, hsub_eq]
                        rw [D1.gateVals_getD_some α i (by omega) g' hgi1, D.gateVals_getD_some α i hi g' hgi]
                        have hwf := D.wfGates i hi; rw [hgi] at hwf
                        have hsig_eq : ∀ s : ExtSig n, s.wf i D.gates → s ≠ .gate k →
                            evalExtSig α (D1.gateVals α) s = evalExtSig α (D.gateVals α) s := by
                          intro s hs hnk
                          cases s with
                          | const _ => rfl
                          | inp _ _ => rfl
                          | gate j =>
                              have hjk : j ≠ k := fun h => hnk (by rw [h])
                              have hj_len : j < D.gates.length := Nat.lt_trans hs.1 hi
                              have hj_is : (D.gates[j]).isSome = true := by
                                have h2 := hs.2; simpa [List.getD_eq_getElem?_getD, hj_len] using h2
                              exact ih2 j hs.1 hj_len hjk hj_is
                        rw [hsig_eq g'.l hwf.2.2.2.1 hnl, hsig_eq g'.r hwf.2.2.2.2 hnr]
              have hD1out : D1.out = substOut k (.const false) false D.out := rfl
              change evalExtOut α (D1.gateVals α) D1.out = evalExtOut α (D.gateVals α) D.out
              rw [hD1out]
              cases ho : D.out with
              | const _ => rfl
              | inp _ _ => rfl
              | gate j pol =>
                  have hjk : j ≠ k := by
                    intro h; rw [ho, h] at hnoref_out; simp [ExtOut.isGateNat] at hnoref_out
                  have hne : (j == k) = false := by simp [hjk]
                  have hwf := D.wfOut.2; rw [ho] at hwf
                  have hj_is : (D.gates[j]'hwf.1).isSome = true := by
                    have h2 := hwf.2; simpa [List.getD_eq_getElem?_getD, hwf.1] using h2
                  simp only [substOut, hne, Bool.false_eq_true, ite_false, evalExtOut]
                  rw [hgv j hwf.1 hjk hj_is]
            obtain ⟨D', hl', hev', hsz', hR', hP', hnc', hdf', hmono'⟩ :=
              ih D1.activeSize (by omega) D1 rfl (by rw [hev]; exact hnc)
            refine ⟨D', ?_, ?_, ?_, ?_, ?_, hnc', hdf', ?_⟩
            · simp only [D1, SimpDAG.elimGate, List.length_map, List.length_set] at hl'; exact hl'
            · rw [hev', hev]
            · omega
            · omega
            · omega
            · intro i hi hnone
              apply hmono' i (by simp [D1, SimpDAG.elimGate]; exact hi)
              by_cases hik : i = k
              · subst hik; simp [D1, SimpDAG.elimGate]
              · simp [D1, SimpDAG.elimGate, List.getElem_set_ne (Ne.symm hik), hnone]
      -- Case 2: Is there any active gate with a constant input?
      · by_cases hconst : ∃ k, ∃ hk : k < D.gates.length, ∃ g,
            D.gates[k] = some g ∧ ((∃ b, g.l = .const b) ∨ (∃ b, g.r = .const b))
        · obtain ⟨k, hk, g, hgk, hcg⟩ := hconst
          have his : (constInputAction g).isSome = true := (constInputAction_isSome_iff g).mpr hcg
          cases hact : constInputAction g with
          | none => rw [hact] at his; simp at his
          | some rf =>
              rcases rf with ⟨repl, flip⟩
              have ⟨hfl, hsig, hwf, hmv, hsem⟩ := constInputAction_spec D k hk g hgk repl flip hact
              let D1 := D.elimGate k hk g hgk repl flip hfl hsig hwf
              have hsz : D1.activeSize + 1 = D.activeSize :=
                D.elimGate_activeSize k hk g hgk repl flip hfl hsig hwf
              have hRP : D1.reuse ≤ D.reuse ∧ D1.potential ≤ D.potential :=
                D.elimGate_reuse_and_potential k hk g hgk repl flip hfl hsig hwf (Or.inr hmv)
              have ⟨hR, hP⟩ := hRP
              have hev : D1.eval = D.eval := by
                funext α; exact D.elimGate_eval k hk g hgk repl flip hfl hsig hwf hsem α
              obtain ⟨D', hl', hev', hsz', hR', hP', hnc', hdf', hmono'⟩ :=
                ih D1.activeSize (by omega) D1 rfl (by rw [hev]; exact hnc)
              refine ⟨D', ?_, ?_, ?_, ?_, ?_, hnc', hdf', ?_⟩
              · simp only [D1, SimpDAG.elimGate, List.length_map, List.length_set] at hl'; exact hl'
              · rw [hev', hev]
              · omega
              · omega
              · omega
              · intro i hi hnone
                apply hmono' i (by simp [D1, SimpDAG.elimGate]; exact hi)
                by_cases hik : i = k
                · subst hik; simp [D1, SimpDAG.elimGate]
                · simp [D1, SimpDAG.elimGate, List.getElem_set_ne (Ne.symm hik), hnone]
        -- Case 3: Neither dead gates nor constant-input gates! Done!
        · refine ⟨D, rfl, rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, ?_, ?_, fun i _ h => h⟩
          · refine ⟨fun i hi => ?_, fun b hb => ?_⟩
            · cases hgi : D.gates[i] with
              | none => trivial
              | some g =>
                  refine ⟨fun b h => hconst ⟨i, hi, g, hgi, Or.inl ⟨b, h⟩⟩,
                          fun b h => hconst ⟨i, hi, g, hgi, Or.inr ⟨b, h⟩⟩⟩
            · exact hnc ⟨b, fun α => by simp [SimpDAG.eval, evalExtOut, hb]⟩
          · intro k hk his
            by_cases h0 : D.outDeg k = 0
            · exact False.elim (hdead ⟨k, hk, his, h0⟩)
            · omega

/-! ### Dead-Free Reduction for Any Circuit -/

/-- Every circuit `C` computing a non-constant function reduces to a dead-free circuit `C'`
with `C'.size ≤ C.size`, `C'.reuse ≤ C.reuse`, `C'.W_in ≤ C.W_in`, and `C'.eval = C.eval`. -/
theorem Circuit.exists_deadFree (C : Circuit B n) (hnc : ¬ IsConstant C.eval) :
    ∃ C' : Circuit B n,
      C'.eval = C.eval ∧
      C'.size ≤ C.size ∧
      C'.reuse ≤ C.reuse ∧
      C'.IsDeadFree := by
  let D := C.toSimpDAG
  have hevD : D.eval = C.eval := by funext α; exact C.toSimpDAG_eval α
  obtain ⟨D', _, hev', hsz', hR', _, hnc', hdf', _⟩ := D.exists_simplified (by rw [hevD]; exact hnc)
  let C' := D'.compact hnc'
  refine ⟨C', ?_, ?_, ?_, D'.compact_isDeadFree hnc' hdf'⟩
  · funext α; rw [D'.compact_eval hnc' α, congrFun hev' α, congrFun hevD α]
  · rw [D'.compact_size hnc']; exact Nat.le_trans hsz' (Nat.le_of_eq C.toSimpDAG_activeSize)
  · rw [D'.compact_reuse hnc']; exact Nat.le_trans hR' (Nat.le_of_eq C.toSimpDAG_reuse)

/-! ### Restriction + Variable Projection into a `SimpDAG` -/

/-- Substitute a partial assignment `ρ` and re-index surviving variables via `proj : Fin n → Option (Fin m)`
with optional polarity flips `flipMap : Fin n → Bool` (so `x_v` becomes `x_i ⊕ flipMap v` when `proj v = some i`). -/
def substInputSig (ρ : Fin n → Option Bool) (proj : Fin n → Option (Fin m))
    (flipMap : Fin n → Bool) : Sig n → ExtSig m
  | .gate k    => .gate k
  | .inp v pol =>
      match proj v with
      | some i => .inp i (xor pol (flipMap v))
      | none   =>
          let b := (ρ v).getD false
          .const (if pol then b else !b)

def substInputOut (ρ : Fin n → Option Bool) (proj : Fin n → Option (Fin m))
    (flipMap : Fin n → Bool) : OutWire n → ExtOut m
  | .gate k pol => .gate k pol
  | .inp v pol  =>
      match proj v with
      | some i => .inp i (xor pol (flipMap v))
      | none   =>
          let b := (ρ v).getD false
          .const (if pol then b else !b)

def Circuit.projectToSimpDAG (C : Circuit B n) (ρ : Fin n → Option Bool)
    (proj : Fin n → Option (Fin m)) (flipMap : Fin n → Bool)
    (hBm : B = .Bm → ∀ v, flipMap v = false) : SimpDAG B m where
  gates := C.gates.map (fun g => some ⟨g.op, substInputSig ρ proj flipMap g.l, substInputSig ρ proj flipMap g.r⟩)
  out := substInputOut ρ proj flipMap C.out
  wfGates := fun i hi => by
    have hi' : i < C.gates.length := by simpa using hi
    have ⟨h1, h2, h3, h4, h5⟩ := C.wfGates i hi'
    rw [List.getElem_map]
    refine ⟨h1, ?_, ?_, ?_, ?_⟩
    · cases hgl : C.gates[i].l with
      | gate _ => simp [substInputSig, Basis.allowsExtSig]
      | inp v pol =>
          rw [hgl] at h2
          simp only [substInputSig]
          cases proj v with
          | none => cases B <;> trivial
          | some j =>
              cases B with
              | Bm =>
                  have hp : pol = true := h2
                  have hf : flipMap v = false := hBm rfl v
                  simp [Basis.allowsExtSig, hp, hf]
              | DM0 => trivial
              | U2  => trivial
              | B2  => trivial
    · cases hgr : C.gates[i].r with
      | gate _ => simp [substInputSig, Basis.allowsExtSig]
      | inp v pol =>
          rw [hgr] at h3
          simp only [substInputSig]
          cases proj v with
          | none => cases B <;> trivial
          | some j =>
              cases B with
              | Bm =>
                  have hp : pol = true := h3
                  have hf : flipMap v = false := hBm rfl v
                  simp [Basis.allowsExtSig, hp, hf]
              | DM0 => trivial
              | U2  => trivial
              | B2  => trivial
    · cases hgl : C.gates[i].l with
      | inp v pol => simp only [substInputSig]; cases proj v <;> trivial
      | gate k =>
          rw [hgl] at h4
          simp only [substInputSig, ExtSig.wf]
          refine ⟨h4, ?_⟩
          have hk' : k < C.gates.length := Nat.lt_trans h4 hi'
          simp [List.getD_eq_getElem?_getD, hk']
    · cases hgr : C.gates[i].r with
      | inp v pol => simp only [substInputSig]; cases proj v <;> trivial
      | gate k =>
          rw [hgr] at h5
          simp only [substInputSig, ExtSig.wf]
          refine ⟨h5, ?_⟩
          have hk' : k < C.gates.length := Nat.lt_trans h5 hi'
          simp [List.getD_eq_getElem?_getD, hk']
  wfOut := by
    have ⟨h1, h2⟩ := C.wfOut
    refine ⟨?_, ?_⟩
    · cases ho : C.out with
      | gate k p => rw [ho] at h1; simp only [substInputOut]; cases B <;> exact h1
      | inp v pol =>
          rw [ho] at h1
          simp only [substInputOut]
          cases proj v with
          | none => cases B <;> trivial
          | some j =>
              cases B with
              | Bm =>
                  have hp : pol = true := h1
                  have hf : flipMap v = false := hBm rfl v
                  simp [Basis.allowsExtOut, hp, hf]
              | DM0 => trivial
              | U2  => trivial
              | B2  => trivial
    · cases ho : C.out with
      | inp v pol => simp only [substInputOut]; cases proj v <;> trivial
      | gate k p =>
          rw [ho] at h2
          simp only [List.length_map, substInputOut, ExtOut.wf]
          refine ⟨h2, ?_⟩
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem Circuit.projectToSimpDAG_activeSize (C : Circuit B n) (ρ : Fin n → Option Bool)
    (proj : Fin n → Option (Fin m)) (flipMap : Fin n → Bool)
    (hBm : B = .Bm → ∀ v, flipMap v = false) :
    (C.projectToSimpDAG ρ proj flipMap hBm).activeSize = C.size := by
  simp only [SimpDAG.activeSize, Circuit.projectToSimpDAG, Circuit.size, List.map_map, Function.comp_def]
  have h : ∀ L : List (Gate n), (L.map (fun _ => (1 : Nat))).sum = L.length := by
    intro L; induction L with | nil => rfl | cons _ xs ih => simp [ih]; omega
  simpa using h C.gates

theorem Circuit.projectToSimpDAG_reuse (C : Circuit B n) (ρ : Fin n → Option Bool)
    (proj : Fin n → Option (Fin m)) (flipMap : Fin n → Bool)
    (hBm : B = .Bm → ∀ v, flipMap v = false) :
    (C.projectToSimpDAG ρ proj flipMap hBm).reuse = C.reuse := by
  have hout : ∀ k, (C.projectToSimpDAG ρ proj flipMap hBm).outDeg k = C.outDeg k := by
    intro k
    simp only [SimpDAG.outDeg, Circuit.outDeg, Circuit.projectToSimpDAG, List.map_map, Function.comp_def]
    have ho : (substInputOut ρ proj flipMap C.out).isGateNat k = C.out.isGateNat k := by
      cases C.out with
      | gate j p => rfl
      | inp v p => simp only [substInputOut]; cases proj v <;> rfl
    have hs : ∀ s : Sig n, (substInputSig ρ proj flipMap s).isGateNat k = s.isGateNat k := by
      intro s; cases s with
      | gate j => rfl
      | inp v p => simp only [substInputSig]; cases proj v <;> rfl
    rw [ho]
    congr 1; congr 1
    apply List.map_congr_left
    intro g _
    simp [ExtGate.gateCount, hs]
  have hlen : (C.projectToSimpDAG ρ proj flipMap hBm).gates.length = C.size := by
    simp [Circuit.projectToSimpDAG, Circuit.size]
  simp only [SimpDAG.reuse, Circuit.reuse, hlen]
  congr 1
  apply List.map_congr_left
  intro k _
  rw [hout]

theorem Circuit.projectToSimpDAG_eval (C : Circuit B n) (ρ : Fin n → Option Bool)
    (proj : Fin n → Option (Fin m)) (flipMap : Fin n → Bool)
    (hBm : B = .Bm → ∀ v, flipMap v = false) (β : Fin m → Bool) :
    (C.projectToSimpDAG ρ proj flipMap hBm).eval β =
      C.eval (fun v => match proj v with
        | some i => xor (β i) (flipMap v)
        | none   => (ρ v).getD false) := by
  let α : Fin n → Bool := fun v => match proj v with
    | some i => xor (β i) (flipMap v)
    | none   => (ρ v).getD false
  have haux : ∀ (gs : List (Gate n)) (acc : List Bool),
      evalExtGatesAux β (gs.map (fun g => some ⟨g.op, substInputSig ρ proj flipMap g.l,
        substInputSig ρ proj flipMap g.r⟩)) acc = evalGatesAux α gs acc := by
    intro gs
    induction gs with
    | nil => intro acc; rfl
    | cons g gs ih =>
        intro acc
        have hsig : ∀ s : Sig n, evalExtSig β acc (substInputSig ρ proj flipMap s) = evalSig α acc s := by
          intro s; cases s with
          | gate k => rfl
          | inp v pol =>
              simp only [substInputSig, evalSig, α]
              cases proj v with
              | none => simp [evalExtSig]
              | some i =>
                  simp only [evalExtSig]
                  cases pol <;> cases flipMap v <;> cases β i <;> rfl
        simp only [List.map_cons, evalExtGatesAux, evalGatesAux, hsig]
        exact ih _
  have hgv : (C.projectToSimpDAG ρ proj flipMap hBm).gateVals β = C.gateVals α := haux C.gates []
  have hout : (C.projectToSimpDAG ρ proj flipMap hBm).out = substInputOut ρ proj flipMap C.out := rfl
  simp only [SimpDAG.eval, Circuit.eval, hgv, hout]
  cases C.out with
  | gate k p => rfl
  | inp v pol =>
      simp only [substInputOut, evalExtOut, α]
      cases proj v with
      | none => rfl
      | some i =>
          simp only
          cases pol <;> cases flipMap v <;> cases β i <;> rfl

theorem Circuit.projectToSimpDAG_W_in (C : Circuit B n) (ρ : Fin n → Option Bool)
    (proj : Fin n → Option (Fin m)) (flipMap : Fin n → Bool)
    (hBm : B = .Bm → ∀ v, flipMap v = false) :
    (C.projectToSimpDAG ρ proj flipMap hBm).W_in =
      ((List.finRange n).map (fun v => if (proj v).isSome then C.varWires v else 0)).sum := by
  have hsig : ∀ s : Sig n, (substInputSig ρ proj flipMap s).isInpNat =
      ((List.finRange n).map (fun v => if (proj v).isSome then s.varCount v else 0)).sum := by
    intro s
    cases s with
    | gate k =>
        simp only [substInputSig, ExtSig.isInpNat, Sig.varCount]
        have h0 : ∀ L : List (Fin n), (L.map (fun v => if (proj v).isSome then (0 : Nat) else 0)).sum = 0 := by
          intro L; induction L with | nil => rfl | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; split <;> rfl
        exact (h0 _).symm
    | inp u pol =>
        have hcnt : ∀ L : List (Fin n), L.Nodup →
            (L.map (fun v => if (proj v).isSome then (if u == v then (1 : Nat) else 0) else 0)).sum =
            if u ∈ L ∧ (proj u).isSome then 1 else 0 := by
          intro L hnd
          induction L with
          | nil => simp
          | cons x xs ih =>
              rw [List.nodup_cons] at hnd
              simp only [List.map_cons, List.sum_cons, ih hnd.2]
              by_cases hux : u = x
              · subst hux
                have hnot : u ∉ xs := hnd.1
                cases hpu : proj u <;> simp [hnot]
              · have hne : (u == x) = false := by simp [hux]
                simp [hne, hux]
        have h := hcnt (List.finRange n) (List.nodup_finRange n)
        have hmem : u ∈ List.finRange n := List.mem_finRange u
        simp only [hmem, true_and] at h
        simp only [Sig.varCount]
        rw [h]
        simp only [substInputSig]
        cases proj u <;> simp [ExtSig.isInpNat]
  have hout : (substInputOut ρ proj flipMap C.out).isInpNat =
      ((List.finRange n).map (fun v => if (proj v).isSome then C.out.varCount v else 0)).sum := by
    cases C.out with
    | gate k pol =>
        simp only [substInputOut, ExtOut.isInpNat, OutWire.varCount]
        have h0 : ∀ L : List (Fin n), (L.map (fun v => if (proj v).isSome then (0 : Nat) else 0)).sum = 0 := by
          intro L; induction L with | nil => rfl | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; split <;> rfl
        exact (h0 _).symm
    | inp u pol =>
        have hcnt : ∀ L : List (Fin n), L.Nodup →
            (L.map (fun v => if (proj v).isSome then (if u == v then (1 : Nat) else 0) else 0)).sum =
            if u ∈ L ∧ (proj u).isSome then 1 else 0 := by
          intro L hnd
          induction L with
          | nil => simp
          | cons x xs ih =>
              rw [List.nodup_cons] at hnd
              simp only [List.map_cons, List.sum_cons, ih hnd.2]
              by_cases hux : u = x
              · subst hux
                have hnot : u ∉ xs := hnd.1
                cases hpu : proj u <;> simp [hnot]
              · have hne : (u == x) = false := by simp [hux]
                simp [hne, hux]
        have h := hcnt (List.finRange n) (List.nodup_finRange n)
        have hmem : u ∈ List.finRange n := List.mem_finRange u
        simp only [hmem, true_and] at h
        simp only [OutWire.varCount]
        rw [h]
        simp only [substInputOut]
        cases proj u <;> simp [ExtOut.isInpNat]
  simp only [SimpDAG.W_in, Circuit.projectToSimpDAG, List.map_map, Function.comp_def, hout]
  have h1 : (List.map (fun v => if (proj v).isSome then C.varWires v else 0) (List.finRange n)).sum =
      (List.map (fun v => if (proj v).isSome then (C.gates.map (fun g => g.l.varCount v + g.r.varCount v)).sum else 0)
        (List.finRange n)).sum +
      (List.map (fun v => if (proj v).isSome then C.out.varCount v else 0) (List.finRange n)).sum := by
    rw [← list_sum_map_add]
    congr 1
    apply List.map_congr_left
    intro v _
    cases proj v <;> simp [Circuit.varWires]
  rw [h1]
  congr 1
  have h2 : (List.map (fun v => if (proj v).isSome then (C.gates.map (fun g => g.l.varCount v + g.r.varCount v)).sum else 0)
      (List.finRange n)).sum =
      (List.map (fun v => (C.gates.map (fun g => (if (proj v).isSome then g.l.varCount v else 0) +
        (if (proj v).isSome then g.r.varCount v else 0))).sum) (List.finRange n)).sum := by
    congr 1
    apply List.map_congr_left
    intro v _
    cases proj v with
    | some _ => simp
    | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Nat.add_zero]
        exact (list_sum_map_zero C.gates).symm
  rw [h2, list_sum_swap]
  congr 1
  apply List.map_congr_left
  intro g _
  simp only [ExtGate.W_in, hsig g.l, hsig g.r]
  rw [list_sum_map_add]

/-! ### Theorem 2(b): Universal `R`-Reuse Projection Lifting Theorem -/

/-- A function `g` on `m` variables is monotone if flipping any coordinate `0 → 1` never decreases `g`. -/
def IsMonotone (g : (Fin m → Bool) → Bool) : Prop :=
  ∀ α β : Fin m → Bool, (∀ j, α j = true → β j = true) → g α = true → g β = true

/-- Helper: in any block of `m ≥ 1` variables, there is an index minimizing `w : Fin m → Nat`. -/
theorem exists_min_fin {m : Nat} (hm : 0 < m) (w : Fin m → Nat) :
    ∃ j0 : Fin m, m * w j0 ≤ ((List.finRange m).map w).sum := by
  have hex : ∃ k, ∃ j : Fin m, w j = k := ⟨w ⟨0, hm⟩, ⟨0, hm⟩, rfl⟩
  let kmin := natMin (fun k => ∃ j : Fin m, w j = k) hex
  obtain ⟨j0, hj0⟩ := natMin_spec hex
  refine ⟨j0, ?_⟩
  have hle : ∀ j ∈ List.finRange m, w j0 ≤ w j := fun j _ => by
    rw [hj0]; exact natMin_le hex ⟨j, rfl⟩
  have hconst : ((List.finRange m).map (fun _ => w j0)).sum = m * w j0 := by
    have h : ∀ (L : List (Fin m)), (L.map (fun _ => w j0)).sum = L.length * w j0 := by
      intro L; induction L with
      | nil => simp
      | cons _ xs ih => simp [ih, Nat.succ_mul]; omega
    rw [h, List.length_finRange]
  rw [← hconst]
  exact list_sum_le_sum (List.finRange m) _ _ hle

/-- Sum over `Fin (n * m)` decomposes into double sum over `i : Fin n` and `j : Fin m`. -/
theorem sum_fin_mul (n m : Nat) (f : Fin (n * m) → Nat) :
    ((List.finRange (n * m)).map f).sum =
    ((List.finRange n).map (fun i =>
      ((List.finRange m).map (fun j => f ⟨i.val * m + j.val, by
        have hi : i.val + 1 ≤ n := i.isLt
        have hj : j.val < m := j.isLt
        calc i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left hj _
          _ = (i.val + 1) * m := by rw [Nat.succ_mul]
          _ ≤ n * m := Nat.mul_le_mul_right m hi⟩)).sum)).sum := by
  -- Prove via List.range equality!
  have hfin : ∀ k (g : Fin k → Nat),
      ((List.finRange k).map g).sum =
      ((List.range k).map (fun t => if h : t < k then g ⟨t, h⟩ else 0)).sum := by
    intro k g
    have hmap : ∀ t (ht : t ≤ k),
        ((List.finRange k).take t).map g =
        (List.range t).map (fun x => if h : x < k then g ⟨x, h⟩ else 0) := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
          intro hts
          have ht : t < k := Nat.lt_of_succ_le hts
          have hlen : (List.finRange k).length = k := List.length_finRange
          rw [List.take_succ_eq_append_getElem (by omega), List.map_append, ih (Nat.le_of_lt ht)]
          rw [List.range_succ, List.map_append]
          congr 1
          simp [ht]
    have h := hmap k (Nat.le_refl k)
    have htk : (List.finRange k).take k = List.finRange k := by
      simpa [List.length_finRange] using (List.take_length (l := List.finRange k))
    rw [htk] at h
    rw [h]
  rw [hfin (n * m) f, hfin n]
  have hrhs : ∀ a (ha : a ≤ n),
      ((List.range (a * m)).map (fun t => if h : t < n * m then f ⟨t, h⟩ else 0)).sum =
      ((List.range a).map (fun i =>
        if hi : i < n then
          ((List.finRange m).map (fun j => f ⟨i * m + j.val, by
            have hj : j.val < m := j.isLt
            calc i * m + j.val < i * m + m := Nat.add_lt_add_left hj _
              _ = (i + 1) * m := by rw [Nat.succ_mul]
              _ ≤ n * m := Nat.mul_le_mul_right m hi⟩)).sum
        else 0)).sum := by
    intro a
    induction a with
    | zero => intro _; simp
    | succ a ih =>
        intro has
        have ha : a < n := Nat.lt_of_succ_le has
        rw [Nat.succ_mul, List.range_add, List.map_append, List.sum_append, ih (Nat.le_of_lt ha)]
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        simp only [ha, dite_true]
        congr 1
        rw [hfin m]
        rw [List.map_map]
        congr 1
        apply List.map_congr_left
        intro j hj
        have hjm : j < m := List.mem_range.mp hj
        have hlt : a * m + j < n * m := by
          calc a * m + j < a * m + m := Nat.add_lt_add_left hjm _
            _ = (a + 1) * m := by rw [Nat.succ_mul]
            _ ≤ n * m := Nat.mul_le_mul_right m ha
        simp [hjm, hlt]
  exact hrhs n (Nat.le_refl n)

/-- **Theorem 2(b) (Universal `R`-Reuse Projection Lifting Theorem):**
For any basis `B` (requiring `g` monotone when `B = .Bm`), any non-constant `f` on `n` vars,
any `g` on `m ≥ 1` vars depending essentially on all `m` variables, and any dead-free circuit `C`
computing `f ◇ g` of size `s` and reuse `r`: there exists a dead-free circuit `C'` over `B`
computing `f` with `C'.reuse ≤ r` and
`m * (C'.size + 1) ≤ s + 1 + (m - 1) * r` (equivalently `s ≥ m * C'.size - (m - 1) * (r - 1)`). -/
theorem universal_reuse_lifting_circuit {B : Basis} {n m : Nat} (hm : 0 < m)
    (f : (Fin n → Bool) → Bool) (hf_nc : ¬ IsConstant f)
    (g : (Fin m → Bool) → Bool) (hg_dep : DependsOnAll g)
    (hBm : B = .Bm → IsMonotone g)
    (C : Circuit B (n * m)) (heval : C.eval = comp f g) :
    ∃ C' : Circuit B n,
      C'.eval = f ∧
      C'.reuse ≤ C.reuse ∧
      C'.IsDeadFree ∧
      m * (C'.size + 1) ≤ C.size + 1 + (m - 1) * C.reuse := by
  classical
  -- First reduce C to a dead-free circuit C0
  have hnc_comp : ¬ IsConstant (comp f g) := by
    intro ⟨b, hb⟩
    -- Since g depends on 0, g takes both false and true
    obtain ⟨γ, hγ⟩ := hg_dep ⟨0, hm⟩
    let γ0 : Fin m → Bool := fun u => if u == ⟨0, hm⟩ then false else γ u
    let γ1 : Fin m → Bool := fun u => if u == ⟨0, hm⟩ then true  else γ u
    have hne : g γ0 ≠ g γ1 := hγ
    -- Therefore for every β : Fin n → Bool we can realize β as g on blocks!
    apply hf_nc
    refine ⟨b, fun β => ?_⟩
    let α : Fin (n * m) → Bool := fun v =>
      let i : Nat := v.val / m
      let j : Fin m := ⟨v.val % m, Nat.mod_lt _ hm⟩
      if hi : i < n then
        if β ⟨i, hi⟩ = g γ0 then γ0 j else γ1 j
      else false
    have hα : comp f g α = f β := by
      simp only [comp]
      congr 1; funext i
      have hblk : (fun j : Fin m => α ⟨i.val * m + j.val, by
            have hi : i.val + 1 ≤ n := i.isLt
            have hj : j.val < m := j.isLt
            calc i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left hj _
              _ = (i.val + 1) * m := by rw [Nat.succ_mul]
              _ ≤ n * m := Nat.mul_le_mul_right m hi⟩) =
          (if β i = g γ0 then γ0 else γ1) := by
        funext j
        have hdiv : (i.val * m + j.val) / m = i.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
        have hmod : (i.val * m + j.val) % m = j.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        simp only [α, hdiv, hmod, i.isLt, dite_true]
        split <;> rfl
      rw [hblk]
      split
      · rename_i heq; exact heq.symm
      · rename_i hne2
        cases h1 : β i <;> cases h2 : g γ0 <;> cases h3 : g γ1 <;> simp_all
    rw [← hα]
    exact hb α
  obtain ⟨C0, hev0, hsz0, hR0, hdf0⟩ := C.exists_deadFree (by rw [heval]; exact hnc_comp)
  have hev0' : C0.eval = comp f g := by rw [hev0, heval]
  -- Pick minimum-wire variable j_i in each block i
  let blockIdx (i : Fin n) (j : Fin m) : Fin (n * m) :=
    ⟨i.val * m + j.val, by
      have hi : i.val + 1 ≤ n := i.isLt
      have hj : j.val < m := j.isLt
      calc i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left hj _
        _ = (i.val + 1) * m := by rw [Nat.succ_mul]
        _ ≤ n * m := Nat.mul_le_mul_right m hi⟩
  have hpick : ∀ i : Fin n, ∃ j0 : Fin m,
      m * C0.varWires (blockIdx i j0) ≤
      ((List.finRange m).map (fun j => C0.varWires (blockIdx i j))).sum :=
    fun i => exists_min_fin hm (fun j => C0.varWires (blockIdx i j))
  let jSel : Fin n → Fin m := fun i => Classical.choose (hpick i)
  have hjSel_spec : ∀ i : Fin n,
      m * C0.varWires (blockIdx i (jSel i)) ≤
      ((List.finRange m).map (fun j => C0.varWires (blockIdx i j))).sum :=
    fun i => Classical.choose_spec (hpick i)
  -- For each block i, pick partial assignment α_i witnessing essential dependence on jSel i
  let wit : Fin n → (Fin m → Bool) := fun i => Classical.choose (hg_dep (jSel i))
  have hwit_ne : ∀ i : Fin n,
      g (fun u => if u == jSel i then false else wit i u) ≠
      g (fun u => if u == jSel i then true  else wit i u) :=
    fun i => Classical.choose_spec (hg_dep (jSel i))
  -- Determine polarity flip σ_i (always false when g is monotone!)
  let σ : Fin n → Bool := fun i => g (fun u => if u == jSel i then false else wit i u)
  have hσ_mon : B = .Bm → ∀ i, σ i = false := by
    intro hB i
    have hmono := hBm hB
    have hne := hwit_ne i
    cases h0 : g (fun u => if u == jSel i then false else wit i u) with
    | false => exact h0
    | true =>
        have h1 : g (fun u => if u == jSel i then true else wit i u) = true := by
          apply hmono _ _ _ h0
          intro u hu
          by_cases huv : u = jSel i
          · subst huv; simp
          · have hne2 : (u == jSel i) = false := by simp [huv]
            simpa [hne2] using hu
        rw [h0, h1] at hne
        exact False.elim (hne rfl)
  -- Build ρ, proj, flipMap on Fin (n * m)
  let proj : Fin (n * m) → Option (Fin n) := fun v =>
    let i := v.val / m
    let j := v.val % m
    if hi : i < n then
      if j == (jSel ⟨i, hi⟩).val then some ⟨i, hi⟩ else none
    else none
  let ρ : Fin (n * m) → Option Bool := fun v =>
    let i := v.val / m
    let j : Fin m := ⟨v.val % m, Nat.mod_lt _ hm⟩
    if hi : i < n then some (wit ⟨i, hi⟩ j) else none
  let flipMap : Fin (n * m) → Bool := fun v =>
    let i := v.val / m
    if hi : i < n then σ ⟨i, hi⟩ else false
  have hBm_flip : B = .Bm → ∀ v, flipMap v = false := by
    intro hB v
    simp only [flipMap]
    split
    · exact hσ_mon hB _
    · rfl
  -- Project C0 into SimpDAG B n
  let D0 := C0.projectToSimpDAG ρ proj flipMap hBm_flip
  have hevD0 : D0.eval = f := by
    funext β
    rw [C0.projectToSimpDAG_eval ρ proj flipMap hBm_flip β, hev0']
    simp only [comp]
    congr 1; funext i
    have hblk : (fun j : Fin m =>
        match proj (blockIdx i j) with
        | some i' => xor (β i') (flipMap (blockIdx i j))
        | none    => (ρ (blockIdx i j)).getD false) =
        (fun j : Fin m => if j == jSel i then xor (β i) (σ i) else wit i j) := by
      funext j
      have hdiv : (blockIdx i j).val / m = i.val := by
        simp only [blockIdx]; rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      have hmod : (blockIdx i j).val % m = j.val := by
        simp only [blockIdx]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      simp only [proj, ρ, flipMap, hdiv, hmod, i.isLt, dite_true]
      by_cases hjeq : j = jSel i
      · subst hjeq; simp
      · have hne1 : (j == jSel i) = false := by simp [hjeq]
        have hne2 : (j.val == (jSel i).val) = false := by
          simp only [beq_eq_false_iff_ne]; intro h; exact hjeq (Fin.ext h)
        simp [hne1, hne2]
    rw [hblk]
    have hne := hwit_ne i
    cases hβ : β i <;> cases hσ : σ i
    · simpa [σ] using hσ
    · have heq : (fun j => if j == jSel i then xor false true else wit i j) =
                 (fun j => if j == jSel i then true else wit i j) := rfl
      rw [heq]
      cases h1 : g (fun u => if u == jSel i then true else wit i u) with
      | false => rfl
      | true =>
          have : σ i = true := hσ
          simp only [σ] at this
          rw [this, h1] at hne
          exact False.elim (hne rfl)
    · have heq : (fun j => if j == jSel i then xor true false else wit i j) =
                 (fun j => if j == jSel i then true else wit i j) := rfl
      rw [heq]
      cases h1 : g (fun u => if u == jSel i then true else wit i u) with
      | true => rfl
      | false =>
          have : σ i = false := hσ
          simp only [σ] at this
          rw [this, h1] at hne
          exact False.elim (hne rfl)
    · have heq : (fun j => if j == jSel i then xor true true else wit i j) =
                 (fun j => if j == jSel i then false else wit i j) := rfl
      rw [heq]
      simpa [σ] using hσ
  -- Bound m * D0.W_in ≤ C0.W_in
  have hWin_bound : m * D0.W_in ≤ C0.W_in := by
    rw [C0.projectToSimpDAG_W_in ρ proj flipMap hBm_flip, ← C0.sum_varWires]
    rw [sum_fin_mul n m (fun v => if (proj v).isSome then C0.varWires v else 0)]
    rw [sum_fin_mul n m (fun v => C0.varWires v)]
    have hblk_sum : ∀ i : Fin n,
        ((List.finRange m).map (fun j => if (proj (blockIdx i j)).isSome then C0.varWires (blockIdx i j) else 0)).sum =
        C0.varWires (blockIdx i (jSel i)) := by
      intro i
      have hcnt : ∀ L : List (Fin m), L.Nodup →
          (L.map (fun j => if j == jSel i then C0.varWires (blockIdx i j) else 0)).sum =
          if jSel i ∈ L then C0.varWires (blockIdx i (jSel i)) else 0 := by
        intro L hnd
        induction L with
        | nil => simp
        | cons x xs ih =>
            rw [List.nodup_cons] at hnd
            simp only [List.map_cons, List.sum_cons, ih hnd.2]
            by_cases hx : x = jSel i
            · subst hx; simp [hnd.1]
            · have hne : (x == jSel i) = false := by simp [hx]
              have hne2 : jSel i ≠ x := Ne.symm hx
              simp [hne, hne2]
      have hmatch : (List.finRange m).map (fun j => if (proj (blockIdx i j)).isSome then C0.varWires (blockIdx i j) else 0) =
                    (List.finRange m).map (fun j => if j == jSel i then C0.varWires (blockIdx i j) else 0) := by
        apply List.map_congr_left
        intro j _
        have hdiv : (blockIdx i j).val / m = i.val := by
          simp only [blockIdx]; rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
        have hmod : (blockIdx i j).val % m = j.val := by
          simp only [blockIdx]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        simp only [proj, hdiv, hmod, i.isLt, dite_true]
        by_cases hj : j = jSel i
        · subst hj; simp
        · have hne1 : (j == jSel i) = false := by simp [hj]
          have hne2 : (j.val == (jSel i).val) = false := by
            simp only [beq_eq_false_iff_ne]; intro h; exact hj (Fin.ext h)
          simp [hne1, hne2]
      rw [hmatch, hcnt (List.finRange m) (List.nodup_finRange m)]
      simp [List.mem_finRange]
    have hmul_sum : ∀ (L : List (Fin n)) (a : Fin n → Nat),
        m * (L.map a).sum = (L.map (fun i => m * a i)).sum := by
      intro L a
      induction L with
      | nil => simp
      | cons x xs ih => simp [Nat.mul_add, ih]
    have hmap_eq : (List.finRange n).map (fun i =>
        ((List.finRange m).map (fun j => if (proj (blockIdx i j)).isSome then C0.varWires (blockIdx i j) else 0)).sum) =
        (List.finRange n).map (fun i => C0.varWires (blockIdx i (jSel i))) := by
      apply List.map_congr_left
      intro i _; exact hblk_sum i
    rw [hmap_eq, hmul_sum]
    exact list_sum_le_sum (List.finRange n) _ _ (fun i _ => hjSel_spec i)
  -- Simplify D0 and compact to C'
  obtain ⟨D', _, hevD', _, hRD', hPD', hncD', hdfD', _⟩ := D0.exists_simplified (by rw [hevD0]; exact hf_nc)
  let C' := D'.compact hncD'
  have hevC' : C'.eval = f := by
    funext β; rw [D'.compact_eval hncD' β, congrFun hevD' β, congrFun hevD0 β]
  have hdfC' : C'.IsDeadFree := D'.compact_isDeadFree hncD' hdfD'
  have hRC' : C'.reuse ≤ C0.reuse := by
    rw [D'.compact_reuse hncD']
    exact Nat.le_trans hRD' (Nat.le_of_eq (C0.projectToSimpDAG_reuse ρ proj flipMap hBm_flip))
  have hEulerC' := C'.euler_wire_split hdfC'
  have hEulerC0 := C0.euler_wire_split hdf0
  have hPotC' : C'.size + 1 ≤ D0.W_in + C0.reuse := by
    rw [hEulerC', D'.compact_W_in hncD', D'.compact_reuse hncD']
    have hR_D0 : D0.reuse = C0.reuse := C0.projectToSimpDAG_reuse ρ proj flipMap hBm_flip
    simp only [SimpDAG.potential] at hPD'
    omega
  refine ⟨C', hevC', Nat.le_trans hRC' hR0, hdfC', ?_⟩
  have h1 : m * (C'.size + 1) ≤ m * D0.W_in + m * C0.reuse := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left m hPotC'
  have h2 : C0.W_in + m * C0.reuse = C0.size + 1 + (m - 1) * C0.reuse := by
    have hm1 : m * C0.reuse = C0.reuse + (m - 1) * C0.reuse := by
      calc m * C0.reuse = (1 + (m - 1)) * C0.reuse := by congr 1; omega
        _ = 1 * C0.reuse + (m - 1) * C0.reuse := Nat.add_mul 1 (m - 1) C0.reuse
        _ = C0.reuse + (m - 1) * C0.reuse := by rw [Nat.one_mul]
    rw [hm1, ← Nat.add_assoc, ← hEulerC0]
  have h3 : (m - 1) * C0.reuse ≤ (m - 1) * C.reuse := Nat.mul_le_mul_left (m - 1) hR0
  have h4 : C0.size + 1 + (m - 1) * C0.reuse ≤ C.size + 1 + (m - 1) * C.reuse :=
    Nat.add_le_add (Nat.add_le_add_right hsz0 1) h3
  calc m * (C'.size + 1)
      ≤ m * D0.W_in + m * C0.reuse := h1
    _ ≤ C0.W_in + m * C0.reuse := Nat.add_le_add_right hWin_bound _
    _ = C0.size + 1 + (m - 1) * C0.reuse := h2
    _ ≤ C.size + 1 + (m - 1) * C.reuse := h4

/-- **Theorem 2(b) in complexity-measure form:**
If `C_{B, r}(f)` is at least `L r` for all `0 ≤ r ≤ R`, then `C_{B, R}(f ◇ g)` is bounded below. -/
theorem universal_reuse_lifting {B : Basis} {n m R : Nat} (hm : 0 < m)
    (f : (Fin n → Bool) → Bool) (hf_nc : ¬ IsConstant f)
    (g : (Fin m → Bool) → Bool) (hg_dep : DependsOnAll g)
    (hBm : B = .Bm → IsMonotone g)
    (hexF : ∀ r, r ≤ R → ∃ s, HasCircuit B (some r) f s)
    (hexFG : ∃ s, HasCircuit B (some R) (comp f g) s)
    (Bnd : Nat)
    (hBnd : ∀ r (hr : r ≤ R), Bnd + (m - 1) * r ≤ m * (circuitSize B (some r) f (hexF r hr) + 1) - 1) :
    Bnd ≤ circuitSize B (some R) (comp f g) hexFG := by
  obtain ⟨C, hsz, hR, hev⟩ := circuitSize_spec hexFG
  have hrle : C.reuse ≤ R := hR
  obtain ⟨C', hev', hRC', _, hbound⟩ := universal_reuse_lifting_circuit hm f hf_nc g hg_dep hBm C hev
  have hle : circuitSize B (some C.reuse) f (hexF C.reuse hrle) ≤ C'.size :=
    circuitSize_le (hexF C.reuse hrle) hRC' hev'
  have hb := hBnd C.reuse hrle
  have hmul : m * (circuitSize B (some C.reuse) f (hexF C.reuse hrle) + 1) ≤ m * (C'.size + 1) :=
    Nat.mul_le_mul_left m (Nat.add_le_add_right hle 1)
  have hpos : 1 ≤ m * (circuitSize B (some C.reuse) f (hexF C.reuse hrle) + 1) := by
    calc 1 = 1 * 1 := rfl
      _ ≤ m * (circuitSize B (some C.reuse) f (hexF C.reuse hrle) + 1) :=
          Nat.mul_le_mul hm (Nat.succ_le_succ (Nat.zero_le _))
  omega

/-! ### Single-variable restriction & exact gate-drop lemmas (for Theorems 1 & 5) -/

/-- Restrict a single variable `x := ε` in a circuit `C`, producing a `SimpDAG` on the same
`n` variables (with `x` eliminated) of identical `activeSize = C.size`. -/
def Circuit.substVar (C : Circuit B n) (x : Fin n) (ε : Bool) : SimpDAG B n :=
  C.projectToSimpDAG (fun v => if v == x then some ε else none)
                     (fun v => if v == x then none else some v)
                     (fun _ => false)
                     (fun _ _ => rfl)

theorem Circuit.substVar_activeSize (C : Circuit B n) (x : Fin n) (ε : Bool) :
    (C.substVar x ε).activeSize = C.size :=
  C.projectToSimpDAG_activeSize _ _ _ _

theorem Circuit.substVar_eval (C : Circuit B n) (x : Fin n) (ε : Bool) (α : Fin n → Bool) :
    (C.substVar x ε).eval α = C.eval (fun v => if v == x then ε else α v) := by
  rw [Circuit.substVar, C.projectToSimpDAG_eval]
  congr 1; funext v
  by_cases hvx : v = x
  · subst hvx; simp
  · have hne : (v == x) = false := by simp [hvx]
    simp [hne]

/-- Helper: if gate `i` uses variable `x` in `C`, then in `C.substVar x ε` it has a `const` input. -/
def Gate.usesVar (g : Gate n) (x : Fin n) : Prop :=
  (∃ p, g.l = .inp x p) ∨ (∃ p, g.r = .inp x p)

theorem substVar_hasConst_of_usesVar (C : Circuit B n) (x : Fin n) (ε : Bool)
    (i : Nat) (hi : i < C.gates.length) (huse : C.gates[i].usesVar x) :
    ∃ g, (C.substVar x ε).gates[i]'(by simp [Circuit.substVar, Circuit.projectToSimpDAG]; exact hi) = some g ∧
      ((∃ b, g.l = .const b) ∨ (∃ b, g.r = .const b)) := by
  refine ⟨⟨C.gates[i].op,
    substInputSig (fun v => if v == x then some ε else none) (fun v => if v == x then none else some v) (fun _ => false) C.gates[i].l,
    substInputSig (fun v => if v == x then some ε else none) (fun v => if v == x then none else some v) (fun _ => false) C.gates[i].r⟩,
    by simp [Circuit.substVar, Circuit.projectToSimpDAG], ?_⟩
  rcases huse with ⟨p, hl⟩ | ⟨p, hr⟩
  · left; rw [hl]; exact ⟨if p then ε else !ε, by simp [substInputSig]⟩
  · right; rw [hr]; exact ⟨if p then ε else !ε, by simp [substInputSig]⟩

/-- **1-Gate Drop Lemma:** If `x` enters at least 1 gate in `C` and `C.eval|_{x=ε}` is non-constant,
there exists a circuit `C'` computing `C.eval|_{x=ε}` with `C'.size + 1 ≤ C.size`. -/
theorem Circuit.restrict_drop_1 (C : Circuit B n) (x : Fin n) (ε : Bool)
    (hnc : ¬ IsConstant (fun α => C.eval (fun v => if v == x then ε else α v)))
    (g1 : Nat) (hg1 : g1 < C.gates.length) (hu1 : C.gates[g1].usesVar x) :
    ∃ C' : Circuit B n,
      (∀ α, C'.eval α = C.eval (fun v => if v == x then ε else α v)) ∧
      C'.size + 1 ≤ C.size := by
  let D := C.substVar x ε
  have hevD : D.eval = fun α => C.eval (fun v => if v == x then ε else α v) := by
    funext α; exact C.substVar_eval x ε α
  obtain ⟨g, hgk, hcg⟩ := substVar_hasConst_of_usesVar C x ε g1 hg1 hu1
  have hkD : g1 < D.gates.length := by simp [D, Circuit.substVar, Circuit.projectToSimpDAG]; exact hg1
  have his : (constInputAction g).isSome = true := (constInputAction_isSome_iff g).mpr hcg
  cases hact : constInputAction g with
  | none => rw [hact] at his; simp at his
  | some rf =>
      rcases rf with ⟨repl, flip⟩
      have ⟨hfl, hsig, hwf, _, hsem⟩ := constInputAction_spec D g1 hkD g hgk repl flip hact
      let D1 := D.elimGate g1 hkD g hgk repl flip hfl hsig hwf
      have hsz1 : D1.activeSize + 1 = C.size := by
        rw [D.elimGate_activeSize, C.substVar_activeSize]
      have hev1 : D1.eval = D.eval := by
        funext α; exact D.elimGate_eval g1 hkD g hgk repl flip hfl hsig hwf hsem α
      obtain ⟨D2, _, hev2, hsz2, _, _, hnc2, _, _⟩ := D1.exists_simplified (by rw [hev1, hevD]; exact hnc)
      let C' := D2.compact hnc2
      refine ⟨C', fun α => ?_, ?_⟩
      · rw [D2.compact_eval hnc2 α, congrFun hev2 α, congrFun hev1 α, congrFun hevD α]
      · rw [D2.compact_size hnc2]; omega

/-- **2-Gate Drop Lemma:** If `x` enters at least 2 distinct gates `g1 ≠ g2` in `C` and
`C.eval|_{x=ε}` is non-constant, then `∃ C'` computing `C.eval|_{x=ε}` with `C'.size + 2 ≤ C.size`. -/
theorem Circuit.restrict_drop_2 (C : Circuit B n) (x : Fin n) (ε : Bool)
    (hnc : ¬ IsConstant (fun α => C.eval (fun v => if v == x then ε else α v)))
    (g1 g2 : Nat) (hg1 : g1 < C.gates.length) (hg2 : g2 < C.gates.length) (hne : g1 ≠ g2)
    (hu1 : C.gates[g1].usesVar x) (hu2 : C.gates[g2].usesVar x) :
    ∃ C' : Circuit B n,
      (∀ α, C'.eval α = C.eval (fun v => if v == x then ε else α v)) ∧
      C'.size + 2 ≤ C.size := by
  let D := C.substVar x ε
  have hevD : D.eval = fun α => C.eval (fun v => if v == x then ε else α v) := by
    funext α; exact C.substVar_eval x ε α
  have hk1 : g1 < D.gates.length := by simp [D, Circuit.substVar, Circuit.projectToSimpDAG]; exact hg1
  have hk2 : g2 < D.gates.length := by simp [D, Circuit.substVar, Circuit.projectToSimpDAG]; exact hg2
  obtain ⟨ga, hga, hca⟩ := substVar_hasConst_of_usesVar C x ε g1 hg1 hu1
  obtain ⟨gb, hgb, hcb⟩ := substVar_hasConst_of_usesVar C x ε g2 hg2 hu2
  have his1 : (constInputAction ga).isSome = true := (constInputAction_isSome_iff ga).mpr hca
  cases hact1 : constInputAction ga with
  | none => rw [hact1] at his1; simp at his1
  | some rf1 =>
      rcases rf1 with ⟨repl1, flip1⟩
      have ⟨hfl1, hsig1, hwf1, _, hsem1⟩ := constInputAction_spec D g1 hk1 ga hga repl1 flip1 hact1
      let D1 := D.elimGate g1 hk1 ga hga repl1 flip1 hfl1 hsig1 hwf1
      have hsz1 : D1.activeSize + 1 = C.size := by rw [D.elimGate_activeSize, C.substVar_activeSize]
      have hev1 : D1.eval = D.eval := by
        funext α; exact D.elimGate_eval g1 hk1 ga hga repl1 flip1 hfl1 hsig1 hwf1 hsem1 α
      have hk2_1 : g2 < D1.gates.length := by simp [D1, SimpDAG.elimGate]; exact hk2
      let gb' := substGate g1 repl1 flip1 gb
      have hgb' : D1.gates[g2] = some gb' :=
        D.elimGate_getElem_ne g1 hk1 ga hga repl1 flip1 hfl1 hsig1 hwf1 g2 hk2 hne gb hgb
      have hcb' : (∃ b, gb'.l = .const b) ∨ (∃ b, gb'.r = .const b) := by
        rcases hcb with ⟨b, hl⟩ | ⟨b, hr⟩
        · left; exact ⟨b, by simp [gb', substGate, hl, substSig]⟩
        · right; exact ⟨b, by simp [gb', substGate, hr, substSig]⟩
      have his2 : (constInputAction gb').isSome = true := (constInputAction_isSome_iff gb').mpr hcb'
      cases hact2 : constInputAction gb' with
      | none => rw [hact2] at his2; simp at his2
      | some rf2 =>
          rcases rf2 with ⟨repl2, flip2⟩
          have ⟨hfl2, hsig2, hwf2, _, hsem2⟩ := constInputAction_spec D1 g2 hk2_1 gb' hgb' repl2 flip2 hact2
          let D2 := D1.elimGate g2 hk2_1 gb' hgb' repl2 flip2 hfl2 hsig2 hwf2
          have hsz2 : D2.activeSize + 1 = D1.activeSize :=
            D1.elimGate_activeSize g2 hk2_1 gb' hgb' repl2 flip2 hfl2 hsig2 hwf2
          have hev2 : D2.eval = D1.eval := by
            funext α; exact D1.elimGate_eval g2 hk2_1 gb' hgb' repl2 flip2 hfl2 hsig2 hwf2 hsem2 α
          obtain ⟨D3, _, hev3, hsz3, _, _, hnc3, _, _⟩ := D2.exists_simplified (by rw [hev2, hev1, hevD]; exact hnc)
          let C' := D3.compact hnc3
          refine ⟨C', fun α => ?_, ?_⟩
          · rw [D3.compact_eval hnc3 α, congrFun hev3 α, congrFun hev2 α, congrFun hev1 α, congrFun hevD α]
          · rw [D3.compact_size hnc3]; omega

/-- **3-Gate Drop Lemma (Direct Fan-Out `≥ 3`):** If `x` enters 3 pairwise distinct gates `g1, g2, g3`
in `C` and `C.eval|_{x=ε}` is non-constant, then `∃ C'` computing `C.eval|_{x=ε}` with `C'.size + 3 ≤ C.size`. -/
theorem Circuit.restrict_drop_3_vars (C : Circuit B n) (x : Fin n) (ε : Bool)
    (hnc : ¬ IsConstant (fun α => C.eval (fun v => if v == x then ε else α v)))
    (g1 g2 g3 : Nat)
    (hg1 : g1 < C.gates.length) (hg2 : g2 < C.gates.length) (hg3 : g3 < C.gates.length)
    (h12 : g1 ≠ g2) (h13 : g1 ≠ g3) (h23 : g2 ≠ g3)
    (hu1 : C.gates[g1].usesVar x) (hu2 : C.gates[g2].usesVar x) (hu3 : C.gates[g3].usesVar x) :
    ∃ C' : Circuit B n,
      (∀ α, C'.eval α = C.eval (fun v => if v == x then ε else α v)) ∧
      C'.size + 3 ≤ C.size := by
  let D := C.substVar x ε
  have hevD : D.eval = fun α => C.eval (fun v => if v == x then ε else α v) := by
    funext α; exact C.substVar_eval x ε α
  have hk1 : g1 < D.gates.length := by simp [D, Circuit.substVar, Circuit.projectToSimpDAG]; exact hg1
  have hk2 : g2 < D.gates.length := by simp [D, Circuit.substVar, Circuit.projectToSimpDAG]; exact hg2
  have hk3 : g3 < D.gates.length := by simp [D, Circuit.substVar, Circuit.projectToSimpDAG]; exact hg3
  obtain ⟨ga, hga, hca⟩ := substVar_hasConst_of_usesVar C x ε g1 hg1 hu1
  obtain ⟨gb, hgb, hcb⟩ := substVar_hasConst_of_usesVar C x ε g2 hg2 hu2
  obtain ⟨gc, hgc, hcc⟩ := substVar_hasConst_of_usesVar C x ε g3 hg3 hu3
  have his1 : (constInputAction ga).isSome = true := (constInputAction_isSome_iff ga).mpr hca
  cases hact1 : constInputAction ga with
  | none => rw [hact1] at his1; simp at his1
  | some rf1 =>
      rcases rf1 with ⟨repl1, flip1⟩
      have ⟨hfl1, hsig1, hwf1, _, hsem1⟩ := constInputAction_spec D g1 hk1 ga hga repl1 flip1 hact1
      let D1 := D.elimGate g1 hk1 ga hga repl1 flip1 hfl1 hsig1 hwf1
      have hsz1 : D1.activeSize + 1 = C.size := by rw [D.elimGate_activeSize, C.substVar_activeSize]
      have hev1 : D1.eval = D.eval := by
        funext α; exact D.elimGate_eval g1 hk1 ga hga repl1 flip1 hfl1 hsig1 hwf1 hsem1 α
      have hk2_1 : g2 < D1.gates.length := by simp [D1, SimpDAG.elimGate]; exact hk2
      let gb' := substGate g1 repl1 flip1 gb
      have hgb' : D1.gates[g2] = some gb' :=
        D.elimGate_getElem_ne g1 hk1 ga hga repl1 flip1 hfl1 hsig1 hwf1 g2 hk2 h12 gb hgb
      have hcb' : (∃ b, gb'.l = .const b) ∨ (∃ b, gb'.r = .const b) := by
        rcases hcb with ⟨b, hl⟩ | ⟨b, hr⟩
        · left; exact ⟨b, by simp [gb', substGate, hl, substSig]⟩
        · right; exact ⟨b, by simp [gb', substGate, hr, substSig]⟩
      have his2 : (constInputAction gb').isSome = true := (constInputAction_isSome_iff gb').mpr hcb'
      cases hact2 : constInputAction gb' with
      | none => rw [hact2] at his2; simp at his2
      | some rf2 =>
          rcases rf2 with ⟨repl2, flip2⟩
          have ⟨hfl2, hsig2, hwf2, _, hsem2⟩ := constInputAction_spec D1 g2 hk2_1 gb' hgb' repl2 flip2 hact2
          let D2 := D1.elimGate g2 hk2_1 gb' hgb' repl2 flip2 hfl2 hsig2 hwf2
          have hsz2 : D2.activeSize + 1 = D1.activeSize :=
            D1.elimGate_activeSize g2 hk2_1 gb' hgb' repl2 flip2 hfl2 hsig2 hwf2
          have hev2 : D2.eval = D1.eval := by
            funext α; exact D1.elimGate_eval g2 hk2_1 gb' hgb' repl2 flip2 hfl2 hsig2 hwf2 hsem2 α
          have hk3_1 : g3 < D1.gates.length := by simp [D1, SimpDAG.elimGate]; exact hk3
          let gc1 := substGate g1 repl1 flip1 gc
          have hgc1 : D1.gates[g3] = some gc1 :=
            D.elimGate_getElem_ne g1 hk1 ga hga repl1 flip1 hfl1 hsig1 hwf1 g3 hk3 h13 gc hgc
          have hcc1 : (∃ b, gc1.l = .const b) ∨ (∃ b, gc1.r = .const b) := by
            rcases hcc with ⟨b, hl⟩ | ⟨b, hr⟩
            · left; exact ⟨b, by simp [gc1, substGate, hl, substSig]⟩
            · right; exact ⟨b, by simp [gc1, substGate, hr, substSig]⟩
          have hk3_2 : g3 < D2.gates.length := by simp [D2, D1, SimpDAG.elimGate]; exact hk3
          let gc2 := substGate g2 repl2 flip2 gc1
          have hgc2 : D2.gates[g3] = some gc2 :=
            D1.elimGate_getElem_ne g2 hk2_1 gb' hgb' repl2 flip2 hfl2 hsig2 hwf2 g3 hk3_1 h23 gc1 hgc1
          have hcc2 : (∃ b, gc2.l = .const b) ∨ (∃ b, gc2.r = .const b) := by
            rcases hcc1 with ⟨b, hl⟩ | ⟨b, hr⟩
            · left; exact ⟨b, by simp [gc2, substGate, hl, substSig]⟩
            · right; exact ⟨b, by simp [gc2, substGate, hr, substSig]⟩
          have his3 : (constInputAction gc2).isSome = true := (constInputAction_isSome_iff gc2).mpr hcc2
          cases hact3 : constInputAction gc2 with
          | none => rw [hact3] at his3; simp at his3
          | some rf3 =>
              rcases rf3 with ⟨repl3, flip3⟩
              have ⟨hfl3, hsig3, hwf3, _, hsem3⟩ := constInputAction_spec D2 g3 hk3_2 gc2 hgc2 repl3 flip3 hact3
              let D3 := D2.elimGate g3 hk3_2 gc2 hgc2 repl3 flip3 hfl3 hsig3 hwf3
              have hsz3 : D3.activeSize + 1 = D2.activeSize :=
                D2.elimGate_activeSize g3 hk3_2 gc2 hgc2 repl3 flip3 hfl3 hsig3 hwf3
              have hev3 : D3.eval = D2.eval := by
                funext α; exact D2.elimGate_eval g3 hk3_2 gc2 hgc2 repl3 flip3 hfl3 hsig3 hwf3 hsem3 α
              obtain ⟨D4, _, hev4, hsz4, _, _, hnc4, _, _⟩ := D3.exists_simplified (by rw [hev3, hev2, hev1, hevD]; exact hnc)
              let C' := D4.compact hnc4
              refine ⟨C', fun α => ?_, ?_⟩
              · rw [D4.compact_eval hnc4 α, congrFun hev4 α, congrFun hev3 α, congrFun hev2 α, congrFun hev1 α, congrFun hevD α]
              · rw [D4.compact_size hnc4]; omega

/-- **3-Gate Drop Lemma (Cascade via Blocked Gate `g1`):** If `g1, g2, h` are three distinct gates in `C` such that
`g1` evaluates to a constant `c` under `x := ε`, `g2` uses `x`, and `h` takes `gate g1` as an input,
and `C.eval|_{x=ε}` is non-constant, then `∃ C'` computing `C.eval|_{x=ε}` with `C'.size + 3 ≤ C.size`. -/
theorem Circuit.restrict_drop_3 (C : Circuit B n) (x : Fin n) (ε c : Bool)
    (hnc : ¬ IsConstant (fun α => C.eval (fun v => if v == x then ε else α v)))
    (g1 g2 h : Nat)
    (hg1 : g1 < C.gates.length) (hg2 : g2 < C.gates.length) (hh : h < C.gates.length)
    (h12 : g1 ≠ g2) (h13 : g1 ≠ h) (h23 : g2 ≠ h)
    (hblk : ∀ α, ((C.substVar x ε).gateVals α).getD g1 false = c)
    (hu2 : C.gates[g2].usesVar x)
    (huh : C.gates[h].l = .gate g1 ∨ C.gates[h].r = .gate g1) :
    ∃ C' : Circuit B n,
      (∀ α, C'.eval α = C.eval (fun v => if v == x then ε else α v)) ∧
      C'.size + 3 ≤ C.size := by
  let D := C.substVar x ε
  have hevD : D.eval = fun α => C.eval (fun v => if v == x then ε else α v) := by
    funext α; exact C.substVar_eval x ε α
  have hk1 : g1 < D.gates.length := by simp [D, Circuit.substVar, Circuit.projectToSimpDAG]; exact hg1
  have hk2 : g2 < D.gates.length := by simp [D, Circuit.substVar, Circuit.projectToSimpDAG]; exact hg2
  have hk3 : h  < D.gates.length := by simp [D, Circuit.substVar, Circuit.projectToSimpDAG]; exact hh
  let ga : ExtGate n := ⟨C.gates[g1].op,
    substInputSig (fun v => if v == x then some ε else none) (fun v => if v == x then none else some v) (fun _ => false) C.gates[g1].l,
    substInputSig (fun v => if v == x then some ε else none) (fun v => if v == x then none else some v) (fun _ => false) C.gates[g1].r⟩
  have hga : D.gates[g1] = some ga := by simp [D, Circuit.substVar, Circuit.projectToSimpDAG, ga]
  let D1 := D.elimGate g1 hk1 ga hga (.const c) false (by simp) (by cases B <;> trivial) trivial
  have hsz1 : D1.activeSize + 1 = C.size := by
    have h1 := D.elimGate_activeSize g1 hk1 ga hga (.const c) false (by simp) (by cases B <;> trivial) trivial
    rw [h1]; exact C.substVar_activeSize x ε
  have hev1 : D1.eval = D.eval := by
    funext α; exact D.elimGate_eval g1 hk1 ga hga (.const c) false (by simp) (by cases B <;> trivial) trivial
      (fun α' => by simpa [evalExtSig] using hblk α') α
  obtain ⟨gb, hgb, hcb⟩ := substVar_hasConst_of_usesVar C x ε g2 hg2 hu2
  have hk2_1 : g2 < D1.gates.length := by simp [D1, SimpDAG.elimGate]; exact hk2
  let gb' := substGate g1 (.const c) false gb
  have hgb' : D1.gates[g2] = some gb' :=
    D.elimGate_getElem_ne g1 hk1 ga hga (.const c) false (by simp) (by cases B <;> trivial) trivial g2 hk2 h12 gb hgb
  have hcb' : (∃ b, gb'.l = .const b) ∨ (∃ b, gb'.r = .const b) := by
    rcases hcb with ⟨b, hl⟩ | ⟨b, hr⟩
    · left; exact ⟨b, by simp [gb', substGate, hl, substSig]⟩
    · right; exact ⟨b, by simp [gb', substGate, hr, substSig]⟩
  have his2 : (constInputAction gb').isSome = true := (constInputAction_isSome_iff gb').mpr hcb'
  cases hact2 : constInputAction gb' with
  | none => rw [hact2] at his2; simp at his2
  | some rf2 =>
      rcases rf2 with ⟨repl2, flip2⟩
      have ⟨hfl2, hsig2, hwf2, _, hsem2⟩ := constInputAction_spec D1 g2 hk2_1 gb' hgb' repl2 flip2 hact2
      let D2 := D1.elimGate g2 hk2_1 gb' hgb' repl2 flip2 hfl2 hsig2 hwf2
      have hsz2 : D2.activeSize + 1 = D1.activeSize :=
        D1.elimGate_activeSize g2 hk2_1 gb' hgb' repl2 flip2 hfl2 hsig2 hwf2
      have hev2 : D2.eval = D1.eval := by
        funext α; exact D1.elimGate_eval g2 hk2_1 gb' hgb' repl2 flip2 hfl2 hsig2 hwf2 hsem2 α
      let gh : ExtGate n := ⟨C.gates[h].op,
        substInputSig (fun v => if v == x then some ε else none) (fun v => if v == x then none else some v) (fun _ => false) C.gates[h].l,
        substInputSig (fun v => if v == x then some ε else none) (fun v => if v == x then none else some v) (fun _ => false) C.gates[h].r⟩
      have hgh : D.gates[h] = some gh := by simp [D, Circuit.substVar, Circuit.projectToSimpDAG, gh]
      have hk3_1 : h < D1.gates.length := by simp [D1, SimpDAG.elimGate]; exact hk3
      let gh1 := substGate g1 (.const c) false gh
      have hgh1 : D1.gates[h] = some gh1 :=
        D.elimGate_getElem_ne g1 hk1 ga hga (.const c) false (by simp) (by cases B <;> trivial) trivial h hk3 h13 gh hgh
      have hch1 : gh1.l = .const c ∨ gh1.r = .const c := by
        rcases huh with hl | hr
        · left; simp [gh1, substGate, gh, hl, substInputSig, substSig]
        · right; simp [gh1, substGate, gh, hr, substInputSig, substSig]
      have hk3_2 : h < D2.gates.length := by simp [D2, D1, SimpDAG.elimGate]; exact hk3
      let gh2 := substGate g2 repl2 flip2 gh1
      have hgh2 : D2.gates[h] = some gh2 :=
        D1.elimGate_getElem_ne g2 hk2_1 gb' hgb' repl2 flip2 hfl2 hsig2 hwf2 h hk3_1 h23 gh1 hgh1
      have hch2 : (∃ b, gh2.l = .const b) ∨ (∃ b, gh2.r = .const b) := by
        rcases hch1 with hl | hr
        · left; exact ⟨c, by simp [gh2, substGate, hl, substSig]⟩
        · right; exact ⟨c, by simp [gh2, substGate, hr, substSig]⟩
      have his3 : (constInputAction gh2).isSome = true := (constInputAction_isSome_iff gh2).mpr hch2
      cases hact3 : constInputAction gh2 with
      | none => rw [hact3] at his3; simp at his3
      | some rf3 =>
          rcases rf3 with ⟨repl3, flip3⟩
          have ⟨hfl3, hsig3, hwf3, _, hsem3⟩ := constInputAction_spec D2 h hk3_2 gh2 hgh2 repl3 flip3 hact3
          let D3 := D2.elimGate h hk3_2 gh2 hgh2 repl3 flip3 hfl3 hsig3 hwf3
          have hsz3 : D3.activeSize + 1 = D2.activeSize :=
            D2.elimGate_activeSize h hk3_2 gh2 hgh2 repl3 flip3 hfl3 hsig3 hwf3
          have hev3 : D3.eval = D2.eval := by
            funext α; exact D2.elimGate_eval h hk3_2 gh2 hgh2 repl3 flip3 hfl3 hsig3 hwf3 hsem3 α
          obtain ⟨D4, _, hev4, hsz4, _, _, hnc4, _, _⟩ := D3.exists_simplified (by rw [hev3, hev2, hev1, hevD]; exact hnc)
          let C' := D4.compact hnc4
          refine ⟨C', fun α => ?_, ?_⟩
          · rw [D4.compact_eval hnc4 α, congrFun hev4 α, congrFun hev3 α, congrFun hev2 α, congrFun hev1 α, congrFun hevD α]
          · rw [D4.compact_size hnc4]; omega

end DagReuseSpectrum
