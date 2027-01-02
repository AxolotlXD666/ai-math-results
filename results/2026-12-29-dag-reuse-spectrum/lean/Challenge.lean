module

@[expose] public section

/-!
# Exact General DAG Boolean Circuit Complexity and the Wire-Split Reuse Spectrum (Challenge)

Self-contained specification of fan-in-2 single-output DAG Boolean circuits over
the four standard bases `Bm ⊆ DM0 ⊆ U2 ⊆ B2`, the wire-split reuse budget `R(C)`,
reuse-bounded circuit complexity `C_{B, R}(f)`, and the seven headline theorems:
dead-free reduction, the Euler wire-split identity, universal `R`-reuse projection
lifting (circuit-level and complexity-level), and the 1-, 2-, and 3-gate restriction
drop lemmas.
-/

namespace DagReuseSpectrum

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

inductive Basis where
  | Bm
  | DM0
  | U2
  | B2
  deriving DecidableEq, Repr

inductive GateOp where
  | and2 (na nb : Bool)
  | or2  (na nb : Bool)
  | xor2 (inv : Bool)
  deriving DecidableEq, Repr

@[simp] def GateOp.eval : GateOp → Bool → Bool → Bool
  | .and2 na nb, a, b => (xor a na) && (xor b nb)
  | .or2  na nb, a, b => (xor a na) || (xor b nb)
  | .xor2 inv,   a, b => xor (xor a b) inv

def Basis.allowsOp : Basis → GateOp → Prop
  | .Bm,  op => op = .and2 false false ∨ op = .or2 false false
  | .DM0, op => op = .and2 false false ∨ op = .or2 false false
  | .U2,  op => match op with | .xor2 _ => False | _ => True
  | .B2,  _  => True

inductive Sig (n : Nat) where
  | inp  (v : Fin n) (pol : Bool)
  | gate (idx : Nat)
  deriving DecidableEq, Repr

inductive OutWire (n : Nat) where
  | inp  (v : Fin n) (pol : Bool)
  | gate (idx : Nat) (pol : Bool)
  deriving DecidableEq, Repr

def Basis.allowsSig : Basis → Sig n → Prop
  | .Bm, .inp _ pol => pol = true
  | _,   _          => True

def Basis.allowsOut : Basis → OutWire n → Prop
  | .Bm,  .inp  _ pol => pol = true
  | .Bm,  .gate _ pol => pol = true
  | .DM0, .gate _ pol => pol = true
  | _,    _           => True

structure Gate (n : Nat) where
  op : GateOp
  l  : Sig n
  r  : Sig n
  deriving DecidableEq, Repr

def Sig.wf (bound : Nat) : Sig n → Prop
  | .inp _ _ => True
  | .gate k  => k < bound

def OutWire.wf (bound : Nat) : OutWire n → Prop
  | .inp _ _  => True
  | .gate k _ => k < bound

structure Circuit (B : Basis) (n : Nat) where
  gates   : List (Gate n)
  out     : OutWire n
  wfGates : ∀ i (hi : i < gates.length),
      let g := gates[i]
      B.allowsOp g.op ∧ B.allowsSig g.l ∧ B.allowsSig g.r ∧ g.l.wf i ∧ g.r.wf i
  wfOut   : B.allowsOut out ∧ out.wf gates.length

def Circuit.size (C : Circuit B n) : Nat := C.gates.length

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

def Sig.isInpNat : Sig n → Nat
  | .inp _ _ => 1
  | .gate _  => 0

def Sig.isGateNat (k : Nat) : Sig n → Nat
  | .inp _ _ => 0
  | .gate j  => if j == k then 1 else 0

def OutWire.isInpNat : OutWire n → Nat
  | .inp _ _  => 1
  | .gate _ _ => 0

def OutWire.isGateNat (k : Nat) : OutWire n → Nat
  | .inp _ _  => 0
  | .gate j _ => if j == k then 1 else 0

def Circuit.W_in (C : Circuit B n) : Nat :=
  (C.gates.map (fun g => g.l.isInpNat + g.r.isInpNat)).sum + C.out.isInpNat

def Circuit.outDeg (C : Circuit B n) (k : Nat) : Nat :=
  (C.gates.map (fun g => g.l.isGateNat k + g.r.isGateNat k)).sum + C.out.isGateNat k

def Circuit.IsDeadFree (C : Circuit B n) : Prop :=
  ∀ k, k < C.size → 1 ≤ C.outDeg k

def Circuit.reuse (C : Circuit B n) : Nat :=
  ((List.range C.size).map (fun k => C.outDeg k - 1)).sum

def Circuit.withinReuse (C : Circuit B n) : Option Nat → Prop
  | none   => True
  | some R => C.reuse ≤ R

def HasCircuit (B : Basis) (R : Option Nat) (f : (Fin n → Bool) → Bool) (s : Nat) : Prop :=
  ∃ C : Circuit B n, C.size = s ∧ C.withinReuse R ∧ C.eval = f

noncomputable def circuitSize (B : Basis) (R : Option Nat)
    (f : (Fin n → Bool) → Bool) (hex : ∃ s, HasCircuit B R f s) : Nat :=
  natMin (HasCircuit B R f) hex

def comp {n m : Nat} (f : (Fin n → Bool) → Bool) (g : (Fin m → Bool) → Bool) :
    (Fin (n * m) → Bool) → Bool :=
  fun α => f (fun i => g (fun j => α ⟨i.val * m + j.val, by
    have hi : i.val + 1 ≤ n := i.isLt
    have hj : j.val < m := j.isLt
    calc i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left hj _
      _ = (i.val + 1) * m := by rw [Nat.succ_mul]
      _ ≤ n * m := Nat.mul_le_mul_right m hi⟩))

def DependsOn (f : (Fin n → Bool) → Bool) (v : Fin n) : Prop :=
  ∃ α : Fin n → Bool, f (fun u => if u == v then false else α u) ≠
                      f (fun u => if u == v then true  else α u)

def DependsOnAll (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ v : Fin n, DependsOn f v

def IsConstant (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ b : Bool, ∀ α, f α = b

def IsMonotone (g : (Fin m → Bool) → Bool) : Prop :=
  ∀ α β : Fin m → Bool, (∀ j, α j = true → β j = true) → g α = true → g β = true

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

def Circuit.substVar (C : Circuit B n) (x : Fin n) (ε : Bool) : SimpDAG B n :=
  C.projectToSimpDAG (fun v => if v == x then some ε else none)
                     (fun v => if v == x then none else some v)
                     (fun _ => false)
                     (fun _ _ => rfl)

def Gate.usesVar (g : Gate n) (x : Fin n) : Prop :=
  (∃ p, g.l = .inp x p) ∨ (∃ p, g.r = .inp x p)

/-- Every circuit computing a non-constant function admits an equivalent dead-free circuit
    with no larger size or reuse budget. -/
theorem Circuit.exists_deadFree_thm (C : Circuit B n) (hnc : ¬ IsConstant C.eval) :
    ∃ C' : Circuit B n,
      C'.eval = C.eval ∧
      C'.size ≤ C.size ∧
      C'.reuse ≤ C.reuse ∧
      C'.IsDeadFree := by
  sorry

/-- Euler Wire-Split Identity: for every dead-free circuit `C`, `C.size + 1 = C.W_in + C.reuse`. -/
theorem Circuit.euler_wire_split_thm (C : Circuit B n) (hdf : C.IsDeadFree) :
    C.size + 1 = C.W_in + C.reuse := by
  sorry

/-- Universal `R`-Reuse Projection Lifting Theorem (circuit level). -/
theorem universal_reuse_lifting_circuit_thm {B : Basis} {n m : Nat} (hm : 0 < m)
    (f : (Fin n → Bool) → Bool) (hf_nc : ¬ IsConstant f)
    (g : (Fin m → Bool) → Bool) (hg_dep : DependsOnAll g)
    (hBm : B = .Bm → IsMonotone g)
    (C : Circuit B (n * m)) (heval : C.eval = comp f g) :
    ∃ C' : Circuit B n,
      C'.eval = f ∧
      C'.reuse ≤ C.reuse ∧
      C'.IsDeadFree ∧
      m * (C'.size + 1) ≤ C.size + 1 + (m - 1) * C.reuse := by
  sorry

/-- Universal `R`-Reuse Projection Lifting Theorem (complexity level). -/
theorem universal_reuse_lifting_thm {B : Basis} {n m R : Nat} (hm : 0 < m)
    (f : (Fin n → Bool) → Bool) (hf_nc : ¬ IsConstant f)
    (g : (Fin m → Bool) → Bool) (hg_dep : DependsOnAll g)
    (hBm : B = .Bm → IsMonotone g)
    (hexF : ∀ r, r ≤ R → ∃ s, HasCircuit B (some r) f s)
    (hexFG : ∃ s, HasCircuit B (some R) (comp f g) s)
    (Bnd : Nat)
    (hBnd : ∀ r (hr : r ≤ R), Bnd + (m - 1) * r ≤ m * (circuitSize B (some r) f (hexF r hr) + 1) - 1) :
    Bnd ≤ circuitSize B (some R) (comp f g) hexFG := by
  sorry

/-- 1-Gate Restriction Drop Lemma. -/
theorem Circuit.restrict_drop_1_thm (C : Circuit B n) (x : Fin n) (ε : Bool)
    (hnc : ¬ IsConstant (fun α => C.eval (fun v => if v == x then ε else α v)))
    (g1 : Nat) (hg1 : g1 < C.gates.length) (hu1 : C.gates[g1].usesVar x) :
    ∃ C' : Circuit B n,
      (∀ α, C'.eval α = C.eval (fun v => if v == x then ε else α v)) ∧
      C'.size + 1 ≤ C.size := by
  sorry

/-- 2-Gate Restriction Drop Lemma. -/
theorem Circuit.restrict_drop_2_thm (C : Circuit B n) (x : Fin n) (ε : Bool)
    (hnc : ¬ IsConstant (fun α => C.eval (fun v => if v == x then ε else α v)))
    (g1 g2 : Nat) (hg1 : g1 < C.gates.length) (hg2 : g2 < C.gates.length) (hne : g1 ≠ g2)
    (hu1 : C.gates[g1].usesVar x) (hu2 : C.gates[g2].usesVar x) :
    ∃ C' : Circuit B n,
      (∀ α, C'.eval α = C.eval (fun v => if v == x then ε else α v)) ∧
      C'.size + 2 ≤ C.size := by
  sorry

/-- 3-Gate Restriction Drop Lemma. -/
theorem Circuit.restrict_drop_3_thm (C : Circuit B n) (x : Fin n) (ε c : Bool)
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
  sorry

end DagReuseSpectrum
