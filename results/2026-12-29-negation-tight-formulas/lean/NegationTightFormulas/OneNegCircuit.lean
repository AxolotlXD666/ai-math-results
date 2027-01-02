module

public import NegationTightFormulas.SymmetricParity

@[expose] public section

/-!
# Theorem 4: Exact 1-Negation DAG Circuit Complexity (`d(f) = 1`)

This module formalizes DAG circuits over `{AND, OR, NOT}` (with constants `0, 1`),
single-gate constant substitution and propagation (`compileSubst`), and proves:

1. **Unique Negation Input (`one_not_unique_negated_input`)**:
   In every 1-NOT DAG circuit computing a chain-tight function `f` with `d(f) = 1`,
   the unique NOT gate's input wire computes `δ_1(f)` identically, and replacing its
   output wire by constant `true` (resp. `false`) computes `ρ_0(f)` (resp. `ρ_1(f)`).
2. **Exact 1-NOT Circuit Identities**:
   - `f(0^n) = true, f(1^n) = false`:  `C^(1)(f) = C_m(δ_1(f))`.
   - `f(0^n) = false, f(1^n) = false`: `C^(1)(f) = C_m(ρ_0(f), δ_1(f)) + 1`.
   - `f(0^n) = true, f(1^n) = true`:   `C^(1)(f) = C_m(δ_1(f), ρ_1(f)) + 1`.
3. **Two-Gate Elimination Bound (`f(0^n) = false, f(1^n) = true`)**:
   `min (C_m(ρ_0(f), δ_1(f))) (C_m(ρ_1(f), δ_1(f))) + 2 ≤ C^(1)(f)`.
4. **Strict Separation for 3-Variable Parity (`xor3_one_not_circuit_ge_seven`)**:
   Purely combinatorial proof of `C_m(MAJ_3) ≥ 4`, `C_m(T_1^3, MAJ_3) ≥ 5`,
   `C_m(T_3^3, MAJ_3) ≥ 5`, and consequently `C^(1)(XOR_3) ≥ 7 > 6 = C_{U_2}(XOR_3)`.
-/

namespace NegationTightFormulas

/-! ### DAG Circuit Representation (Snoc-Ordered Straight-Line Programs) -/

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

theorem Wire.wf_mono {n : Nat} {w : Wire n} {b1 b2 : Nat} (h : w.wf b1) (hle : b1 ≤ b2) :
    w.wf b2 := by
  cases w with
  | const _ => trivial
  | var _ => trivial
  | gate idx => exact Nat.lt_of_lt_of_le h hle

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

def Gate.usesGate {n : Nat} (k : Nat) : Gate n → Bool
  | .and a b => decide (a = .gate k ∨ b = .gate k)
  | .or a b => decide (a = .gate k ∨ b = .gate k)
  | .not a => decide (a = .gate k)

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

def GateSeq.getGate {n : Nat} : GateSeq n → Nat → Option (Gate n)
  | .nil, _ => none
  | .snoc prev g, idx => if idx = prev.len then some g else prev.getGate idx

def GateSeq.onlyNotAt {n : Nat} (gs : GateSeq n) (kNot : Nat) : Prop :=
  match gs with
  | .nil => True
  | .snoc prev g => prev.onlyNotAt kNot ∧ (prev.len ≠ kNot → g.isBin = true)

def GateSeq.usesCount {n : Nat} (gs : GateSeq n) (k : Nat) : Nat :=
  match gs with
  | .nil => 0
  | .snoc prev g => prev.usesCount k + (if prev.len ≠ k ∧ g.usesGate k = true then 1 else 0)

theorem GateSeq.binSize_eq_len_of_negCount_zero {n : Nat} (gs : GateSeq n)
    (h0 : gs.negCount = 0) : gs.binSize = gs.len := by
  induction gs with
  | nil => rfl
  | snoc prev g ih =>
    cases g <;> simp only [GateSeq.negCount, GateSeq.binSize, GateSeq.len,
      Gate.isNot, Gate.isBin, ↓reduceIte] at h0 ⊢
    · have := ih (by omega); omega
    · have := ih (by omega); omega
    · omega

theorem GateSeq.onlyNotAt_of_negCount_zero {n : Nat} (gs : GateSeq n) (h0 : gs.negCount = 0)
    (k : Nat) : gs.onlyNotAt k := by
  induction gs with
  | nil => trivial
  | snoc prev g ih =>
    cases g <;> simp only [GateSeq.negCount, Gate.isNot, ↓reduceIte] at h0
    · exact ⟨ih (by omega), fun _ => rfl⟩
    · exact ⟨ih (by omega), fun _ => rfl⟩
    · omega

theorem GateSeq.getGate_lt {n : Nat} (gs : GateSeq n) {idx : Nat} {g : Gate n}
    (hget : gs.getGate idx = some g) : idx < gs.len := by
  induction gs with
  | nil => simp [GateSeq.getGate] at hget
  | snoc prev g0 ih =>
    by_cases h : idx = prev.len
    · subst h; simp [GateSeq.len]
    · simp only [GateSeq.getGate, h, ↓reduceIte] at hget
      have := ih hget; simp [GateSeq.len]; omega

theorem GateSeq.getGate_wf {n : Nat} (gs : GateSeq n) (hwf : gs.WF) {idx : Nat} {g : Gate n}
    (hget : gs.getGate idx = some g) : g.wf idx := by
  induction gs with
  | nil => simp [GateSeq.getGate] at hget
  | snoc prev g0 ih =>
    rcases hwf with ⟨hpwf, hg0wf⟩
    by_cases h : idx = prev.len
    · subst h
      simp only [GateSeq.getGate, ↓reduceIte, Option.some.injEq] at hget
      subst hget; exact hg0wf
    · simp only [GateSeq.getGate, h, ↓reduceIte] at hget
      exact ih hpwf hget

theorem GateSeq.negCount_one_spec {n : Nat} (gs : GateSeq n) (hwf : gs.WF)
    (h1 : gs.negCount = 1) :
    ∃ kNot : Nat, ∃ a : Wire n,
      kNot < gs.len ∧ gs.getGate kNot = some (.not a) ∧ a.wf kNot ∧ gs.onlyNotAt kNot := by
  induction gs with
  | nil => simp [GateSeq.negCount] at h1
  | snoc prev g ih =>
    rcases hwf with ⟨hpwf, hgwf⟩
    cases g with
    | and u v =>
      simp only [GateSeq.negCount, Gate.isNot, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
      rcases ih hpwf h1 with ⟨k, a, hk, hget, hawf, honly⟩
      refine ⟨k, a, by simp [GateSeq.len]; omega, ?_, hawf, ⟨honly, fun _ => rfl⟩⟩
      simp [GateSeq.getGate, show k ≠ prev.len by omega, hget]
    | or u v =>
      simp only [GateSeq.negCount, Gate.isNot, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
      rcases ih hpwf h1 with ⟨k, a, hk, hget, hawf, honly⟩
      refine ⟨k, a, by simp [GateSeq.len]; omega, ?_, hawf, ⟨honly, fun _ => rfl⟩⟩
      simp [GateSeq.getGate, show k ≠ prev.len by omega, hget]
    | not a =>
      simp only [GateSeq.negCount, Gate.isNot, ↓reduceIte] at h1
      have h0 : prev.negCount = 0 := by omega
      refine ⟨prev.len, a, by simp [GateSeq.len], by simp [GateSeq.getGate], hgwf, ?_⟩
      exact ⟨prev.onlyNotAt_of_negCount_zero h0 prev.len, fun hne => absurd rfl hne⟩

theorem GateSeq.usesCount_eq_one_spec {n : Nat} (gs : GateSeq n) {k : Nat}
    (h1 : gs.usesCount k = 1) :
    ∃ j1 : Nat, ∃ g1 : Gate n,
      j1 < gs.len ∧ j1 ≠ k ∧ gs.getGate j1 = some g1 ∧ g1.usesGate k = true ∧
      ∀ j g, gs.getGate j = some g → j ≠ k → g.usesGate k = true → j = j1 := by
  induction gs with
  | nil => simp [GateSeq.usesCount] at h1
  | snoc prev g ih =>
    simp only [GateSeq.usesCount] at h1
    by_cases hcur : prev.len ≠ k ∧ g.usesGate k = true
    · rw [ite_eq_left hcur] at h1
      have h0 : prev.usesCount k = 0 := by omega
      refine ⟨prev.len, g, by simp [GateSeq.len], hcur.1, by simp [GateSeq.getGate], hcur.2, ?_⟩
      intro j gj hget hjk huse
      by_cases hj : j = prev.len
      · exact hj
      · simp only [GateSeq.getGate, hj, ↓reduceIte] at hget
        exfalso
        clear ih h1 hcur hj
        induction prev with
        | nil => simp [GateSeq.getGate] at hget
        | snoc p' g' ih' =>
          simp only [GateSeq.usesCount] at h0
          by_cases hj' : j = p'.len
          · subst hj'
            simp only [GateSeq.getGate, ↓reduceIte, Option.some.injEq] at hget
            subst hget
            have hcond : p'.len ≠ k ∧ g'.usesGate k = true := ⟨hjk, huse⟩
            rw [ite_eq_left hcond] at h0; omega
          · simp only [GateSeq.getGate, hj', ↓reduceIte] at hget
            exact ih' (by omega) hget
    · rw [ite_eq_right hcur] at h1
      rcases ih (by omega) with ⟨j1, g1, hj1, hj1k, hget1, huse1, huniq⟩
      refine ⟨j1, g1, by simp [GateSeq.len]; omega, hj1k, ?_, huse1, ?_⟩
      · simp [GateSeq.getGate, show j1 ≠ prev.len by omega, hget1]
      · intro j gj hget hjk huse
        by_cases hj : j = prev.len
        · subst hj
          simp only [GateSeq.getGate, ↓reduceIte, Option.some.injEq] at hget
          subst hget; exact absurd ⟨hjk, huse⟩ hcur
        · simp only [GateSeq.getGate, hj, ↓reduceIte] at hget
          exact huniq j gj hget hjk huse

theorem GateSeq.usesCount_eq_zero_getGate {n : Nat} (gs : GateSeq n) {k : Nat}
    (h0 : gs.usesCount k = 0) {j : Nat} {g : Gate n}
    (hget : gs.getGate j = some g) (hjk : j ≠ k) : g.usesGate k = false := by
  induction gs with
  | nil => simp [GateSeq.getGate] at hget
  | snoc prev g0 ih =>
    simp only [GateSeq.usesCount] at h0
    by_cases hj : j = prev.len
    · subst hj
      simp only [GateSeq.getGate, ↓reduceIte, Option.some.injEq] at hget
      subst hget
      cases hu : g0.usesGate k
      · rfl
      · have hcond : prev.len ≠ k ∧ g0.usesGate k = true := ⟨hjk, hu⟩
        rw [ite_eq_left hcond] at h0; omega
    · simp only [GateSeq.getGate, hj, ↓reduceIte] at hget
      exact ih (by omega) hget

/-! ### Evaluation and Single-Gate Substitution Semantics -/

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

theorem evalSeq_snoc_lt {n : Nat} (prev : GateSeq n) (g : Gate n) (x : Vert n)
    {idx : Nat} (hlt : idx < prev.len) :
    evalSeq (.snoc prev g) x idx = evalSeq prev x idx := by
  simp only [evalSeq, show idx ≠ prev.len by omega, ↓reduceIte]

theorem evalWire_snoc {n : Nat} (prev : GateSeq n) (g : Gate n) (x : Vert n)
    {w : Wire n} (hw : w.wf prev.len) :
    evalWire (evalSeq (.snoc prev g) x) x w = evalWire (evalSeq prev x) x w := by
  cases w with
  | const _ => rfl
  | var _ => rfl
  | gate idx => exact evalSeq_snoc_lt prev g x hw

theorem evalSeq_getGate {n : Nat} (gs : GateSeq n) (x : Vert n)
    {idx : Nat} {g : Gate n} (hget : gs.getGate idx = some g) (hwf : gs.WF) :
    evalSeq gs x idx = evalGate (evalSeq gs x) x g := by
  induction gs with
  | nil => simp [GateSeq.getGate] at hget
  | snoc prev g0 ih =>
    rcases hwf with ⟨hpwf, hg0wf⟩
    by_cases h : idx = prev.len
    · subst h
      simp only [GateSeq.getGate, ↓reduceIte, Option.some.injEq] at hget
      subst hget
      have hlhs : evalSeq (.snoc prev g0) x prev.len = evalGate (evalSeq prev x) x g0 := by
        simp [evalSeq]
      rw [hlhs]
      cases g0 with
      | and a b =>
        simp only [evalGate, evalWire_snoc prev _ x hg0wf.1, evalWire_snoc prev _ x hg0wf.2]
      | or a b =>
        simp only [evalGate, evalWire_snoc prev _ x hg0wf.1, evalWire_snoc prev _ x hg0wf.2]
      | not a =>
        simp only [evalGate, evalWire_snoc prev _ x hg0wf]
    · simp only [GateSeq.getGate, h, ↓reduceIte] at hget
      have hlt := prev.getGate_lt hget
      have hgwf_idx := prev.getGate_wf hpwf hget
      have hgwf : g.wf prev.len := by
        cases g with
        | and a b => exact ⟨a.wf_mono hgwf_idx.1 (by omega), b.wf_mono hgwf_idx.2 (by omega)⟩
        | or a b => exact ⟨a.wf_mono hgwf_idx.1 (by omega), b.wf_mono hgwf_idx.2 (by omega)⟩
        | not a => exact a.wf_mono hgwf_idx (by omega)
      rw [evalSeq_snoc_lt prev g0 x hlt, ih hget hpwf]
      cases g with
      | and a b =>
        simp only [evalGate, evalWire_snoc prev g0 x hgwf.1, evalWire_snoc prev g0 x hgwf.2]
      | or a b =>
        simp only [evalGate, evalWire_snoc prev g0 x hgwf.1, evalWire_snoc prev g0 x hgwf.2]
      | not a =>
        simp only [evalGate, evalWire_snoc prev g0 x hgwf]

/-- Evaluation of `gs` with gate `kNot` overridden to constant `c`. -/
def evalSeqSubst {n : Nat} (gs : GateSeq n) (kNot : Nat) (c : Bool) (x : Vert n) : Nat → Bool :=
  match gs with
  | .nil => fun _ => false
  | .snoc prev g =>
    let env := evalSeqSubst prev kNot c x
    fun idx => if idx = prev.len then (if prev.len = kNot then c else evalGate env x g) else env idx

theorem evalSeqSubst_mono {n : Nat} (gs : GateSeq n) {kNot : Nat}
    (honly : gs.onlyNotAt kNot) {x y : Vert n} (hble : Ble x y)
    {c1 c2 : Bool} (hc : c1 = true → c2 = true) :
    ∀ idx : Nat, evalSeqSubst gs kNot c1 x idx = true → evalSeqSubst gs kNot c2 y idx = true := by
  induction gs with
  | nil => intro _ h; exact h
  | snoc prev g ih =>
    rcases honly with ⟨hponly, hgbin⟩
    have ihp := ih hponly
    have hwire : ∀ w : Wire n,
        evalWire (evalSeqSubst prev kNot c1 x) x w = true →
        evalWire (evalSeqSubst prev kNot c2 y) y w = true := by
      intro w hw
      cases w with
      | const _ => exact hw
      | var i => exact hble i hw
      | gate idx => exact ihp idx hw
    intro idx hidx
    simp only [evalSeqSubst] at hidx ⊢
    by_cases h1 : idx = prev.len
    · rw [ite_eq_left h1] at hidx ⊢
      by_cases h2 : prev.len = kNot
      · rw [ite_eq_left h2] at hidx ⊢; exact hc hidx
      · rw [ite_eq_right h2] at hidx ⊢
        have hb := hgbin h2
        cases g with
        | and a b =>
          simp only [evalGate, Bool.and_eq_true] at hidx ⊢
          exact ⟨hwire a hidx.1, hwire b hidx.2⟩
        | or a b =>
          simp only [evalGate, Bool.or_eq_true] at hidx ⊢
          exact hidx.elim (fun h => Or.inl (hwire a h)) (fun h => Or.inr (hwire b h))
        | not _ => simp [Gate.isBin] at hb
    · rw [ite_eq_right h1] at hidx ⊢
      exact ihp idx hidx

theorem evalWire_subst_mono {n : Nat} (gs : GateSeq n) {kNot : Nat}
    (honly : gs.onlyNotAt kNot) (w : Wire n) {x y : Vert n} (hble : Ble x y)
    {c1 c2 : Bool} (hc : c1 = true → c2 = true) :
    evalWire (evalSeqSubst gs kNot c1 x) x w = true →
    evalWire (evalSeqSubst gs kNot c2 y) y w = true := by
  cases w with
  | const _ => exact id
  | var i => exact hble i
  | gate idx => exact evalSeqSubst_mono gs honly hble hc idx

theorem evalSeq_negCount_zero_mono {n : Nat} (gs : GateSeq n) (h0 : gs.negCount = 0)
    (w : Wire n) : IsMonotone (fun x => evalWire (evalSeq gs x) x w) := by
  have heq : ∀ x idx, evalSeqSubst gs gs.len false x idx = evalSeq gs x idx := by
    intro x
    suffices ∀ (p : GateSeq n), p.len ≤ gs.len → ∀ idx,
        evalSeqSubst p gs.len false x idx = evalSeq p x idx from this gs (Nat.le_refl _)
    intro p
    induction p with
    | nil => intro _ _; rfl
    | snoc p' g' ih' =>
      intro hle idx
      simp only [GateSeq.len] at hle
      have hfun : evalSeqSubst p' gs.len false x = evalSeq p' x := funext (ih' (by omega))
      simp only [evalSeqSubst, evalSeq, hfun, show p'.len ≠ gs.len by omega, ↓reduceIte]
  intro x y hble hx
  have h1 : evalWire (evalSeqSubst gs gs.len false x) x w = true := by
    cases w with
    | const _ => exact hx
    | var _ => exact hx
    | gate idx => rw [evalWire, heq]; exact hx
  have h2 := evalWire_subst_mono gs (gs.onlyNotAt_of_negCount_zero h0 gs.len) w hble id h1
  cases w with
  | const _ => exact h2
  | var _ => exact h2
  | gate idx => rw [evalWire, heq] at h2; exact h2

theorem evalSeqSubst_eq_evalSeq_of_eq {n : Nat} (gs : GateSeq n) {kNot : Nat}
    (x : Vert n) {c : Bool} (hc : evalSeq gs x kNot = c) :
    ∀ idx : Nat, evalSeqSubst gs kNot c x idx = evalSeq gs x idx := by
  induction gs with
  | nil => intro _; rfl
  | snoc prev g ih =>
    by_cases h : prev.len = kNot
    · have hprev : ∀ (p : GateSeq n), p.len ≤ kNot →
          ∀ idx, evalSeqSubst p kNot c x idx = evalSeq p x idx := by
        intro p
        induction p with
        | nil => intro _ _; rfl
        | snoc p' g' ih' =>
          intro hle idx
          simp only [GateSeq.len] at hle
          have hfun : evalSeqSubst p' kNot c x = evalSeq p' x := funext (ih' (by omega))
          simp only [evalSeqSubst, evalSeq, hfun, show p'.len ≠ kNot by omega, ↓reduceIte]
      have hfun : evalSeqSubst prev kNot c x = evalSeq prev x := funext (hprev prev (by omega))
      intro idx
      simp only [evalSeqSubst, evalSeq, hfun]
      by_cases hidx : idx = prev.len
      · simp only [hidx, h, ↓reduceIte]
        subst h; simp only [evalSeq, ↓reduceIte] at hc; exact hc.symm
      · simp only [hidx, ↓reduceIte]
    · have hc' : evalSeq prev x kNot = c := by
        simp only [evalSeq, show kNot ≠ prev.len by omega, ↓reduceIte] at hc
        exact hc
      have hfun : evalSeqSubst prev kNot c x = evalSeq prev x := funext (ih hc')
      intro idx
      simp only [evalSeqSubst, evalSeq, hfun, h, ↓reduceIte]

theorem evalSeqSubst_lt_kNot {n : Nat} (gs : GateSeq n) (hwf : gs.WF)
    {kNot : Nat} (c : Bool) (x : Vert n) :
    ∀ idx < kNot, evalSeqSubst gs kNot c x idx = evalSeq gs x idx := by
  induction gs with
  | nil => intro _ _; rfl
  | snoc prev g ih =>
    rcases hwf with ⟨hpwf, hgwf⟩
    have ihp := ih hpwf
    intro idx hlt
    by_cases h1 : idx = prev.len
    · subst h1
      simp only [evalSeqSubst, evalSeq, ↓reduceIte, show prev.len ≠ kNot by omega]
      have hwire : ∀ w : Wire n, w.wf prev.len →
          evalWire (evalSeqSubst prev kNot c x) x w = evalWire (evalSeq prev x) x w := by
        intro w hw
        cases w with
        | const _ => rfl
        | var _ => rfl
        | gate i => exact ihp i (Nat.lt_trans hw hlt)
      cases g with
      | and a b => simp only [evalGate, hwire a hgwf.1, hwire b hgwf.2]
      | or a b => simp only [evalGate, hwire a hgwf.1, hwire b hgwf.2]
      | not a => simp only [evalGate, hwire a hgwf]
    · simp only [evalSeqSubst, evalSeq, h1, ↓reduceIte]
      exact ihp idx hlt

theorem evalWire_subst_lt {n : Nat} (gs : GateSeq n) (hwf : gs.WF)
    {kNot : Nat} (c : Bool) (x : Vert n) {w : Wire n} (hw : w.wf kNot) :
    evalWire (evalSeqSubst gs kNot c x) x w = evalWire (evalSeq gs x) x w := by
  cases w with
  | const _ => rfl
  | var _ => rfl
  | gate idx => exact evalSeqSubst_lt_kNot gs hwf c x idx hw

/-- Unified dirty-set independence lemma: if `Dirty kNot` and no clean gate reads a dirty gate,
    then overriding `kNot` does not change any clean gate's value. -/
theorem evalSeqSubst_eq_outside {n : Nat} (gs : GateSeq n) {kNot : Nat} (c : Bool) (x : Vert n)
    (Dirty : Nat → Prop) (hdk : Dirty kNot)
    (hclosed : ∀ j g, gs.getGate j = some g → ¬ Dirty j → ∀ d, Dirty d → g.usesGate d = false) :
    ∀ idx, ¬ Dirty idx → evalSeqSubst gs kNot c x idx = evalSeq gs x idx := by
  induction gs with
  | nil => intro _ _; rfl
  | snoc prev g ih =>
    have hclosed_prev : ∀ j g', prev.getGate j = some g' → ¬ Dirty j →
        ∀ d, Dirty d → g'.usesGate d = false := by
      intro j g' hget hnd d hd
      have hlt := prev.getGate_lt hget
      have hget' : (GateSeq.snoc prev g).getGate j = some g' := by
        simp [GateSeq.getGate, show j ≠ prev.len by omega, hget]
      exact hclosed j g' hget' hnd d hd
    have ihp := ih hclosed_prev
    intro idx hnd
    by_cases h1 : idx = prev.len
    · subst h1
      have hne : prev.len ≠ kNot := fun heq => hnd (heq ▸ hdk)
      simp only [evalSeqSubst, evalSeq, ↓reduceIte, hne]
      have hcur : ∀ d, Dirty d → g.usesGate d = false :=
        hclosed prev.len g (by simp [GateSeq.getGate]) hnd
      have hwire : ∀ w : Wire n, (∀ d, Dirty d → w ≠ .gate d) →
          evalWire (evalSeqSubst prev kNot c x) x w = evalWire (evalSeq prev x) x w := by
        intro w hw
        cases w with
        | const _ => rfl
        | var _ => rfl
        | gate i => exact ihp i (fun hdi => hw i hdi rfl)
      cases g with
      | and a b =>
        have ha : ∀ d, Dirty d → a ≠ .gate d := by
          intro d hd heq; have := hcur d hd; simp [Gate.usesGate, heq] at this
        have hb : ∀ d, Dirty d → b ≠ .gate d := by
          intro d hd heq; have := hcur d hd; simp [Gate.usesGate, heq] at this
        simp only [evalGate, hwire a ha, hwire b hb]
      | or a b =>
        have ha : ∀ d, Dirty d → a ≠ .gate d := by
          intro d hd heq; have := hcur d hd; simp [Gate.usesGate, heq] at this
        have hb : ∀ d, Dirty d → b ≠ .gate d := by
          intro d hd heq; have := hcur d hd; simp [Gate.usesGate, heq] at this
        simp only [evalGate, hwire a ha, hwire b hb]
      | not a =>
        have ha : ∀ d, Dirty d → a ≠ .gate d := by
          intro d hd heq; have := hcur d hd; simp [Gate.usesGate, heq] at this
        simp only [evalGate, hwire a ha]
    · simp only [evalSeqSubst, evalSeq, h1, ↓reduceIte]
      exact ihp idx hnd

/-! ### Constant Substitution & Gate-Elimination Compiler (`compileSubst`) -/

structure SubstState (n : Nat) where
  emitted : GateSeq n
  map : Nat → Wire n
  skips : Nat

def mapWire {n : Nat} (m : Nat → Wire n) : Wire n → Wire n
  | .const b => .const b
  | .var i => .var i
  | .gate idx => m idx

def simpAnd {n : Nat} (st : SubstState n) (u v : Wire n) : SubstState n × Wire n :=
  match u, v with
  | .const false, _ => ({ st with skips := st.skips + 1 }, .const false)
  | _, .const false => ({ st with skips := st.skips + 1 }, .const false)
  | .const true, w => ({ st with skips := st.skips + 1 }, w)
  | w, .const true => ({ st with skips := st.skips + 1 }, w)
  | u, v =>
    let idx := st.emitted.len
    ({ emitted := .snoc st.emitted (.and u v), map := st.map, skips := st.skips }, .gate idx)

def simpOr {n : Nat} (st : SubstState n) (u v : Wire n) : SubstState n × Wire n :=
  match u, v with
  | .const true, _ => ({ st with skips := st.skips + 1 }, .const true)
  | _, .const true => ({ st with skips := st.skips + 1 }, .const true)
  | .const false, w => ({ st with skips := st.skips + 1 }, w)
  | w, .const false => ({ st with skips := st.skips + 1 }, w)
  | u, v =>
    let idx := st.emitted.len
    ({ emitted := .snoc st.emitted (.or u v), map := st.map, skips := st.skips }, .gate idx)

def compileSubst {n : Nat} (gs : GateSeq n) (kNot : Nat) (c : Bool) : SubstState n :=
  match gs with
  | .nil => { emitted := .nil, map := fun _ => .const false, skips := 0 }
  | .snoc prev g =>
    let st := compileSubst prev kNot c
    let (st', res) :=
      if prev.len = kNot then
        ({ st with skips := st.skips + (if g.isBin then 1 else 0) }, .const c)
      else
        match g with
        | .and a b => simpAnd st (mapWire st.map a) (mapWire st.map b)
        | .or a b => simpOr st (mapWire st.map a) (mapWire st.map b)
        | .not _ => (st, .const c)
    { emitted := st'.emitted,
      map := fun idx => if idx = prev.len then res else st.map idx,
      skips := st'.skips }

theorem simpAnd_spec {n : Nat} (st : SubstState n) (u v : Wire n)
    (hwf : st.emitted.WF) (h0 : st.emitted.negCount = 0)
    (hu : u.wf st.emitted.len) (hv : v.wf st.emitted.len) :
    let p := simpAnd st u v
    p.1.emitted.WF ∧ p.1.emitted.negCount = 0 ∧
    st.emitted.len ≤ p.1.emitted.len ∧ p.2.wf p.1.emitted.len ∧
    p.1.emitted.binSize + p.1.skips = st.emitted.binSize + st.skips + 1 ∧
    st.skips ≤ p.1.skips ∧
    (∀ x idx, idx < st.emitted.len → evalSeq p.1.emitted x idx = evalSeq st.emitted x idx) ∧
    (∀ x, evalWire (evalSeq p.1.emitted x) x p.2 =
          (evalWire (evalSeq st.emitted x) x u && evalWire (evalSeq st.emitted x) x v)) := by
  cases u with
  | const bu =>
    cases bu
    · dsimp only [simpAnd]
      refine ⟨hwf, h0, Nat.le_refl _, trivial, by omega, by omega,
              fun _ _ _ => rfl, fun _ => by simp [evalWire]⟩
    · cases v with
      | const bv =>
        cases bv <;> dsimp only [simpAnd]
        · refine ⟨hwf, h0, Nat.le_refl _, trivial, by omega, by omega,
                  fun _ _ _ => rfl, fun _ => by simp [evalWire]⟩
        · refine ⟨hwf, h0, Nat.le_refl _, trivial, by omega, by omega,
                  fun _ _ _ => rfl, fun _ => by simp [evalWire]⟩
      | var j =>
        dsimp only [simpAnd]
        refine ⟨hwf, h0, Nat.le_refl _, trivial, by omega, by omega,
                fun _ _ _ => rfl, fun _ => by simp [evalWire]⟩
      | gate j =>
        dsimp only [simpAnd]
        refine ⟨hwf, h0, Nat.le_refl _, hv, by omega, by omega,
                fun _ _ _ => rfl, fun _ => by simp [evalWire]⟩
  | var iu =>
    cases v with
    | const bv =>
      cases bv <;> dsimp only [simpAnd]
      · refine ⟨hwf, h0, Nat.le_refl _, trivial, by omega, by omega,
                fun _ _ _ => rfl, fun _ => by simp [evalWire]⟩
      · refine ⟨hwf, h0, Nat.le_refl _, trivial, by omega, by omega,
                fun _ _ _ => rfl, fun _ => by simp [evalWire]⟩
    | var jv =>
      dsimp only [simpAnd]
      refine ⟨⟨hwf, ⟨hu, hv⟩⟩, by simp [GateSeq.negCount, Gate.isNot, h0],
              by simp [GateSeq.len], by simp [Wire.wf, GateSeq.len],
              by simp [GateSeq.binSize, Gate.isBin]; omega, Nat.le_refl _,
              fun x idx hlt => evalSeq_snoc_lt _ _ x hlt,
              fun x => by simp [evalWire, evalSeq, evalGate]⟩
    | gate jv =>
      dsimp only [simpAnd]
      refine ⟨⟨hwf, ⟨hu, hv⟩⟩, by simp [GateSeq.negCount, Gate.isNot, h0],
              by simp [GateSeq.len], by simp [Wire.wf, GateSeq.len],
              by simp [GateSeq.binSize, Gate.isBin]; omega, Nat.le_refl _,
              fun x idx hlt => evalSeq_snoc_lt _ _ x hlt,
              fun x => by simp [evalWire, evalSeq, evalGate]⟩
  | gate iu =>
    cases v with
    | const bv =>
      cases bv <;> dsimp only [simpAnd]
      · refine ⟨hwf, h0, Nat.le_refl _, trivial, by omega, by omega,
                fun _ _ _ => rfl, fun _ => by simp [evalWire]⟩
      · refine ⟨hwf, h0, Nat.le_refl _, hu, by omega, by omega,
                fun _ _ _ => rfl, fun _ => by simp [evalWire]⟩
    | var jv =>
      dsimp only [simpAnd]
      refine ⟨⟨hwf, ⟨hu, hv⟩⟩, by simp [GateSeq.negCount, Gate.isNot, h0],
              by simp [GateSeq.len], by simp [Wire.wf, GateSeq.len],
              by simp [GateSeq.binSize, Gate.isBin]; omega, Nat.le_refl _,
              fun x idx hlt => evalSeq_snoc_lt _ _ x hlt,
              fun x => by simp [evalWire, evalSeq, evalGate]⟩
    | gate jv =>
      dsimp only [simpAnd]
      refine ⟨⟨hwf, ⟨hu, hv⟩⟩, by simp [GateSeq.negCount, Gate.isNot, h0],
              by simp [GateSeq.len], by simp [Wire.wf, GateSeq.len],
              by simp [GateSeq.binSize, Gate.isBin]; omega, Nat.le_refl _,
              fun x idx hlt => evalSeq_snoc_lt _ _ x hlt,
              fun x => by simp [evalWire, evalSeq, evalGate]⟩

theorem simpOr_spec {n : Nat} (st : SubstState n) (u v : Wire n)
    (hwf : st.emitted.WF) (h0 : st.emitted.negCount = 0)
    (hu : u.wf st.emitted.len) (hv : v.wf st.emitted.len) :
    let p := simpOr st u v
    p.1.emitted.WF ∧ p.1.emitted.negCount = 0 ∧
    st.emitted.len ≤ p.1.emitted.len ∧ p.2.wf p.1.emitted.len ∧
    p.1.emitted.binSize + p.1.skips = st.emitted.binSize + st.skips + 1 ∧
    st.skips ≤ p.1.skips ∧
    (∀ x idx, idx < st.emitted.len → evalSeq p.1.emitted x idx = evalSeq st.emitted x idx) ∧
    (∀ x, evalWire (evalSeq p.1.emitted x) x p.2 =
          (evalWire (evalSeq st.emitted x) x u || evalWire (evalSeq st.emitted x) x v)) := by
  cases u with
  | const bu =>
    cases bu
    · cases v with
      | const bv =>
        cases bv <;> dsimp only [simpOr]
        · refine ⟨hwf, h0, Nat.le_refl _, trivial, by omega, by omega,
                  fun _ _ _ => rfl, fun _ => by simp [evalWire]⟩
        · refine ⟨hwf, h0, Nat.le_refl _, trivial, by omega, by omega,
                  fun _ _ _ => rfl, fun _ => by simp [evalWire]⟩
      | var j =>
        dsimp only [simpOr]
        refine ⟨hwf, h0, Nat.le_refl _, trivial, by omega, by omega,
                fun _ _ _ => rfl, fun _ => by simp [evalWire]⟩
      | gate j =>
        dsimp only [simpOr]
        refine ⟨hwf, h0, Nat.le_refl _, hv, by omega, by omega,
                fun _ _ _ => rfl, fun _ => by simp [evalWire]⟩
    · dsimp only [simpOr]
      refine ⟨hwf, h0, Nat.le_refl _, trivial, by omega, by omega,
              fun _ _ _ => rfl, fun _ => by simp [evalWire]⟩
  | var iu =>
    cases v with
    | const bv =>
      cases bv <;> dsimp only [simpOr]
      · refine ⟨hwf, h0, Nat.le_refl _, trivial, by omega, by omega,
                fun _ _ _ => rfl, fun _ => by simp [evalWire]⟩
      · refine ⟨hwf, h0, Nat.le_refl _, trivial, by omega, by omega,
                fun _ _ _ => rfl, fun _ => by simp [evalWire]⟩
    | var jv =>
      dsimp only [simpOr]
      refine ⟨⟨hwf, ⟨hu, hv⟩⟩, by simp [GateSeq.negCount, Gate.isNot, h0],
              by simp [GateSeq.len], by simp [Wire.wf, GateSeq.len],
              by simp [GateSeq.binSize, Gate.isBin]; omega, Nat.le_refl _,
              fun x idx hlt => evalSeq_snoc_lt _ _ x hlt,
              fun x => by simp [evalWire, evalSeq, evalGate]⟩
    | gate jv =>
      dsimp only [simpOr]
      refine ⟨⟨hwf, ⟨hu, hv⟩⟩, by simp [GateSeq.negCount, Gate.isNot, h0],
              by simp [GateSeq.len], by simp [Wire.wf, GateSeq.len],
              by simp [GateSeq.binSize, Gate.isBin]; omega, Nat.le_refl _,
              fun x idx hlt => evalSeq_snoc_lt _ _ x hlt,
              fun x => by simp [evalWire, evalSeq, evalGate]⟩
  | gate iu =>
    cases v with
    | const bv =>
      cases bv <;> dsimp only [simpOr]
      · refine ⟨hwf, h0, Nat.le_refl _, hu, by omega, by omega,
                fun _ _ _ => rfl, fun _ => by simp [evalWire]⟩
      · refine ⟨hwf, h0, Nat.le_refl _, trivial, by omega, by omega,
                fun _ _ _ => rfl, fun _ => by simp [evalWire]⟩
    | var jv =>
      dsimp only [simpOr]
      refine ⟨⟨hwf, ⟨hu, hv⟩⟩, by simp [GateSeq.negCount, Gate.isNot, h0],
              by simp [GateSeq.len], by simp [Wire.wf, GateSeq.len],
              by simp [GateSeq.binSize, Gate.isBin]; omega, Nat.le_refl _,
              fun x idx hlt => evalSeq_snoc_lt _ _ x hlt,
              fun x => by simp [evalWire, evalSeq, evalGate]⟩
    | gate jv =>
      dsimp only [simpOr]
      refine ⟨⟨hwf, ⟨hu, hv⟩⟩, by simp [GateSeq.negCount, Gate.isNot, h0],
              by simp [GateSeq.len], by simp [Wire.wf, GateSeq.len],
              by simp [GateSeq.binSize, Gate.isBin]; omega, Nat.le_refl _,
              fun x idx hlt => evalSeq_snoc_lt _ _ x hlt,
              fun x => by simp [evalWire, evalSeq, evalGate]⟩

theorem simpAnd_skips_of_const {n : Nat} (st : SubstState n) {u v : Wire n} {b : Bool}
    (h : u = .const b ∨ v = .const b) :
    (simpAnd st u v).1.skips = st.skips + 1 := by
  rcases h with rfl | rfl
  · cases b
    · rfl
    · cases v with
      | const bv => cases bv <;> rfl
      | var _ => rfl
      | gate _ => rfl
  · cases u with
    | const bu => cases bu <;> (cases b <;> rfl)
    | var _ => cases b <;> rfl
    | gate _ => cases b <;> rfl

theorem simpAnd_res_false {n : Nat} (st : SubstState n) {u v : Wire n}
    (h : u = .const false ∨ v = .const false) :
    (simpAnd st u v).2 = .const false := by
  rcases h with rfl | rfl
  · rfl
  · cases u with
    | const bu => cases bu <;> rfl
    | var _ => rfl
    | gate _ => rfl

theorem simpOr_skips_of_const {n : Nat} (st : SubstState n) {u v : Wire n} {b : Bool}
    (h : u = .const b ∨ v = .const b) :
    (simpOr st u v).1.skips = st.skips + 1 := by
  rcases h with rfl | rfl
  · cases b
    · cases v with
      | const bv => cases bv <;> rfl
      | var _ => rfl
      | gate _ => rfl
    · rfl
  · cases u with
    | const bu => cases bu <;> (cases b <;> rfl)
    | var _ => cases b <;> rfl
    | gate _ => cases b <;> rfl

theorem simpOr_res_true {n : Nat} (st : SubstState n) {u v : Wire n}
    (h : u = .const true ∨ v = .const true) :
    (simpOr st u v).2 = .const true := by
  rcases h with rfl | rfl
  · rfl
  · cases u with
    | const bu => cases bu <;> rfl
    | var _ => rfl
    | gate _ => rfl

theorem compileSubst_spec {n : Nat} (gs : GateSeq n) (hwf : gs.WF)
    {kNot : Nat} (honly : gs.onlyNotAt kNot) (c : Bool) :
    let st := compileSubst gs kNot c
    st.emitted.WF ∧ st.emitted.negCount = 0 ∧
    st.emitted.binSize + st.skips = gs.binSize ∧
    (∀ idx < gs.len, (st.map idx).wf st.emitted.len) ∧
    (∀ idx < gs.len, ∀ x, evalWire (evalSeq st.emitted x) x (st.map idx) =
                          evalSeqSubst gs kNot c x idx) := by
  induction gs with
  | nil =>
    refine ⟨trivial, rfl, rfl, fun _ h => by simp [GateSeq.len] at h,
            fun _ h => by simp [GateSeq.len] at h⟩
  | snoc prev g ih =>
    rcases hwf with ⟨hpwf, hgwf⟩
    rcases honly with ⟨hponly, hgbin⟩
    rcases ih hpwf hponly with ⟨hewf, he0, hbin, hmwf, hmev⟩
    let st := compileSubst prev kNot c
    have hmap_wf : ∀ w : Wire n, w.wf prev.len → (mapWire st.map w).wf st.emitted.len := by
      intro w hw
      cases w with
      | const _ => trivial
      | var _ => trivial
      | gate idx => exact hmwf idx hw
    have hmap_ev : ∀ w : Wire n, w.wf prev.len → ∀ x,
        evalWire (evalSeq st.emitted x) x (mapWire st.map w) =
        evalWire (evalSeqSubst prev kNot c x) x w := by
      intro w hw x
      cases w with
      | const _ => rfl
      | var _ => rfl
      | gate idx => exact hmev idx hw x
    by_cases hk : prev.len = kNot
    · simp only [compileSubst, hk, ↓reduceIte]
      refine ⟨hewf, he0, ?_, ?_, ?_⟩
      · simp only [GateSeq.binSize]; omega
      · intro idx hlt
        simp only [GateSeq.len] at hlt
        by_cases h : idx = kNot
        · rw [ite_eq_left h]; trivial
        · rw [ite_eq_right h]; exact hmwf idx (by omega)
      · intro idx hlt x
        simp only [GateSeq.len] at hlt
        by_cases h : idx = kNot
        · rw [ite_eq_left h]; simp only [evalWire, evalSeqSubst, show idx = prev.len by omega, hk, ↓reduceIte]
        · rw [ite_eq_right h]; simp only [evalSeqSubst, show idx ≠ prev.len by omega, ↓reduceIte]; exact hmev idx (by omega) x
    · have hb := hgbin hk
      cases g with
      | not _ => simp [Gate.isBin] at hb
      | and a b =>
        rcases simpAnd_spec (compileSubst prev kNot c)
          (mapWire (compileSubst prev kNot c).map a) (mapWire (compileSubst prev kNot c).map b)
          hewf he0 (hmap_wf a hgwf.1) (hmap_wf b hgwf.2) with
          ⟨h1, h2, hlen, hreswf, hbins, _, hpres, hresev⟩
        simp only [compileSubst, hk, ↓reduceIte]
        refine ⟨h1, h2, by simp only [GateSeq.binSize, Gate.isBin, ↓reduceIte]; omega, ?_, ?_⟩
        · intro idx hlt
          simp only [GateSeq.len] at hlt
          by_cases h : idx = prev.len
          · rw [ite_eq_left h]; exact hreswf
          · rw [ite_eq_right h]; exact Wire.wf_mono (hmwf idx (by omega)) hlen
        · intro idx hlt x
          simp only [GateSeq.len] at hlt
          by_cases h : idx = prev.len
          · rw [ite_eq_left h, hresev x, hmap_ev a hgwf.1 x, hmap_ev b hgwf.2 x]
            simp only [evalSeqSubst, h, hk, ↓reduceIte, evalGate]
          · rw [ite_eq_right h]
            simp only [evalSeqSubst, h, ↓reduceIte]
            have hwi : ((compileSubst prev kNot c).map idx).wf (compileSubst prev kNot c).emitted.len :=
              hmwf idx (by omega)
            have heqv : evalWire (evalSeq (simpAnd (compileSubst prev kNot c)
                          (mapWire (compileSubst prev kNot c).map a)
                          (mapWire (compileSubst prev kNot c).map b)).1.emitted x) x ((compileSubst prev kNot c).map idx) =
                        evalWire (evalSeq (compileSubst prev kNot c).emitted x) x ((compileSubst prev kNot c).map idx) := by
              cases hw : (compileSubst prev kNot c).map idx with
              | const _ => rfl
              | var _ => rfl
              | gate j =>
                rw [hw] at hwi
                exact hpres x j hwi
            rw [heqv, hmev idx (by omega) x]
      | or a b =>
        rcases simpOr_spec (compileSubst prev kNot c)
          (mapWire (compileSubst prev kNot c).map a) (mapWire (compileSubst prev kNot c).map b)
          hewf he0 (hmap_wf a hgwf.1) (hmap_wf b hgwf.2) with
          ⟨h1, h2, hlen, hreswf, hbins, _, hpres, hresev⟩
        simp only [compileSubst, hk, ↓reduceIte]
        refine ⟨h1, h2, by simp only [GateSeq.binSize, Gate.isBin, ↓reduceIte]; omega, ?_, ?_⟩
        · intro idx hlt
          simp only [GateSeq.len] at hlt
          by_cases h : idx = prev.len
          · rw [ite_eq_left h]; exact hreswf
          · rw [ite_eq_right h]; exact Wire.wf_mono (hmwf idx (by omega)) hlen
        · intro idx hlt x
          simp only [GateSeq.len] at hlt
          by_cases h : idx = prev.len
          · rw [ite_eq_left h, hresev x, hmap_ev a hgwf.1 x, hmap_ev b hgwf.2 x]
            simp only [evalSeqSubst, h, hk, ↓reduceIte, evalGate]
          · rw [ite_eq_right h]
            simp only [evalSeqSubst, h, ↓reduceIte]
            have hwi : ((compileSubst prev kNot c).map idx).wf (compileSubst prev kNot c).emitted.len :=
              hmwf idx (by omega)
            have heqv : evalWire (evalSeq (simpOr (compileSubst prev kNot c)
                          (mapWire (compileSubst prev kNot c).map a)
                          (mapWire (compileSubst prev kNot c).map b)).1.emitted x) x ((compileSubst prev kNot c).map idx) =
                        evalWire (evalSeq (compileSubst prev kNot c).emitted x) x ((compileSubst prev kNot c).map idx) := by
              cases hw : (compileSubst prev kNot c).map idx with
              | const _ => rfl
              | var _ => rfl
              | gate j =>
                rw [hw] at hwi
                exact hpres x j hwi
            rw [heqv, hmev idx (by omega) x]

theorem compileSubst_map_kNot {n : Nat} (gs : GateSeq n) {kNot : Nat} (hk : kNot < gs.len) (c : Bool) :
    (compileSubst gs kNot c).map kNot = .const c := by
  induction gs with
  | nil => simp [GateSeq.len] at hk
  | snoc prev g ih =>
    simp only [GateSeq.len] at hk
    by_cases h : kNot = prev.len
    · subst h
      simp only [compileSubst, ↓reduceIte]
    · simp only [compileSubst, show prev.len ≠ kNot by omega, ↓reduceIte, h]
      exact ih (by omega)

theorem compileSubst_map_snoc_lt {n : Nat} (prev : GateSeq n) (g : Gate n)
    (kNot : Nat) (c : Bool) {idx : Nat} (hlt : idx < prev.len) :
    (compileSubst (.snoc prev g) kNot c).map idx = (compileSubst prev kNot c).map idx := by
  simp only [compileSubst, show idx ≠ prev.len by omega, ↓reduceIte]

theorem simpAnd_skips_mono {n : Nat} (st : SubstState n) (u v : Wire n) :
    st.skips ≤ (simpAnd st u v).1.skips := by
  cases u with
  | const bu =>
    cases bu
    · simp [simpAnd]
    · cases v with
      | const bv => cases bv <;> simp [simpAnd]
      | var _ => simp [simpAnd]
      | gate _ => simp [simpAnd]
  | var _ =>
    cases v with
    | const bv => cases bv <;> simp [simpAnd]
    | var _ => simp [simpAnd]
    | gate _ => simp [simpAnd]
  | gate _ =>
    cases v with
    | const bv => cases bv <;> simp [simpAnd]
    | var _ => simp [simpAnd]
    | gate _ => simp [simpAnd]

theorem simpOr_skips_mono {n : Nat} (st : SubstState n) (u v : Wire n) :
    st.skips ≤ (simpOr st u v).1.skips := by
  cases u with
  | const bu =>
    cases bu
    · cases v with
      | const bv => cases bv <;> simp [simpOr]
      | var _ => simp [simpOr]
      | gate _ => simp [simpOr]
    · simp [simpOr]
  | var _ =>
    cases v with
    | const bv => cases bv <;> simp [simpOr]
    | var _ => simp [simpOr]
    | gate _ => simp [simpOr]
  | gate _ =>
    cases v with
    | const bv => cases bv <;> simp [simpOr]
    | var _ => simp [simpOr]
    | gate _ => simp [simpOr]

theorem compileSubst_skips_mono_snoc {n : Nat} (prev : GateSeq n) (g : Gate n)
    (kNot : Nat) (c : Bool) :
    (compileSubst prev kNot c).skips ≤ (compileSubst (.snoc prev g) kNot c).skips := by
  simp only [compileSubst]
  by_cases h : prev.len = kNot
  · simp only [h, ↓reduceIte]; omega
  · simp only [h, ↓reduceIte]
    cases g with
    | and a b => exact simpAnd_skips_mono _ _ _
    | or a b => exact simpOr_skips_mono _ _ _
    | not _ => exact Nat.le_refl _

theorem compileSubst_skips_ge_usesCount {n : Nat} (gs : GateSeq n) (hwf : gs.WF)
    {kNot : Nat} (honly : gs.onlyNotAt kNot) (c : Bool) :
    gs.usesCount kNot ≤ (compileSubst gs kNot c).skips := by
  induction gs with
  | nil => exact Nat.le_refl 0
  | snoc prev g ih =>
    rcases hwf with ⟨hpwf, hgwf⟩
    rcases honly with ⟨hponly, hgbin⟩
    have ihp := ih hpwf hponly
    simp only [GateSeq.usesCount]
    by_cases hcond : prev.len ≠ kNot ∧ g.usesGate kNot = true
    · rw [ite_eq_left hcond]
      have hb := hgbin hcond.1
      have huse := hcond.2
      simp only [compileSubst, hcond.1, ↓reduceIte]
      cases g with
      | not _ => simp [Gate.isBin] at hb
      | and a b =>
        simp only [Gate.usesGate, decide_eq_true_eq] at huse
        have hconst : mapWire (compileSubst prev kNot c).map a = .const c ∨
                      mapWire (compileSubst prev kNot c).map b = .const c := by
          rcases huse with rfl | rfl
          · left; exact compileSubst_map_kNot prev hgwf.1 c
          · right; exact compileSubst_map_kNot prev hgwf.2 c
        rw [simpAnd_skips_of_const _ hconst]; omega
      | or a b =>
        simp only [Gate.usesGate, decide_eq_true_eq] at huse
        have hconst : mapWire (compileSubst prev kNot c).map a = .const c ∨
                      mapWire (compileSubst prev kNot c).map b = .const c := by
          rcases huse with rfl | rfl
          · left; exact compileSubst_map_kNot prev hgwf.1 c
          · right; exact compileSubst_map_kNot prev hgwf.2 c
        rw [simpOr_skips_of_const _ hconst]; omega
    · rw [ite_eq_right hcond, Nat.add_zero]
      exact Nat.le_trans ihp (compileSubst_skips_mono_snoc prev g kNot c)

/-- Cascade skip bound for two-gate elimination (`j1` uses `kNot` and produces a constant `c`,
    and some `j2 > j1` uses `j1`, forcing at least 2 skipped binary gates). -/
theorem compileSubst_skips_ge_two_cascade {n : Nat} (gs : GateSeq n) (hwf : gs.WF)
    {kNot j1 : Nat} {g1 : Gate n} (honly : gs.onlyNotAt kNot)
    (hj1k : j1 ≠ kNot) (hget1 : gs.getGate j1 = some g1) (huse1 : g1.usesGate kNot = true)
    (huses_j1 : 1 ≤ gs.usesCount j1)
    {c : Bool} (hkind : (g1.isBin = true) ∧ ((c = true ∧ ∃ a b, g1 = .or a b) ∨
                                              (c = false ∧ ∃ a b, g1 = .and a b))) :
    2 ≤ (compileSubst gs kNot c).skips := by
  -- Helper: once j1 < gs.len, map j1 = .const c
  have hmap_j1 : ∀ (p : GateSeq n), p.WF → p.getGate j1 = some g1 →
      (compileSubst p kNot c).map j1 = .const c := by
    intro p hpwf hpg
    induction p with
    | nil => simp [GateSeq.getGate] at hpg
    | snoc prev g ih =>
      rcases hpwf with ⟨hprevwf, hgwf⟩
      by_cases h : j1 = prev.len
      · subst h
        simp only [GateSeq.getGate, ↓reduceIte, Option.some.injEq] at hpg
        subst hpg
        simp only [compileSubst, hj1k, ↓reduceIte]
        rcases hkind.2 with ⟨rfl, a, b, rfl⟩ | ⟨rfl, a, b, rfl⟩
        · simp only [Gate.usesGate, decide_eq_true_eq] at huse1
          have hc : mapWire (compileSubst prev kNot true).map a = .const true ∨
                    mapWire (compileSubst prev kNot true).map b = .const true := by
            rcases huse1 with rfl | rfl
            · left; exact compileSubst_map_kNot prev hgwf.1 true
            · right; exact compileSubst_map_kNot prev hgwf.2 true
          exact simpOr_res_true _ hc
        · simp only [Gate.usesGate, decide_eq_true_eq] at huse1
          have hc : mapWire (compileSubst prev kNot false).map a = .const false ∨
                    mapWire (compileSubst prev kNot false).map b = .const false := by
            rcases huse1 with rfl | rfl
            · left; exact compileSubst_map_kNot prev hgwf.1 false
            · right; exact compileSubst_map_kNot prev hgwf.2 false
          exact simpAnd_res_false _ hc
      · simp only [GateSeq.getGate, h, ↓reduceIte] at hpg
        have hlt := prev.getGate_lt hpg
        rw [compileSubst_map_snoc_lt prev g kNot c hlt]
        exact ih hprevwf hpg
  -- Now prove by induction on gs: skips ≥ (if j1 < gs.len then 1 else 0) + gs.usesCount j1
  suffices ∀ (p : GateSeq n), p.WF → p.onlyNotAt kNot →
      (p.getGate j1 = some g1 → 1 + p.usesCount j1 ≤ (compileSubst p kNot c).skips) by
    have := this gs hwf honly hget1; omega
  intro p hpwf hponly
  induction p with
  | nil => intro h; simp [GateSeq.getGate] at h
  | snoc prev g ih =>
    intro hpg
    rcases hpwf with ⟨hprevwf, hgwf⟩
    rcases hponly with ⟨hprevonly, hgbin⟩
    by_cases hj : j1 = prev.len
    · subst hj
      simp only [GateSeq.getGate, ↓reduceIte, Option.some.injEq] at hpg
      subst hpg
      -- All earlier gates have index < j1, so usesCount j1 in prev is 0 (by prev.WF)!
      have hprev_u0 : prev.usesCount prev.len = 0 := by
        suffices ∀ (q : GateSeq n), q.WF → ∀ m, q.len ≤ m → q.usesCount m = 0 from
          this prev hprevwf prev.len (Nat.le_refl _)
        intro q hqwf
        induction q with
        | nil => intro _ _; rfl
        | snoc q' g' ihq =>
          intro m hle
          rcases hqwf with ⟨hq'wf, hg'wf⟩
          simp only [GateSeq.len] at hle
          have ih0 := ihq hq'wf m (by omega)
          have hnu : g'.usesGate m = false := by
            cases g' with
            | and a b =>
              simp only [Gate.usesGate, decide_eq_false_iff_not]
              rintro (rfl | rfl)
              · exact absurd hg'wf.1 (by simp [Wire.wf]; omega)
              · exact absurd hg'wf.2 (by simp [Wire.wf]; omega)
            | or a b =>
              simp only [Gate.usesGate, decide_eq_false_iff_not]
              rintro (rfl | rfl)
              · exact absurd hg'wf.1 (by simp [Wire.wf]; omega)
              · exact absurd hg'wf.2 (by simp [Wire.wf]; omega)
            | not a =>
              simp only [Gate.usesGate, decide_eq_false_iff_not]
              rintro rfl
              have : m < q'.len := hg'wf; omega
          rw [GateSeq.usesCount, ih0, hnu]; simp
      simp only [GateSeq.usesCount, hprev_u0, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
                 Nat.add_zero]
      simp only [compileSubst, hj1k, ↓reduceIte]
      rcases hkind.2 with ⟨rfl, a, b, rfl⟩ | ⟨rfl, a, b, rfl⟩
      · simp only [Gate.usesGate, decide_eq_true_eq] at huse1
        have hc : mapWire (compileSubst prev kNot true).map a = .const true ∨
                  mapWire (compileSubst prev kNot true).map b = .const true := by
          rcases huse1 with rfl | rfl
          · left; exact compileSubst_map_kNot prev hgwf.1 true
          · right; exact compileSubst_map_kNot prev hgwf.2 true
        rw [simpOr_skips_of_const _ hc]; omega
      · simp only [Gate.usesGate, decide_eq_true_eq] at huse1
        have hc : mapWire (compileSubst prev kNot false).map a = .const false ∨
                  mapWire (compileSubst prev kNot false).map b = .const false := by
          rcases huse1 with rfl | rfl
          · left; exact compileSubst_map_kNot prev hgwf.1 false
          · right; exact compileSubst_map_kNot prev hgwf.2 false
        rw [simpAnd_skips_of_const _ hc]; omega
    · simp only [GateSeq.getGate, hj, ↓reduceIte] at hpg
      have ihp := ih hprevwf hprevonly hpg
      simp only [GateSeq.usesCount]
      by_cases huse_cur : prev.len ≠ j1 ∧ g.usesGate j1 = true
      · rw [ite_eq_left huse_cur]
        have hlt_j1 := prev.getGate_lt hpg
        have hne_k : prev.len ≠ kNot := by
          -- kNot < j1 (since g1 uses kNot) and j1 < prev.len!
          have hk_lt_j1 : kNot < j1 := by
            have hg1wf := prev.getGate_wf hprevwf hpg
            cases g1 with
            | and a b =>
              simp only [Gate.usesGate, decide_eq_true_eq] at huse1
              rcases huse1 with rfl | rfl
              · exact hg1wf.1
              · exact hg1wf.2
            | or a b =>
              simp only [Gate.usesGate, decide_eq_true_eq] at huse1
              rcases huse1 with rfl | rfl
              · exact hg1wf.1
              · exact hg1wf.2
            | not a =>
              simp only [Gate.usesGate, decide_eq_true_eq] at huse1
              subst huse1; exact hg1wf
          omega
        have hb := hgbin hne_k
        have hmj1 := hmap_j1 prev hprevwf hpg
        simp only [compileSubst, hne_k, ↓reduceIte]
        have huse2 := huse_cur.2
        cases g with
        | not _ => simp [Gate.isBin] at hb
        | and a b =>
          simp only [Gate.usesGate, decide_eq_true_eq] at huse2
          have hc : mapWire (compileSubst prev kNot c).map a = .const c ∨
                    mapWire (compileSubst prev kNot c).map b = .const c := by
            rcases huse2 with rfl | rfl
            · left; exact hmj1
            · right; exact hmj1
          rw [simpAnd_skips_of_const _ hc]; omega
        | or a b =>
          simp only [Gate.usesGate, decide_eq_true_eq] at huse2
          have hc : mapWire (compileSubst prev kNot c).map a = .const c ∨
                    mapWire (compileSubst prev kNot c).map b = .const c := by
            rcases huse2 with rfl | rfl
            · left; exact hmj1
            · right; exact hmj1
          rw [simpOr_skips_of_const _ hc]; omega
      · rw [ite_eq_right huse_cur, Nat.add_zero]
        exact Nat.le_trans ihp (compileSubst_skips_mono_snoc prev g kNot c)

/-! ### Circuits, Pair Circuits, and Complexity Definitions -/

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

/-- Convert any `Formula n` into a `GateSeq n` appended onto `base`. -/
def formulaToSeq {n : Nat} (base : GateSeq n) : Formula n → GateSeq n × Wire n
  | .const b => (base, .const b)
  | .var i => (base, .var i)
  | .and l r =>
    let (g1, w1) := formulaToSeq base l
    let (g2, w2) := formulaToSeq g1 r
    (.snoc g2 (.and w1 w2), .gate g2.len)
  | .or l r =>
    let (g1, w1) := formulaToSeq base l
    let (g2, w2) := formulaToSeq g1 r
    (.snoc g2 (.or w1 w2), .gate g2.len)
  | .not g =>
    let (g1, w1) := formulaToSeq base g
    (.snoc g1 (.not w1), .gate g1.len)

theorem formulaToSeq_spec {n : Nat} (base : GateSeq n) (hwf : base.WF) (F : Formula n) :
    let p := formulaToSeq base F
    p.1.WF ∧ base.len ≤ p.1.len ∧ p.2.wf p.1.len ∧
    p.1.negCount = base.negCount + F.negCount ∧
    (∀ x idx, idx < base.len → evalSeq p.1 x idx = evalSeq base x idx) ∧
    (∀ x, evalWire (evalSeq p.1 x) x p.2 = F.eval x) := by
  induction F generalizing base with
  | const b =>
    exact ⟨hwf, Nat.le_refl _, trivial, rfl, fun _ _ _ => rfl, fun _ => rfl⟩
  | var i =>
    exact ⟨hwf, Nat.le_refl _, trivial, rfl, fun _ _ _ => rfl, fun _ => rfl⟩
  | and l r ihl ihr =>
    rcases ihl base hwf with ⟨hwf1, hlen1, hw1, hneg1, hpres1, hev1⟩
    rcases ihr (formulaToSeq base l).1 hwf1 with ⟨hwf2, hlen2, hw2, hneg2, hpres2, hev2⟩
    have hw1' : (formulaToSeq base l).2.wf (formulaToSeq (formulaToSeq base l).1 r).1.len :=
      Wire.wf_mono hw1 hlen2
    have hev1' : ∀ x, evalWire (evalSeq (formulaToSeq (formulaToSeq base l).1 r).1 x) x (formulaToSeq base l).2 = l.eval x := by
      intro x
      rw [← hev1 x]
      cases h : (formulaToSeq base l).2 with
      | const _ => rfl
      | var _ => rfl
      | gate idx => rw [h] at hw1; exact hpres2 x idx hw1
    simp only [formulaToSeq]
    refine ⟨⟨hwf2, ⟨hw1', hw2⟩⟩, by simp [GateSeq.len]; omega, by simp [Wire.wf, GateSeq.len],
            by simp [GateSeq.negCount, Gate.isNot, Formula.negCount]; omega, ?_, ?_⟩
    · intro x idx hlt
      rw [evalSeq_snoc_lt _ _ x (Nat.lt_of_lt_of_le hlt (Nat.le_trans hlen1 hlen2)),
          hpres2 x idx (Nat.lt_of_lt_of_le hlt hlen1), hpres1 x idx hlt]
    · intro x
      have hgate : evalSeq (.snoc (formulaToSeq (formulaToSeq base l).1 r).1
          (.and (formulaToSeq base l).2 (formulaToSeq (formulaToSeq base l).1 r).2)) x
          (formulaToSeq (formulaToSeq base l).1 r).1.len =
          evalGate (evalSeq (formulaToSeq (formulaToSeq base l).1 r).1 x) x
          (.and (formulaToSeq base l).2 (formulaToSeq (formulaToSeq base l).1 r).2) := by
        simp [evalSeq]
      rw [evalWire, hgate, evalGate, hev1' x, hev2 x]; rfl
  | or l r ihl ihr =>
    rcases ihl base hwf with ⟨hwf1, hlen1, hw1, hneg1, hpres1, hev1⟩
    rcases ihr (formulaToSeq base l).1 hwf1 with ⟨hwf2, hlen2, hw2, hneg2, hpres2, hev2⟩
    have hw1' : (formulaToSeq base l).2.wf (formulaToSeq (formulaToSeq base l).1 r).1.len :=
      Wire.wf_mono hw1 hlen2
    have hev1' : ∀ x, evalWire (evalSeq (formulaToSeq (formulaToSeq base l).1 r).1 x) x (formulaToSeq base l).2 = l.eval x := by
      intro x
      rw [← hev1 x]
      cases h : (formulaToSeq base l).2 with
      | const _ => rfl
      | var _ => rfl
      | gate idx => rw [h] at hw1; exact hpres2 x idx hw1
    simp only [formulaToSeq]
    refine ⟨⟨hwf2, ⟨hw1', hw2⟩⟩, by simp [GateSeq.len]; omega, by simp [Wire.wf, GateSeq.len],
            by simp [GateSeq.negCount, Gate.isNot, Formula.negCount]; omega, ?_, ?_⟩
    · intro x idx hlt
      rw [evalSeq_snoc_lt _ _ x (Nat.lt_of_lt_of_le hlt (Nat.le_trans hlen1 hlen2)),
          hpres2 x idx (Nat.lt_of_lt_of_le hlt hlen1), hpres1 x idx hlt]
    · intro x
      have hgate : evalSeq (.snoc (formulaToSeq (formulaToSeq base l).1 r).1
          (.or (formulaToSeq base l).2 (formulaToSeq (formulaToSeq base l).1 r).2)) x
          (formulaToSeq (formulaToSeq base l).1 r).1.len =
          evalGate (evalSeq (formulaToSeq (formulaToSeq base l).1 r).1 x) x
          (.or (formulaToSeq base l).2 (formulaToSeq (formulaToSeq base l).1 r).2) := by
        simp [evalSeq]
      rw [evalWire, hgate, evalGate, hev1' x, hev2 x]; rfl
  | not g ih =>
    rcases ih base hwf with ⟨hwf1, hlen1, hw1, hneg1, hpres1, hev1⟩
    simp only [formulaToSeq]
    refine ⟨⟨hwf1, hw1⟩, by simp [GateSeq.len]; omega, by simp [Wire.wf, GateSeq.len],
            by simp [GateSeq.negCount, Gate.isNot, Formula.negCount, hneg1]; omega, ?_, ?_⟩
    · intro x idx hlt
      rw [evalSeq_snoc_lt _ _ x (Nat.lt_of_lt_of_le hlt hlen1), hpres1 x idx hlt]
    · intro x
      have hgate : evalSeq (.snoc (formulaToSeq base g).1 (.not (formulaToSeq base g).2)) x
          (formulaToSeq base g).1.len =
          evalGate (evalSeq (formulaToSeq base g).1 x) x (.not (formulaToSeq base g).2) := by
        simp [evalSeq]
      rw [evalWire, hgate, evalGate, hev1 x]; rfl

theorem exists_mono_circuit {n : Nat} {g : Vert n → Bool} (hg : IsMonotone g) :
    ∃ C : Circuit n, C.eval = g ∧ C.negCount = 0 := by
  rcases exists_mono_formula hg with ⟨F, hev, hneg⟩
  rcases formulaToSeq_spec .nil trivial F with ⟨hwf, _, hw, hnc, _, hevc⟩
  refine ⟨⟨(formulaToSeq .nil F).1, (formulaToSeq .nil F).2, hwf, hw⟩, ?_, ?_⟩
  · funext x; rw [Circuit.eval, hevc x, hev]
  · simp [Circuit.negCount, hnc, GateSeq.negCount, hneg]

theorem exists_mono_pairCircuit {n : Nat} {g1 g2 : Vert n → Bool}
    (hg1 : IsMonotone g1) (hg2 : IsMonotone g2) :
    ∃ C : PairCircuit n, C.eval1 = g1 ∧ C.eval2 = g2 ∧ C.negCount = 0 := by
  rcases exists_mono_formula hg1 with ⟨F1, hev1, hneg1⟩
  rcases exists_mono_formula hg2 with ⟨F2, hev2, hneg2⟩
  rcases formulaToSeq_spec .nil trivial F1 with ⟨hwf1, _, hw1, hnc1, _, hevc1⟩
  rcases formulaToSeq_spec (formulaToSeq .nil F1).1 hwf1 F2 with ⟨hwf2, hlen2, hw2, hnc2, hpres2, hevc2⟩
  refine ⟨⟨(formulaToSeq (formulaToSeq .nil F1).1 F2).1, (formulaToSeq .nil F1).2,
           (formulaToSeq (formulaToSeq .nil F1).1 F2).2, hwf2, Wire.wf_mono hw1 hlen2, hw2⟩, ?_, ?_, ?_⟩
  · funext x
    dsimp only [PairCircuit.eval1]
    rw [← hev1, ← hevc1 x]
    cases h : (formulaToSeq .nil F1).2 with
    | const _ => rfl
    | var _ => rfl
    | gate idx => rw [h] at hw1; exact hpres2 x idx hw1
  · funext x; rw [PairCircuit.eval2, hevc2 x, hev2]
  · rw [PairCircuit.negCount, hnc2, hnc1, GateSeq.negCount, hneg1, hneg2]

section ClassicalCircuitSizes
open Classical

/-- Minimum binary gate count of a monotone DAG circuit computing `g`. -/
noncomputable def monoCircuitSize {n : Nat} (g : Vert n → Bool) : Nat :=
  if h : ∃ s, ∃ C : Circuit n, C.eval = g ∧ C.negCount = 0 ∧ C.binSize = s then
    Classical.choose (exists_min_nat h)
  else 0

theorem monoCircuitSize_le {n : Nat} {g : Vert n → Bool} (C : Circuit n)
    (hev : C.eval = g) (h0 : C.negCount = 0) :
    monoCircuitSize g ≤ C.binSize := by
  have hex : ∃ s, ∃ C' : Circuit n, C'.eval = g ∧ C'.negCount = 0 ∧ C'.binSize = s :=
    ⟨C.binSize, C, hev, h0, rfl⟩
  unfold monoCircuitSize
  rw [dite_eq_left hex]
  exact (Classical.choose_spec (exists_min_nat hex)).2 C.binSize ⟨C, hev, h0, rfl⟩

theorem exists_opt_mono_circuit {n : Nat} {g : Vert n → Bool} (hg : IsMonotone g) :
    ∃ C : Circuit n, C.eval = g ∧ C.negCount = 0 ∧ C.binSize = monoCircuitSize g := by
  rcases exists_mono_circuit hg with ⟨C0, hev0, h0⟩
  have hex : ∃ s, ∃ C' : Circuit n, C'.eval = g ∧ C'.negCount = 0 ∧ C'.binSize = s :=
    ⟨C0.binSize, C0, hev0, h0, rfl⟩
  unfold monoCircuitSize
  rw [dite_eq_left hex]
  exact (Classical.choose_spec (exists_min_nat hex)).1

/-- Minimum binary gate count of a 2-output monotone DAG circuit computing `(g1, g2)`. -/
noncomputable def monoCircuitSizePair {n : Nat} (g1 g2 : Vert n → Bool) : Nat :=
  if h : ∃ s, ∃ C : PairCircuit n, C.eval1 = g1 ∧ C.eval2 = g2 ∧ C.negCount = 0 ∧ C.binSize = s then
    Classical.choose (exists_min_nat h)
  else 0

theorem monoCircuitSizePair_le {n : Nat} {g1 g2 : Vert n → Bool} (C : PairCircuit n)
    (hev1 : C.eval1 = g1) (hev2 : C.eval2 = g2) (h0 : C.negCount = 0) :
    monoCircuitSizePair g1 g2 ≤ C.binSize := by
  have hex : ∃ s, ∃ C' : PairCircuit n,
      C'.eval1 = g1 ∧ C'.eval2 = g2 ∧ C'.negCount = 0 ∧ C'.binSize = s :=
    ⟨C.binSize, C, hev1, hev2, h0, rfl⟩
  unfold monoCircuitSizePair
  rw [dite_eq_left hex]
  exact (Classical.choose_spec (exists_min_nat hex)).2 C.binSize ⟨C, hev1, hev2, h0, rfl⟩

theorem exists_opt_mono_pairCircuit {n : Nat} {g1 g2 : Vert n → Bool}
    (hg1 : IsMonotone g1) (hg2 : IsMonotone g2) :
    ∃ C : PairCircuit n, C.eval1 = g1 ∧ C.eval2 = g2 ∧ C.negCount = 0 ∧
      C.binSize = monoCircuitSizePair g1 g2 := by
  rcases exists_mono_pairCircuit hg1 hg2 with ⟨C0, hev1, hev2, h0⟩
  have hex : ∃ s, ∃ C' : PairCircuit n,
      C'.eval1 = g1 ∧ C'.eval2 = g2 ∧ C'.negCount = 0 ∧ C'.binSize = s :=
    ⟨C0.binSize, C0, hev1, hev2, h0, rfl⟩
  unfold monoCircuitSizePair
  rw [dite_eq_left hex]
  exact (Classical.choose_spec (exists_min_nat hex)).1

/-- Minimum binary gate count `C^(1)(f)` of a DAG circuit computing `f` with at most 1 NOT gate. -/
noncomputable def circuitSizeOneNot {n : Nat} (f : Vert n → Bool) : Nat :=
  if h : ∃ s, ∃ C : Circuit n, C.eval = f ∧ C.negCount ≤ 1 ∧ C.binSize = s then
    Classical.choose (exists_min_nat h)
  else 0

end ClassicalCircuitSizes

theorem circuitSizeOneNot_le {n : Nat} {f : Vert n → Bool} (C : Circuit n)
    (hev : C.eval = f) (hn : C.negCount ≤ 1) :
    circuitSizeOneNot f ≤ C.binSize := by
  have hex : ∃ s, ∃ C' : Circuit n, C'.eval = f ∧ C'.negCount ≤ 1 ∧ C'.binSize = s :=
    ⟨C.binSize, C, hev, hn, rfl⟩
  unfold circuitSizeOneNot
  rw [dite_eq_left hex]
  exact (Classical.choose_spec (exists_min_nat hex)).2 C.binSize ⟨C, hev, hn, rfl⟩

theorem exists_opt_oneNot_circuit {n : Nat} {f : Vert n → Bool} (hf : ChainTight f 1) :
    ∃ C : Circuit n, C.eval = f ∧ C.negCount ≤ 1 ∧ C.binSize = circuitSizeOneNot f := by
  rcases chainTight_upper_bound hf with ⟨F, hev, hneg, _⟩
  rcases formulaToSeq_spec .nil trivial F with ⟨hwf, _, hw, hnc, _, hevc⟩
  let C0 : Circuit n := ⟨(formulaToSeq .nil F).1, (formulaToSeq .nil F).2, hwf, hw⟩
  have hC0ev : C0.eval = f := by funext x; rw [Circuit.eval, hevc x, hev]
  have hC0n : C0.negCount ≤ 1 := by simp [C0, Circuit.negCount, hnc, GateSeq.negCount]; omega
  have hex : ∃ s, ∃ C' : Circuit n, C'.eval = f ∧ C'.negCount ≤ 1 ∧ C'.binSize = s :=
    ⟨C0.binSize, C0, hC0ev, hC0n, rfl⟩
  unfold circuitSizeOneNot
  rw [dite_eq_left hex]
  exact (Classical.choose_spec (exists_min_nat hex)).1

/-! ### Theorem 4 Part 1: Unique Negated Input & Monotone Slices -/

theorem not_isMonotone_of_chainTight_one {n : Nat} {f : Vert n → Bool}
    (hf : ChainTight f 1) : ¬ IsMonotone f := by
  intro hmono
  rcases exists_maxChain n with ⟨C⟩
  have h1 := hf C
  have h0 : ∀ {u v : Vert n} (p : MPath u v), p.drops f = 0 := by
    intro u v p
    induction p with
    | nil _ => rfl
    | @cons a b _ hcov _ ih =>
      simp only [MPath.drops, ih, Nat.add_zero]
      cases hfa : f a
      · rfl
      · have hfb := hmono a b (cover_ble hcov) hfa
        simp [hfb, dropStep]
  rw [h0 C] at h1; omega

/-- **Theorem 4 Part 1 (`one_not_unique_negated_input`)**:
    In every 1-NOT DAG circuit `C` computing a `d(f) = 1` chain-tight function `f`,
    `C.negCount = 1`, the unique NOT gate's input wire computes `δ_1(f)` identically,
    and overriding the NOT gate's output by `true` (resp. `false`) computes `ρ_0(f)` (resp. `ρ_1(f)`). -/
theorem one_not_unique_negated_input {n : Nat} {f : Vert n → Bool}
    (hf : ChainTight f 1) (C : Circuit n) (hev : C.eval = f) (hn : C.negCount ≤ 1) :
    ∃ kNot : Nat, ∃ a : Wire n,
      kNot < C.gates.len ∧ C.gates.getGate kNot = some (.not a) ∧ a.wf kNot ∧
      C.gates.onlyNotAt kNot ∧
      (∀ x, evalWire (evalSeq C.gates x) x a = deltaFn f hf 1 x) ∧
      (∀ x, evalWire (evalSeqSubst C.gates kNot true x) x C.out = rhoFn f hf 0 x) ∧
      (∀ x, evalWire (evalSeqSubst C.gates kNot false x) x C.out = rhoFn f hf 1 x) := by
  have hnc1 : C.gates.negCount = 1 := by
    by_cases h0 : C.gates.negCount = 0
    · exfalso
      have hmono := evalSeq_negCount_zero_mono C.gates h0 C.out
      have hfun : (fun x => evalWire (evalSeq C.gates x) x C.out) = f := hev
      rw [hfun] at hmono
      exact not_isMonotone_of_chainTight_one hf hmono
    · have : C.gates.negCount ≤ 1 := hn
      omega
  rcases C.gates.negCount_one_spec C.wf_gates hnc1 with ⟨kNot, a, hk, hget, hawf, honly⟩
  let G : Vert n → Bool := fun x => evalWire (evalSeq C.gates x) x a
  let M : Vert n → Bool → Bool := fun x c => evalWire (evalSeqSubst C.gates kNot c x) x C.out
  have hG_mono : IsMonotone G := by
    intro x y hble hx
    have hx' : evalWire (evalSeqSubst C.gates kNot false x) x a = true := by
      rw [evalWire_subst_lt C.gates C.wf_gates false x hawf]; exact hx
    have hy' := evalWire_subst_mono C.gates honly a hble id hx'
    rw [evalWire_subst_lt C.gates C.wf_gates false y hawf] at hy'
    exact hy'
  have hnot_val : ∀ x, evalSeq C.gates x kNot = !G x := by
    intro x
    have := evalSeq_getGate C.gates x hget C.wf_gates
    simpa [evalGate, G] using this
  have hMf : ∀ x, M x (!G x) = f x := by
    intro x
    have hsub := evalSeqSubst_eq_evalSeq_of_eq C.gates x (hnot_val x)
    have hfun : evalSeqSubst C.gates kNot (!G x) x = evalSeq C.gates x := funext hsub
    simp only [M, hfun]
    exact congrFun hev x
  have hM_mono : ∀ {x y : Vert n} {c1 c2 : Bool}, Ble x y → (c1 = true → c2 = true) →
      M x c1 = true → M y c2 = true :=
    fun hble hc h => evalWire_subst_mono C.gates honly C.out hble hc h
  -- On every cover edge u ⋖ v where f drops (f u = true, f v = false), G must rise (G u = false, G v = true)!
  have hdrop_G : ∀ {u v : Vert n}, Cover u v → f u = true → f v = false →
      G u = false ∧ G v = true := by
    intro u v hcov hfu hfv
    cases hGu : G u
    · cases hGv : G v
      · exfalso
        have h1 : M u true = true := by simpa [hGu] using (hMf u).trans hfu
        have h2 : M v true = true := hM_mono (cover_ble hcov) id h1
        have h3 : M v true = false := by simpa [hGv] using (hMf v).trans hfv
        rw [h2] at h3; contradiction
      · exact ⟨rfl, rfl⟩
    · exfalso
      have hGv := hG_mono u v (cover_ble hcov) hGu
      have h1 : M u false = true := by simpa [hGu] using (hMf u).trans hfu
      have h2 : M v false = true := hM_mono (cover_ble hcov) id h1
      have h3 : M v false = false := by simpa [hGv] using (hMf v).trans hfv
      rw [h2] at h3; contradiction
  -- Every vertex x lies on a maximal chain, so G x = deltaFn f hf 1 x!
  have hG_eq : ∀ x : Vert n, G x = deltaFn f hf 1 x := by
    intro x
    simp only [deltaFn]
    have hpx : potential f hf x = 0 ∨ potential f hf x = 1 := by
      have := potential_le_k hf x; omega
    rcases hpx with h0 | h1
    · -- Walk upward from x to first exit edge u ⋖ v into S_1: f u = true, f v = false, Ble x u
      rcases exists_mpath_to_one x with ⟨p⟩
      suffices ∀ {u w : Vert n} (q : MPath u w),
          potential f hf u = 0 → potential f hf w = 1 → G u = false by
        have hGx := this p h0 (potential_one hf)
        simp [h0, hGx]
      intro u w q
      induction q with
      | nil _ => intro h0' h1'; omega
      | @cons a0 b0 c0 hcov q ih =>
        intro ha0 hc0
        have hpc := potential_cover hf hcov
        by_cases hb0 : potential f hf b0 = 0
        · have hGb0 := ih hb0 hc0
          cases hGa0 : G a0
          · rfl
          · have := hG_mono a0 b0 (cover_ble hcov) hGa0
            rw [hGb0] at this; contradiction
        · have hfa0 : f a0 = true ∧ f b0 = false := by
            cases h1' : f a0 <;> cases h2' : f b0 <;> simp [h1', h2', dropStep] at hpc <;> try omega
            exact ⟨rfl, rfl⟩
          exact (hdrop_G hcov hfa0.1 hfa0.2).1
    · -- Walk downward from x to entry edge u ⋖ v into S_1: f u = true, f v = false, Ble v x
      rcases exists_mpath_from_zero x with ⟨p⟩
      suffices ∀ {u w : Vert n} (q : MPath u w),
          potential f hf u = 0 → potential f hf w = 1 → G w = true by
        have hGx := this p (potential_zero hf) h1
        simp [h1, hGx]
      intro u w q
      induction q with
      | nil _ => intro h0' h1'; omega
      | @cons a0 b0 c0 hcov q ih =>
        intro ha0 hc0
        have hpc := potential_cover hf hcov
        by_cases hb0 : potential f hf b0 = 0
        · exact ih hb0 hc0
        · have hfa0 : f a0 = true ∧ f b0 = false := by
            cases h1' : f a0 <;> cases h2' : f b0 <;> simp [h1', h2', dropStep] at hpc <;> try omega
            exact ⟨rfl, rfl⟩
          have hGb0 := (hdrop_G hcov hfa0.1 hfa0.2).2
          have hble_bc : Ble b0 c0 := by
            clear hcov ih ha0 hc0 hpc hb0 hfa0 hGb0
            induction q with
            | nil _ => exact ble_refl _
            | cons h _ ihq => exact ble_trans (cover_ble h) ihq
          exact hG_mono b0 c0 hble_bc hGb0
  -- Now prove M x true = rhoFn f hf 0 x and M x false = rhoFn f hf 1 x!
  have hM_true : ∀ x : Vert n, M x true = rhoFn f hf 0 x := by
    intro x
    simp only [rhoFn]
    have hpx : potential f hf x = 0 ∨ potential f hf x = 1 := by
      have := potential_le_k hf x; omega
    rcases hpx with h0 | h1
    · have hGx : G x = false := by rw [hG_eq x]; simp [deltaFn, h0]
      have hMx : M x true = f x := by simpa [hGx] using hMf x
      rw [hMx, h0]; cases f x <;> decide
    · rw [h1]; simp only [Nat.zero_lt_one, true_or, decide_true]
      rcases exists_downward_entry hf h1 (Nat.le_refl 1) with ⟨w, hble, hpw, hfw⟩
      have hGw : G w = false := by rw [hG_eq w]; simp [deltaFn, hpw]
      have hMw : M w true = true := by simpa [hGw, hfw] using hMf w
      exact hM_mono hble id hMw
  have hM_false : ∀ x : Vert n, M x false = rhoFn f hf 1 x := by
    intro x
    simp only [rhoFn]
    have hpx : potential f hf x = 0 ∨ potential f hf x = 1 := by
      have := potential_le_k hf x; omega
    rcases hpx with h0 | h1
    · rw [h0]; simp only [Nat.not_lt_zero, Nat.zero_ne_one, false_and, or_self, decide_false]
      rcases exists_upward_exit hf h0 (Nat.zero_lt_one) with ⟨v, hble, hpv, hfv⟩
      have hGv : G v = true := by rw [hG_eq v]; simp [deltaFn, hpv]
      have hMv : M v false = false := by simpa [hGv, hfv] using hMf v
      cases hMx : M x false
      · rfl
      · have := hM_mono hble id hMx
        rw [hMv] at this; contradiction
    · have hGx : G x = true := by rw [hG_eq x]; simp [deltaFn, h1]
      have hMx : M x false = f x := by simpa [hGx] using hMf x
      rw [hMx, h1]; cases f x <;> decide
  exact ⟨kNot, a, hk, hget, hawf, honly, hG_eq, hM_true, hM_false⟩

/-! ### Theorem 4 Parts 2 & 3: Exact Identities and Two-Gate Elimination -/

/-- Helper: extracting a 2-output monotone circuit for `(ρ_0, δ_1)` (with `c = true`) or
    `(ρ_1, δ_1)` (with `c = false`) from any 1-NOT circuit via `compileSubst`. -/
theorem extract_pairCircuit_from_oneNot {n : Nat} {f : Vert n → Bool}
    (hf : ChainTight f 1) (C : Circuit n)
    {kNot : Nat} {a : Wire n} (hk : kNot < C.gates.len) (hawf : a.wf kNot)
    (honly : C.gates.onlyNotAt kNot)
    (hG : ∀ x, evalWire (evalSeq C.gates x) x a = deltaFn f hf 1 x)
    (c : Bool)
    (hMc : ∀ x, evalWire (evalSeqSubst C.gates kNot c x) x C.out =
                (if c then rhoFn f hf 0 x else rhoFn f hf 1 x)) :
    let st := compileSubst C.gates kNot c
    monoCircuitSizePair (if c then rhoFn f hf 0 else rhoFn f hf 1) (deltaFn f hf 1) + st.skips ≤
    C.binSize := by
  rcases compileSubst_spec C.gates C.wf_gates honly c with ⟨hewf, he0, hbin, hmwf, hmev⟩
  let st := compileSubst C.gates kNot c
  have hmw : ∀ w : Wire n, w.wf C.gates.len → (mapWire st.map w).wf st.emitted.len := by
    intro w hw; cases w with
    | const _ => trivial
    | var _ => trivial
    | gate idx => exact hmwf idx hw
  have hme : ∀ w : Wire n, w.wf C.gates.len → ∀ x,
      evalWire (evalSeq st.emitted x) x (mapWire st.map w) =
      evalWire (evalSeqSubst C.gates kNot c x) x w := by
    intro w hw x; cases w with
    | const _ => rfl
    | var _ => rfl
    | gate idx => exact hmev idx hw x
  let P : PairCircuit n :=
    ⟨(compileSubst C.gates kNot c).emitted,
     mapWire (compileSubst C.gates kNot c).map C.out,
     mapWire (compileSubst C.gates kNot c).map a, hewf,
     hmw C.out C.wf_out, hmw a (Wire.wf_mono hawf (Nat.le_of_lt hk))⟩
  have hP1 : P.eval1 = (if c then rhoFn f hf 0 else rhoFn f hf 1) := by
    funext x
    rw [PairCircuit.eval1, hme C.out C.wf_out x, hMc x]
    cases c <;> rfl
  have hP2 : P.eval2 = deltaFn f hf 1 := by
    funext x
    rw [PairCircuit.eval2, hme a (Wire.wf_mono hawf (Nat.le_of_lt hk)) x,
        evalWire_subst_lt C.gates C.wf_gates c x hawf, hG x]
  have hle := monoCircuitSizePair_le P hP1 hP2 he0
  have hbin' : P.binSize + (compileSubst C.gates kNot c).skips = C.binSize := hbin
  dsimp only
  omega

/-- **Theorem 4 Part 2a (Pure Negation, `f(0^n) = true, f(1^n) = false`)**:
    `C^(1)(f) = C_m(δ_1(f))`. -/
theorem one_not_circuit_exact_pure_neg {n : Nat} {f : Vert n → Bool}
    (hf : ChainTight f 1) (h0 : f (zeroVert n) = true) (h1 : f (oneVert n) = false) :
    circuitSizeOneNot f = monoCircuitSize (deltaFn f hf 1) := by
  have hf_eq : ∀ x, f x = !(deltaFn f hf 1 x) := by
    intro x
    have hpx : potential f hf x = 0 ∨ potential f hf x = 1 := by
      have := potential_le_k hf x; omega
    rcases hpx with hp0 | hp1
    · have hfx : f x = true := by
        have hpeq : potential f hf (zeroVert n) = potential f hf x := by rw [potential_zero hf, hp0]
        exact potential_eq_imp_mono hf (ble_zero x) hpeq h0
      simp [deltaFn, hp0, hfx]
    · have hfx : f x = false := by
        have hpeq : potential f hf x = potential f hf (oneVert n) := by rw [potential_one hf, hp1]
        cases hfx' : f x
        · rfl
        · have := potential_eq_imp_mono hf (ble_one x) hpeq hfx'
          rw [h1] at this; contradiction
      simp [deltaFn, hp1, hfx]
  apply Nat.le_antisymm
  · -- Upper bound: optimal monotone circuit for δ_1 + 1 NOT gate (0 extra binary gates)
    rcases exists_opt_mono_circuit (isMonotone_deltaFn hf 1) with ⟨M, hevM, hnM, hsM⟩
    let C : Circuit n := ⟨.snoc M.gates (.not M.out), .gate M.gates.len,
                          ⟨M.wf_gates, M.wf_out⟩, by simp [Wire.wf, GateSeq.len]⟩
    have hCev : C.eval = f := by
      funext x
      simp only [C, Circuit.eval, evalWire, evalSeq, ↓reduceIte, evalGate, hf_eq x, ← hevM]
    have hCn : C.negCount ≤ 1 := by
      simp [C, Circuit.negCount, GateSeq.negCount, Gate.isNot, show M.gates.negCount = 0 from hnM]
    have hCs : C.binSize = M.binSize := by
      simp [C, Circuit.binSize, GateSeq.binSize, Gate.isBin]
    have hle := circuitSizeOneNot_le C hCev hCn
    omega
  · -- Lower bound: extract monotone circuit for δ_1 via compileSubst
    rcases exists_opt_oneNot_circuit hf with ⟨C, hevC, hnC, hsC⟩
    rcases one_not_unique_negated_input hf C hevC hnC with
      ⟨kNot, a, hk, _, hawf, honly, hG, _, _⟩
    rcases compileSubst_spec C.gates C.wf_gates honly true with ⟨hewf, he0, hbin, hmwf, hmev⟩
    let st := compileSubst C.gates kNot true
    have ha_wf : (mapWire st.map a).wf st.emitted.len := by
      cases a with
      | const _ => trivial
      | var _ => trivial
      | gate idx => exact hmwf idx (Nat.lt_trans hawf hk)
    let M : Circuit n := ⟨st.emitted, mapWire st.map a, hewf, ha_wf⟩
    have hMev : M.eval = deltaFn f hf 1 := by
      funext x
      rw [Circuit.eval, ← hG x, ← evalWire_subst_lt C.gates C.wf_gates true x hawf]
      cases a with
      | const _ => rfl
      | var _ => rfl
      | gate idx => exact hmev idx (Nat.lt_trans hawf hk) x
    have hle := monoCircuitSize_le M hMev he0
    have hbin' : M.binSize + st.skips = C.binSize := hbin
    omega

/-- **Theorem 4 Part 2b (`f(0^n) = false, f(1^n) = false`)**:
    `C^(1)(f) = C_m(ρ_0(f), δ_1(f)) + 1`. -/
theorem one_not_circuit_exact_zero_zero {n : Nat} {f : Vert n → Bool}
    (hf : ChainTight f 1) (h0 : f (zeroVert n) = false) (h1 : f (oneVert n) = false) :
    circuitSizeOneNot f = monoCircuitSizePair (rhoFn f hf 0) (deltaFn f hf 1) + 1 := by
  have hrho1_zero : ∀ x, rhoFn f hf 1 x = false := by
    intro x
    simp only [rhoFn]
    have hpx : potential f hf x = 0 ∨ potential f hf x = 1 := by
      have := potential_le_k hf x; omega
    rcases hpx with hp0 | hp1
    · simp [hp0]
    · have hfx : f x = false := by
        have hpeq : potential f hf x = potential f hf (oneVert n) := by rw [potential_one hf, hp1]
        cases hfx' : f x
        · rfl
        · have := potential_eq_imp_mono hf (ble_one x) hpeq hfx'
          rw [h1] at this; contradiction
      simp [hp1, hfx]
  have hf_eq : ∀ x, f x = (rhoFn f hf 0 x && !(deltaFn f hf 1 x)) := by
    intro x
    have hcan := chainTight_eval_eq_canonAlt hf x
    simp only [evalCanonAlt, evalCanonAlt.loop, hrho1_zero x, Bool.false_or, Bool.or_false] at hcan
    exact hcan.symm
  apply Nat.le_antisymm
  · -- Upper bound: compute (ρ_0, δ_1) in C_m(ρ_0, δ_1) binary gates, add NOT + AND
    rcases exists_opt_mono_pairCircuit (isMonotone_rhoFn hf 0) (isMonotone_deltaFn hf 1) with
      ⟨P, hev1, hev2, hnP, hsP⟩
    let g1 := GateSeq.snoc P.gates (.not P.out2)
    let g2 := GateSeq.snoc g1 (.and P.out1 (.gate P.gates.len))
    have hwf1 : g1.WF := ⟨P.wf_gates, P.wf_out2⟩
    have hwf2 : g2.WF := ⟨hwf1, ⟨Wire.wf_mono P.wf_out1 (by simp [g1, GateSeq.len]),
                                 by simp [g1, Wire.wf, GateSeq.len]⟩⟩
    let C : Circuit n := ⟨g2, .gate g1.len, hwf2, by simp [g2, Wire.wf, GateSeq.len]⟩
    have hCev : C.eval = f := by
      funext x
      rw [hf_eq x, ← hev1, ← hev2]
      have hsnoc := evalWire_snoc P.gates (.not P.out2) x P.wf_out1
      have hgate : evalSeq g2 x g1.len = evalGate (evalSeq g1 x) x (.and P.out1 (.gate P.gates.len)) := by
        simp [g2, evalSeq]
      have hnot : evalSeq g1 x P.gates.len = !(evalWire (evalSeq P.gates x) x P.out2) := by
        simp [g1, evalSeq, evalGate]
      rw [Circuit.eval, evalWire, hgate, evalGate, hsnoc]
      rw [evalWire, hnot]
      rfl
    have hCn : C.negCount ≤ 1 := by
      simp [C, g2, g1, Circuit.negCount, GateSeq.negCount, Gate.isNot,
            show P.gates.negCount = 0 from hnP]
    have hCs : C.binSize = P.binSize + 1 := by
      simp [C, g2, g1, Circuit.binSize, GateSeq.binSize, Gate.isBin]; rfl
    have hle := circuitSizeOneNot_le C hCev hCn
    omega
  · -- Lower bound: C.out ≠ .gate kNot (check at 0^n), so usesCount kNot ≥ 1, hence skips ≥ 1!
    rcases exists_opt_oneNot_circuit hf with ⟨C, hevC, hnC, hsC⟩
    rcases one_not_unique_negated_input hf C hevC hnC with
      ⟨kNot, a, hk, hget, hawf, honly, hG, hMtrue, _⟩
    have hout_ne : C.out ≠ .gate kNot := by
      intro heq
      have hval := evalSeq_getGate C.gates (zeroVert n) hget C.wf_gates
      have h0' : C.eval (zeroVert n) = false := by rw [hevC]; exact h0
      rw [Circuit.eval, heq, evalWire, hval, evalGate, hG (zeroVert n)] at h0'
      simp [deltaFn, potential_zero hf] at h0'
    have huses_pos : 1 ≤ C.gates.usesCount kNot := by
      by_cases hu : C.gates.usesCount kNot = 0
      · exfalso
        have hind : ∀ x, evalWire (evalSeqSubst C.gates kNot true x) x C.out = C.eval x := by
          intro x
          have hcl : ∀ j g, C.gates.getGate j = some g → j ≠ kNot →
              ∀ d, d = kNot → g.usesGate d = false := by
            intro j g hg hjk d hdk; subst hdk
            exact C.gates.usesCount_eq_zero_getGate hu hg hjk
          have hout := evalSeqSubst_eq_outside C.gates true x (fun i => i = kNot) rfl hcl
          cases hco : C.out with
          | const _ => rw [Circuit.eval, hco]; rfl
          | var _ => rw [Circuit.eval, hco]; rfl
          | gate idx =>
            have hne : idx ≠ kNot := fun h => hout_ne (hco.trans (congrArg Wire.gate h))
            rw [Circuit.eval, hco]; exact hout idx hne
        have heq_rho : f = rhoFn f hf 0 := by
          funext x; rw [← congrFun hevC x, ← hind x, hMtrue x]
        exact not_isMonotone_of_chainTight_one hf (heq_rho ▸ isMonotone_rhoFn hf 0)
      · omega
    have hskips := compileSubst_skips_ge_usesCount C.gates C.wf_gates honly true
    have hextr := extract_pairCircuit_from_oneNot hf C hk hawf honly hG true hMtrue
    simp only [↓reduceIte] at hextr
    omega

/-- **Theorem 4 Part 2c (`f(0^n) = true, f(1^n) = true`)**:
    `C^(1)(f) = C_m(δ_1(f), ρ_1(f)) + 1`. -/
theorem one_not_circuit_exact_one_one {n : Nat} {f : Vert n → Bool}
    (hf : ChainTight f 1) (h0 : f (zeroVert n) = true) (h1 : f (oneVert n) = true) :
    circuitSizeOneNot f = monoCircuitSizePair (rhoFn f hf 1) (deltaFn f hf 1) + 1 := by
  have hrho0_one : ∀ x, rhoFn f hf 0 x = true := by
    intro x
    simp only [rhoFn]
    have hpx : potential f hf x = 0 ∨ potential f hf x = 1 := by
      have := potential_le_k hf x; omega
    rcases hpx with hp0 | hp1
    · have hfx : f x = true := by
        have hpeq : potential f hf (zeroVert n) = potential f hf x := by rw [potential_zero hf, hp0]
        exact potential_eq_imp_mono hf (ble_zero x) hpeq h0
      simp [hp0, hfx]
    · simp [hp1]
  have hf_eq : ∀ x, f x = (!(deltaFn f hf 1 x) || rhoFn f hf 1 x) := by
    intro x
    have hcan := chainTight_eval_eq_canonAlt hf x
    simp only [evalCanonAlt, evalCanonAlt.loop, hrho0_one x, Bool.false_or, Bool.true_and] at hcan
    exact hcan.symm
  apply Nat.le_antisymm
  · -- Upper bound: compute (ρ_1, δ_1) in C_m(ρ_1, δ_1) binary gates, add NOT + OR
    rcases exists_opt_mono_pairCircuit (isMonotone_rhoFn hf 1) (isMonotone_deltaFn hf 1) with
      ⟨P, hev1, hev2, hnP, hsP⟩
    let g1 := GateSeq.snoc P.gates (.not P.out2)
    let g2 := GateSeq.snoc g1 (.or (.gate P.gates.len) P.out1)
    have hwf1 : g1.WF := ⟨P.wf_gates, P.wf_out2⟩
    have hwf2 : g2.WF := ⟨hwf1, ⟨by simp [g1, Wire.wf, GateSeq.len],
                                 Wire.wf_mono P.wf_out1 (by simp [g1, GateSeq.len])⟩⟩
    let C : Circuit n := ⟨g2, .gate g1.len, hwf2, by simp [g2, Wire.wf, GateSeq.len]⟩
    have hCev : C.eval = f := by
      funext x
      rw [hf_eq x, ← hev1, ← hev2]
      have hsnoc := evalWire_snoc P.gates (.not P.out2) x P.wf_out1
      have hgate : evalSeq g2 x g1.len = evalGate (evalSeq g1 x) x (.or (.gate P.gates.len) P.out1) := by
        simp [g2, evalSeq]
      have hnot : evalSeq g1 x P.gates.len = !(evalWire (evalSeq P.gates x) x P.out2) := by
        simp [g1, evalSeq, evalGate]
      rw [Circuit.eval, evalWire, hgate, evalGate, hsnoc]
      rw [evalWire, hnot]
      rfl
    have hCn : C.negCount ≤ 1 := by
      simp [C, g2, g1, Circuit.negCount, GateSeq.negCount, Gate.isNot,
            show P.gates.negCount = 0 from hnP]
    have hCs : C.binSize = P.binSize + 1 := by
      simp [C, g2, g1, Circuit.binSize, GateSeq.binSize, Gate.isBin]; rfl
    have hle := circuitSizeOneNot_le C hCev hCn
    omega
  · -- Lower bound: C.out ≠ .gate kNot (check at 1^n), so usesCount kNot ≥ 1, hence skips ≥ 1!
    rcases exists_opt_oneNot_circuit hf with ⟨C, hevC, hnC, hsC⟩
    rcases one_not_unique_negated_input hf C hevC hnC with
      ⟨kNot, a, hk, hget, hawf, honly, hG, _, hMfalse⟩
    have hout_ne : C.out ≠ .gate kNot := by
      intro heq
      have hval := evalSeq_getGate C.gates (oneVert n) hget C.wf_gates
      have h1' : C.eval (oneVert n) = true := by rw [hevC]; exact h1
      rw [Circuit.eval, heq, evalWire, hval, evalGate, hG (oneVert n)] at h1'
      simp [deltaFn, potential_one hf] at h1'
    have huses_pos : 1 ≤ C.gates.usesCount kNot := by
      by_cases hu : C.gates.usesCount kNot = 0
      · exfalso
        have hind : ∀ x, evalWire (evalSeqSubst C.gates kNot false x) x C.out = C.eval x := by
          intro x
          have hcl : ∀ j g, C.gates.getGate j = some g → j ≠ kNot →
              ∀ d, d = kNot → g.usesGate d = false := by
            intro j g hg hjk d hdk; subst hdk
            exact C.gates.usesCount_eq_zero_getGate hu hg hjk
          have hout := evalSeqSubst_eq_outside C.gates false x (fun i => i = kNot) rfl hcl
          cases hco : C.out with
          | const _ => rw [Circuit.eval, hco]; rfl
          | var _ => rw [Circuit.eval, hco]; rfl
          | gate idx =>
            have hne : idx ≠ kNot := fun h => hout_ne (hco.trans (congrArg Wire.gate h))
            rw [Circuit.eval, hco]; exact hout idx hne
        have heq_rho : f = rhoFn f hf 1 := by
          funext x; rw [← congrFun hevC x, ← hind x, hMfalse x]
        exact not_isMonotone_of_chainTight_one hf (heq_rho ▸ isMonotone_rhoFn hf 1)
      · omega
    have hskips := compileSubst_skips_ge_usesCount C.gates C.wf_gates honly false
    have hextr := extract_pairCircuit_from_oneNot hf C hk hawf honly hG false hMfalse
    simp only [Bool.false_eq_true, ↓reduceIte] at hextr
    omega

theorem GateSeq.isBin_of_onlyNotAt {n : Nat} (gs : GateSeq n) {kNot j : Nat} {g : Gate n}
    (honly : gs.onlyNotAt kNot) (hget : gs.getGate j = some g) (hjk : j ≠ kNot) :
    g.isBin = true := by
  induction gs with
  | nil => simp [GateSeq.getGate] at hget
  | snoc prev g0 ih =>
    rcases honly with ⟨hponly, hgbin⟩
    by_cases h : j = prev.len
    · subst h
      simp only [GateSeq.getGate, ↓reduceIte, Option.some.injEq] at hget
      subst hget; exact hgbin hjk
    · simp only [GateSeq.getGate, h, ↓reduceIte] at hget
      exact ih hponly hget

/-- **Theorem 4 Part 3 (`f(0^n) = false, f(1^n) = true`, e.g., `XOR_3`)**:
    `min (C_m(ρ_0(f), δ_1(f))) (C_m(ρ_1(f), δ_1(f))) + 2 ≤ C^(1)(f)`. -/
theorem one_not_circuit_ge_two_of_zero_one {n : Nat} {f : Vert n → Bool}
    (hf : ChainTight f 1) (h0 : f (zeroVert n) = false) (h1 : f (oneVert n) = true) :
    min (monoCircuitSizePair (rhoFn f hf 0) (deltaFn f hf 1))
        (monoCircuitSizePair (rhoFn f hf 1) (deltaFn f hf 1)) + 2 ≤
    circuitSizeOneNot f := by
  rcases exists_opt_oneNot_circuit hf with ⟨C, hevC, hnC, hsC⟩
  rcases one_not_unique_negated_input hf C hevC hnC with
    ⟨kNot, a, hk, hget, hawf, honly, hG, hMtrue, hMfalse⟩
  have hval_k0 : evalSeq C.gates (zeroVert n) kNot = true := by
    rw [evalSeq_getGate C.gates (zeroVert n) hget C.wf_gates, evalGate, hG (zeroVert n)]
    simp [deltaFn, potential_zero hf]
  have hval_k1 : evalSeq C.gates (oneVert n) kNot = false := by
    rw [evalSeq_getGate C.gates (oneVert n) hget C.wf_gates, evalGate, hG (oneVert n)]
    simp [deltaFn, potential_one hf]
  have hout_ne_k : C.out ≠ .gate kNot := by
    intro heq
    have h0' : C.eval (zeroVert n) = false := by rw [hevC]; exact h0
    rw [Circuit.eval, heq, evalWire, hval_k0] at h0'; contradiction
  by_cases hu2 : 2 ≤ C.gates.usesCount kNot
  · -- Subcase A: ≥ 2 gates read kNot -> compileSubst with true skips ≥ 2 binary gates!
    have hskips := compileSubst_skips_ge_usesCount C.gates C.wf_gates honly true
    have hextr := extract_pairCircuit_from_oneNot hf C hk hawf honly hG true hMtrue
    simp only [↓reduceIte] at hextr
    have hmin := Nat.min_le_left (monoCircuitSizePair (rhoFn f hf 0) (deltaFn f hf 1))
                                 (monoCircuitSizePair (rhoFn f hf 1) (deltaFn f hf 1))
    omega
  · by_cases hu0 : C.gates.usesCount kNot = 0
    · -- Impossible: f would be monotone
      exfalso
      have hind : ∀ x, evalWire (evalSeqSubst C.gates kNot true x) x C.out = C.eval x := by
        intro x
        have hcl : ∀ j g, C.gates.getGate j = some g → j ≠ kNot →
            ∀ d, d = kNot → g.usesGate d = false := by
          intro j g hg hjk d hdk; subst hdk
          exact C.gates.usesCount_eq_zero_getGate hu0 hg hjk
        have hout := evalSeqSubst_eq_outside C.gates true x (fun i => i = kNot) rfl hcl
        cases hco : C.out with
        | const _ => rw [Circuit.eval, hco]; rfl
        | var _ => rw [Circuit.eval, hco]; rfl
        | gate idx =>
          have hne : idx ≠ kNot := fun h => hout_ne_k (hco.trans (congrArg Wire.gate h))
          rw [Circuit.eval, hco]; exact hout idx hne
      have heq_rho : f = rhoFn f hf 0 := by
        funext x; rw [← congrFun hevC x, ← hind x, hMtrue x]
      exact not_isMonotone_of_chainTight_one hf (heq_rho ▸ isMonotone_rhoFn hf 0)
    · -- Subcase B: unique gate j1 reads kNot!
      have hu1 : C.gates.usesCount kNot = 1 := by omega
      rcases C.gates.usesCount_eq_one_spec hu1 with ⟨j1, g1, _, hj1k, hget1, huse1, huniq1⟩
      -- g1 must be binary (since onlyNotAt kNot and j1 ≠ kNot)
      have hg1bin : g1.isBin = true := C.gates.isBin_of_onlyNotAt honly hget1 hj1k
      -- C.out cannot be .gate j1!
      have hout_ne_j1 : C.out ≠ .gate j1 := by
        intro heq
        cases hg1c : g1 with
        | not _ => rw [hg1c] at hg1bin; simp [Gate.isBin] at hg1bin
        | and u v =>
          rw [hg1c] at hget1 huse1
          have h1' : C.eval (oneVert n) = true := by rw [hevC]; exact h1
          rw [Circuit.eval, heq, evalWire,
              evalSeq_getGate C.gates (oneVert n) hget1 C.wf_gates, evalGate] at h1'
          simp only [Gate.usesGate, decide_eq_true_eq] at huse1
          rcases huse1 with rfl | rfl
          · simp [evalWire, hval_k1] at h1'
          · simp [evalWire, hval_k1] at h1'
        | or u v =>
          rw [hg1c] at hget1 huse1
          have h0' : C.eval (zeroVert n) = false := by rw [hevC]; exact h0
          rw [Circuit.eval, heq, evalWire,
              evalSeq_getGate C.gates (zeroVert n) hget1 C.wf_gates, evalGate] at h0'
          simp only [Gate.usesGate, decide_eq_true_eq] at huse1
          rcases huse1 with rfl | rfl
          · simp [evalWire, hval_k0] at h0'
          · simp [evalWire, hval_k0] at h0'
      -- Some gate j2 must read j1 (otherwise Dirty = {kNot, j1} is completely unused by C.out!)
      have huses_j1 : 1 ≤ C.gates.usesCount j1 := by
        by_cases huj0 : C.gates.usesCount j1 = 0
        · exfalso
          have hind : ∀ x, evalWire (evalSeqSubst C.gates kNot true x) x C.out = C.eval x := by
            intro x
            have hcl : ∀ j g, C.gates.getGate j = some g → ¬ (j = kNot ∨ j = j1) →
                ∀ d, (d = kNot ∨ d = j1) → g.usesGate d = false := by
              intro j g hg hnd d hd
              have hjk : j ≠ kNot := fun h => hnd (Or.inl h)
              have hjj1 : j ≠ j1 := fun h => hnd (Or.inr h)
              rcases hd with rfl | rfl
              · cases hu' : g.usesGate d
                · rfl
                · exact absurd (huniq1 j g hg hjk hu') hjj1
              · exact C.gates.usesCount_eq_zero_getGate huj0 hg hjj1
            have hout := evalSeqSubst_eq_outside C.gates true x
              (fun i => i = kNot ∨ i = j1) (Or.inl rfl) hcl
            cases hco : C.out with
            | const _ => rw [Circuit.eval, hco]; rfl
            | var _ => rw [Circuit.eval, hco]; rfl
            | gate idx =>
              have hnd : ¬ (idx = kNot ∨ idx = j1) := by
                rintro (rfl | rfl)
                · exact hout_ne_k hco
                · exact hout_ne_j1 hco
              rw [Circuit.eval, hco]; exact hout idx hnd
          have heq_rho : f = rhoFn f hf 0 := by
            funext x; rw [← congrFun hevC x, ← hind x, hMtrue x]
          exact not_isMonotone_of_chainTight_one hf (heq_rho ▸ isMonotone_rhoFn hf 0)
        · omega
      -- Now cascade 2 skips according to whether g1 is OR (c = true) or AND (c = false)!
      cases hg1c : g1 with
      | not _ => rw [hg1c] at hg1bin; simp [Gate.isBin] at hg1bin
      | or u v =>
        rw [hg1c] at hget1 huse1
        have hskips := compileSubst_skips_ge_two_cascade C.gates C.wf_gates honly hj1k hget1 huse1
          huses_j1 (c := true) ⟨rfl, Or.inl ⟨rfl, u, v, rfl⟩⟩
        have hextr := extract_pairCircuit_from_oneNot hf C hk hawf honly hG true hMtrue
        simp only [↓reduceIte] at hextr
        have hmin := Nat.min_le_left (monoCircuitSizePair (rhoFn f hf 0) (deltaFn f hf 1))
                                     (monoCircuitSizePair (rhoFn f hf 1) (deltaFn f hf 1))
        omega
      | and u v =>
        rw [hg1c] at hget1 huse1
        have hskips := compileSubst_skips_ge_two_cascade C.gates C.wf_gates honly hj1k hget1 huse1
          huses_j1 (c := false) ⟨rfl, Or.inr ⟨rfl, u, v, rfl⟩⟩
        have hextr := extract_pairCircuit_from_oneNot hf C hk hawf honly hG false hMfalse
        simp only [Bool.false_eq_true, ↓reduceIte] at hextr
        have hmin := Nat.min_le_right (monoCircuitSizePair (rhoFn f hf 0) (deltaFn f hf 1))
                                      (monoCircuitSizePair (rhoFn f hf 1) (deltaFn f hf 1))
        omega

/-! ### Corollary: Pure Combinatorial Proof of `C_m(MAJ_3) ≥ 4` and `C^(1)(XOR_3) ≥ 7` -/

private def eVert (i : Fin 3) : Vert 3 := fun j => decide (j = i)
private def pairVert (i j : Fin 3) : Vert 3 := fun k => decide (k = i ∨ k = j)

private theorem fin3_cases (i : Fin 3) :
    i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ ∨ i = ⟨2, by omega⟩ := by
  rcases i with ⟨v, hv⟩
  have h : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases h with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private theorem weight_eVert (i : Fin 3) : weight (eVert i) = 1 := by
  rcases fin3_cases i with rfl | rfl | rfl <;> decide

private theorem weight_pairVert {i j : Fin 3} (hne : i ≠ j) : weight (pairVert i j) = 2 := by
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    first | exact absurd rfl hne | decide

private theorem maj3_eVert (i : Fin 3) : threshold 3 2 (eVert i) = false := by
  simp [threshold, weight_eVert]

private theorem maj3_pairVert {i j : Fin 3} (hne : i ≠ j) : threshold 3 2 (pairVert i j) = true := by
  simp [threshold, weight_pairVert hne]

private theorem fin3_other {p q : Fin 3} (hpq : p ≠ q) :
    ∃ r : Fin 3, r ≠ p ∧ r ≠ q ∧ ∀ x : Fin 3, x = p ∨ x = q ∨ x = r := by
  rcases fin3_cases p with rfl | rfl | rfl <;> rcases fin3_cases q with rfl | rfl | rfl
  · exact absurd rfl hpq
  · exact ⟨⟨2, by omega⟩, by decide, by decide, fun x => by rcases fin3_cases x with rfl | rfl | rfl <;> simp⟩
  · exact ⟨⟨1, by omega⟩, by decide, by decide, fun x => by rcases fin3_cases x with rfl | rfl | rfl <;> simp⟩
  · exact ⟨⟨2, by omega⟩, by decide, by decide, fun x => by rcases fin3_cases x with rfl | rfl | rfl <;> simp⟩
  · exact absurd rfl hpq
  · exact ⟨⟨0, by omega⟩, by decide, by decide, fun x => by rcases fin3_cases x with rfl | rfl | rfl <;> simp⟩
  · exact ⟨⟨1, by omega⟩, by decide, by decide, fun x => by rcases fin3_cases x with rfl | rfl | rfl <;> simp⟩
  · exact ⟨⟨0, by omega⟩, by decide, by decide, fun x => by rcases fin3_cases x with rfl | rfl | rfl <;> simp⟩
  · exact absurd rfl hpq

private theorem fin3_other_two (i : Fin 3) :
    ∃ j k : Fin 3, j ≠ k ∧ j ≠ i ∧ k ≠ i := by
  rcases fin3_cases i with rfl | rfl | rfl
  · exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩, by decide, by decide, by decide⟩
  · exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩, by decide, by decide, by decide⟩
  · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by decide, by decide, by decide⟩

private theorem wire_le_maj3_of_wf0 {w : Wire 3} (hw : w.wf 0)
    (hle : ∀ x, evalWire (evalSeq .nil x) x w = true → threshold 3 2 x = true) :
    w = .const false := by
  cases w with
  | const b =>
    cases b
    · rfl
    · have h := hle (zeroVert 3) rfl
      simp [threshold, weight_zeroVert] at h
  | var i =>
    have h := hle (eVert i) (by simp [evalWire, eVert])
    rw [maj3_eVert] at h; contradiction
  | gate idx => simp [Wire.wf] at hw

private theorem wire_ge_maj3_of_wf0 {w : Wire 3} (hw : w.wf 0)
    (hge : ∀ x, threshold 3 2 x = true → evalWire (evalSeq .nil x) x w = true) :
    w = .const true := by
  cases w with
  | const b =>
    cases b
    · have h := hge (oneVert 3) (by simp [threshold, weight_oneVert])
      simp [evalWire] at h
    · rfl
  | var i =>
    rcases fin3_other_two i with ⟨j, k, hjk, hji, hki⟩
    have h := hge (pairVert j k) (maj3_pairVert hjk)
    simp [evalWire, pairVert, hji.symm, hki.symm] at h
  | gate idx => simp [Wire.wf] at hw

/-- Helper: a single monotone gate `g0` on `{const, x0, x1, x2}` cannot compute `MAJ_3`. -/
private theorem gate0_ne_maj3 (g0 : Gate 3) (hg0wf : g0.wf 0) (hg0bin : g0.isBin = true) :
    (fun x => evalGate (evalSeq .nil x) x g0) ≠ threshold 3 2 := by
  intro heq
  cases g0 with
  | not _ => simp [Gate.isBin] at hg0bin
  | and a b =>
    have ha := wire_ge_maj3_of_wf0 hg0wf.1 (fun x hx => by
      have := congrFun heq x; rw [hx] at this; simp [evalGate] at this; exact this.1)
    have hb := wire_ge_maj3_of_wf0 hg0wf.2 (fun x hx => by
      have := congrFun heq x; rw [hx] at this; simp [evalGate] at this; exact this.2)
    subst ha; subst hb
    have h0 := congrFun heq (zeroVert 3)
    simp [evalGate, evalWire, threshold, weight_zeroVert] at h0
  | or a b =>
    have ha := wire_le_maj3_of_wf0 hg0wf.1 (fun x hx => by
      have := congrFun heq x; simp [evalGate, hx] at this; exact this)
    have hb := wire_le_maj3_of_wf0 hg0wf.2 (fun x hx => by
      have := congrFun heq x; simp [evalGate, hx] at this; exact this)
    subst ha; subst hb
    have h1 := congrFun heq (oneVert 3)
    simp [evalGate, evalWire, threshold, weight_oneVert] at h1

/-- Helper: a 2-gate monotone circuit on 3 variables cannot compute `MAJ_3`. -/
private theorem len2_ne_maj3 (g0 g1 : Gate 3) (hg0wf : g0.wf 0) (hg1wf : g1.wf 1)
    (hg0bin : g0.isBin = true) (hg1bin : g1.isBin = true) :
    (fun x => evalSeq (.snoc (.snoc .nil g0) g1) x 1) ≠ threshold 3 2 := by
  intro heq
  let s1 := GateSeq.snoc .nil g0
  have h0eq : ∀ x, evalSeq s1 x 0 = evalGate (evalSeq .nil x) x g0 := fun _ => rfl
  have hw_le : ∀ w : Wire 3, w.wf 1 →
      (∀ x, evalWire (evalSeq s1 x) x w = true → threshold 3 2 x = true) →
      w = .const false ∨ w = .gate 0 := by
    intro w hw hle
    cases w with
    | const b =>
      cases b
      · exact Or.inl rfl
      · have h := hle (zeroVert 3) rfl; simp [threshold, weight_zeroVert] at h
    | var i =>
      have h := hle (eVert i) (by simp [evalWire, eVert]); rw [maj3_eVert] at h; contradiction
    | gate idx =>
      simp only [Wire.wf] at hw
      have : idx = 0 := by omega
      subst this; exact Or.inr rfl
  have hw_ge : ∀ w : Wire 3, w.wf 1 →
      (∀ x, threshold 3 2 x = true → evalWire (evalSeq s1 x) x w = true) →
      w = .const true ∨ w = .gate 0 := by
    intro w hw hge
    cases w with
    | const b =>
      cases b
      · have h := hge (oneVert 3) (by simp [threshold, weight_oneVert]); simp [evalWire] at h
      · exact Or.inl rfl
    | var i =>
      rcases fin3_other_two i with ⟨j, k, hjk, hji, hki⟩
      have h := hge (pairVert j k) (maj3_pairVert hjk)
      simp [evalWire, pairVert, hji.symm, hki.symm] at h
    | gate idx =>
      simp only [Wire.wf] at hw
      have : idx = 0 := by omega
      subst this; exact Or.inr rfl
  cases g1 with
  | not _ => simp [Gate.isBin] at hg1bin
  | or a b =>
    have hg1_eq : ∀ x, evalGate (evalSeq s1 x) x (.or a b) = threshold 3 2 x := fun x => by
      have h := congrFun heq x
      have hs : evalSeq (.snoc s1 (.or a b)) x 1 = evalGate (evalSeq s1 x) x (.or a b) := by
        simp [evalSeq, s1, GateSeq.len]
      rw [← hs]; exact h
    have ha := hw_le a hg1wf.1 (fun x hx => by
      have h := hg1_eq x; simp [evalGate, hx] at h; exact h)
    have hb := hw_le b hg1wf.2 (fun x hx => by
      have h := hg1_eq x; simp [evalGate, hx] at h; exact h)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · have h1 := congrFun heq (oneVert 3)
      simp [evalSeq, GateSeq.len, evalGate, evalWire, threshold, weight_oneVert] at h1
    · apply gate0_ne_maj3 g0 hg0wf hg0bin; funext x
      have := congrFun heq x
      simpa [evalSeq, GateSeq.len, evalGate, evalWire] using this
    · apply gate0_ne_maj3 g0 hg0wf hg0bin; funext x
      have := congrFun heq x
      simpa [evalSeq, GateSeq.len, evalGate, evalWire] using this
    · apply gate0_ne_maj3 g0 hg0wf hg0bin; funext x
      have := congrFun heq x
      simpa [evalSeq, GateSeq.len, evalGate, evalWire] using this
  | and a b =>
    have hg1_eq : ∀ x, evalGate (evalSeq s1 x) x (.and a b) = threshold 3 2 x := fun x => by
      have h := congrFun heq x
      have hs : evalSeq (.snoc s1 (.and a b)) x 1 = evalGate (evalSeq s1 x) x (.and a b) := by
        simp [evalSeq, s1, GateSeq.len]
      rw [← hs]; exact h
    have ha := hw_ge a hg1wf.1 (fun x hx => by
      have h := hg1_eq x; rw [hx] at h; simp [evalGate, Bool.and_eq_true] at h; exact h.1)
    have hb := hw_ge b hg1wf.2 (fun x hx => by
      have h := hg1_eq x; rw [hx] at h; simp [evalGate, Bool.and_eq_true] at h; exact h.2)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · have h0 := congrFun heq (zeroVert 3)
      simp [evalSeq, GateSeq.len, evalGate, evalWire, threshold, weight_zeroVert] at h0
    · apply gate0_ne_maj3 g0 hg0wf hg0bin; funext x
      have := congrFun heq x
      simpa [evalSeq, GateSeq.len, evalGate, evalWire] using this
    · apply gate0_ne_maj3 g0 hg0wf hg0bin; funext x
      have := congrFun heq x
      simpa [evalSeq, GateSeq.len, evalGate, evalWire] using this
    · apply gate0_ne_maj3 g0 hg0wf hg0bin; funext x
      have := congrFun heq x
      simpa [evalSeq, GateSeq.len, evalGate, evalWire] using this

/-- **Pure Combinatorial Lower Bound**: `C_m(MAJ_3) ≥ 4`. -/
theorem maj3_monoCircuitSize_ge_four : 4 ≤ monoCircuitSize (threshold 3 2) := by
  rcases exists_opt_mono_circuit (isMonotone_threshold 3 2) with ⟨C, hevC, hnC, hsC⟩
  have hlen_eq : C.gates.binSize = C.gates.len := C.gates.binSize_eq_len_of_negCount_zero hnC
  suffices 4 ≤ C.gates.len by
    have : C.binSize = C.gates.binSize := rfl; omega
  apply Classical.byContradiction
  intro hlt4
  have hle3 : C.gates.len ≤ 3 := by omega
  -- Helper: no wire at index < min len 3 can equal MAJ_3 (0, 1, 2 gates already ruled out)
  have hnot_wf0 : ∀ w : Wire 3, w.wf 0 → (fun x => evalWire (evalSeq .nil x) x w) ≠ threshold 3 2 := by
    intro w hw heq
    have h1 := wire_le_maj3_of_wf0 hw (fun x hx => by rw [← heq]; exact hx)
    subst h1
    have := congrFun heq (oneVert 3)
    simp [evalWire, threshold, weight_oneVert] at this
  cases hgs : C.gates with
  | nil =>
    have hw := C.wf_out; rw [hgs] at hw
    apply hnot_wf0 C.out hw
    funext x; have := congrFun hevC x; rw [Circuit.eval, hgs] at this; exact this
  | snoc p1 gA =>
    cases p1 with
    | nil =>
      -- 1 gate: gA
      have hwf := C.wf_gates; rw [hgs] at hwf
      have hn := hnC; simp [Circuit.negCount, hgs, GateSeq.negCount] at hn
      have hgAbin : gA.isBin = true := by cases gA <;> simp [Gate.isNot, Gate.isBin] at hn ⊢
      have hw := C.wf_out; rw [hgs] at hw
      cases hout : C.out with
      | const b =>
        apply hnot_wf0 (.const b) trivial
        funext x; have := congrFun hevC x; rw [Circuit.eval, hgs, hout] at this; exact this
      | var i =>
        apply hnot_wf0 (.var i) trivial
        funext x; have := congrFun hevC x; rw [Circuit.eval, hgs, hout] at this; exact this
      | gate idx =>
        rw [hout] at hw; simp [Wire.wf, GateSeq.len] at hw
        have hidx : idx = 0 := by omega
        subst hidx
        apply gate0_ne_maj3 gA hwf.2 hgAbin
        funext x; have := congrFun hevC x
        simpa [Circuit.eval, hgs, hout, evalWire, evalSeq, GateSeq.len] using this
    | snoc p2 gB =>
      cases p2 with
      | nil =>
        -- 2 gates: gB, gA
        have hwf := C.wf_gates; rw [hgs] at hwf
        have hn := hnC; simp [Circuit.negCount, hgs, GateSeq.negCount] at hn
        have hgBbin : gB.isBin = true := by cases gB <;> simp [Gate.isNot, Gate.isBin] at hn ⊢
        have hgAbin : gA.isBin = true := by cases gA <;> simp [Gate.isNot, Gate.isBin] at hn ⊢
        have hw := C.wf_out; rw [hgs] at hw
        cases hout : C.out with
        | const b =>
          apply hnot_wf0 (.const b) trivial
          funext x; have := congrFun hevC x; rw [Circuit.eval, hgs, hout] at this; exact this
        | var i =>
          apply hnot_wf0 (.var i) trivial
          funext x; have := congrFun hevC x; rw [Circuit.eval, hgs, hout] at this; exact this
        | gate idx =>
          rw [hout] at hw; simp [Wire.wf, GateSeq.len] at hw
          by_cases hi0 : idx = 0
          · subst hi0
            apply gate0_ne_maj3 gB hwf.1.2 hgBbin
            funext x; have := congrFun hevC x
            simpa [Circuit.eval, hgs, hout, evalWire, evalSeq, GateSeq.len] using this
          · have hi1 : idx = 1 := by omega
            subst hi1
            apply len2_ne_maj3 gB gA hwf.1.2 hwf.2 hgBbin hgAbin
            funext x; have := congrFun hevC x
            simpa [Circuit.eval, hgs, hout, evalWire] using this
      | snoc p3 gC =>
        cases p3 with
        | snoc _ _ =>
          rw [hgs] at hle3; simp [GateSeq.len] at hle3
        | nil =>
          -- 3 gates: g0 = gC, g1 = gB, g2 = gA!
          have hwf := C.wf_gates; rw [hgs] at hwf
          rcases hwf with ⟨⟨⟨_, hg0wf⟩, hg1wf⟩, hg2wf⟩
          have hn := hnC; simp [Circuit.negCount, hgs, GateSeq.negCount] at hn
          have hg0bin : gC.isBin = true := by cases gC <;> simp [Gate.isNot, Gate.isBin] at hn ⊢
          have hg1bin : gB.isBin = true := by cases gB <;> simp [Gate.isNot, Gate.isBin] at hn ⊢
          have hg2bin : gA.isBin = true := by cases gA <;> simp [Gate.isNot, Gate.isBin] at hn ⊢
          have hw := C.wf_out; rw [hgs] at hw
          -- Output MUST be .gate 2 (otherwise 0/1/2-gate circuit computes MAJ_3)
          have hout2 : C.out = .gate 2 := by
            cases hout : C.out with
            | const b =>
              exfalso; apply hnot_wf0 (.const b) trivial
              funext x; have := congrFun hevC x; rw [Circuit.eval, hgs, hout] at this; exact this
            | var i =>
              exfalso; apply hnot_wf0 (.var i) trivial
              funext x; have := congrFun hevC x; rw [Circuit.eval, hgs, hout] at this; exact this
            | gate idx =>
              rw [hout] at hw; simp [Wire.wf, GateSeq.len] at hw
              by_cases h0 : idx = 0
              · subst h0; exfalso; apply gate0_ne_maj3 gC hg0wf hg0bin
                funext x; have := congrFun hevC x
                simpa [Circuit.eval, hgs, hout, evalWire, evalSeq, GateSeq.len] using this
              · by_cases h1 : idx = 1
                · subst h1; exfalso; apply len2_ne_maj3 gC gB hg0wf hg1wf hg0bin hg1bin
                  funext x; have := congrFun hevC x
                  simpa [Circuit.eval, hgs, hout, evalWire, evalSeq, GateSeq.len] using this
                · have : idx = 2 := by omega
                  subst this; rfl
          let s1 := GateSeq.snoc .nil gC
          let s2 := GateSeq.snoc s1 gB
          have hmaj_g2 : ∀ x, evalGate (evalSeq s2 x) x gA = threshold 3 2 x := by
            intro x
            have := congrFun hevC x
            simpa [Circuit.eval, hgs, hout2, evalWire, evalSeq, GateSeq.len, s2, s1] using this
          -- Classify wires wf 2 that are ≤ MAJ_3 or ≥ MAJ_3:
          have hw2_le : ∀ w : Wire 3, w.wf 2 →
              (∀ x, evalWire (evalSeq s2 x) x w = true → threshold 3 2 x = true) →
              w = .const false ∨ w = .gate 0 ∨ w = .gate 1 := by
            intro w hw2 hle
            cases w with
            | const b =>
              cases b
              · exact Or.inl rfl
              · have := hle (zeroVert 3) rfl; simp [threshold, weight_zeroVert] at this
            | var i =>
              have := hle (eVert i) (by simp [evalWire, eVert]); rw [maj3_eVert] at this; contradiction
            | gate idx =>
              simp only [Wire.wf] at hw2
              have : idx = 0 ∨ idx = 1 := by omega
              rcases this with rfl | rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
          have hw2_ge : ∀ w : Wire 3, w.wf 2 →
              (∀ x, threshold 3 2 x = true → evalWire (evalSeq s2 x) x w = true) →
              w = .const true ∨ w = .gate 0 ∨ w = .gate 1 := by
            intro w hw2 hge
            cases w with
            | const b =>
              cases b
              · have := hge (oneVert 3) (by simp [threshold, weight_oneVert]); simp [evalWire] at this
              · exact Or.inl rfl
            | var i =>
              rcases fin3_other_two i with ⟨j, k, hjk, hji, hki⟩
              have h := hge (pairVert j k) (maj3_pairVert hjk)
              simp [evalWire, pairVert, hji.symm, hki.symm] at h
            | gate idx =>
              simp only [Wire.wf] at hw2
              have : idx = 0 ∨ idx = 1 := by omega
              rcases this with rfl | rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
          -- Helper: neither gate 0 nor gate 1 can equal MAJ_3
          have hg0_ne : (fun x => evalSeq s2 x 0) ≠ threshold 3 2 := by
            intro heq; apply gate0_ne_maj3 gC hg0wf hg0bin
            funext x; have := congrFun heq x
            simpa [s2, s1, evalSeq, GateSeq.len] using this
          have hg1_ne : (fun x => evalSeq s2 x 1) ≠ threshold 3 2 := len2_ne_maj3 gC gB hg0wf hg1wf hg0bin hg1bin
          cases gA with
          | not _ => simp [Gate.isBin] at hg2bin
          | or u v =>
            have hu := hw2_le u hg2wf.1 (fun x hx => by
              have h := hmaj_g2 x; simp [evalGate, hx] at h; exact h)
            have hv := hw2_le v hg2wf.2 (fun x hx => by
              have h := hmaj_g2 x; simp [evalGate, hx] at h; exact h)
            -- Both u and v must be {gate 0, gate 1} in some order!
            have h01 : ∀ x, (evalSeq s2 x 0 || evalSeq s2 x 1) = threshold 3 2 x := by
              rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
              · exfalso; have h := hmaj_g2 (oneVert 3); simp [evalGate, evalWire, threshold, weight_oneVert] at h
              · exfalso; apply hg0_ne; funext x; simpa [evalGate, evalWire] using hmaj_g2 x
              · exfalso; apply hg1_ne; funext x; simpa [evalGate, evalWire] using hmaj_g2 x
              · exfalso; apply hg0_ne; funext x; simpa [evalGate, evalWire] using hmaj_g2 x
              · exfalso; apply hg0_ne; funext x; simpa [evalGate, evalWire] using hmaj_g2 x
              · intro x; simpa [evalGate, evalWire] using hmaj_g2 x
              · exfalso; apply hg1_ne; funext x; simpa [evalGate, evalWire] using hmaj_g2 x
              · intro x; have := hmaj_g2 x; simp only [evalGate, evalWire] at this; rw [Bool.or_comm]; exact this
              · exfalso; apply hg1_ne; funext x; simpa [evalGate, evalWire] using hmaj_g2 x
            have hg0_le : ∀ x, evalGate (evalSeq .nil x) x gC = true → threshold 3 2 x = true := by
              intro x hx
              have h := h01 x
              have hx' : evalSeq s2 x 0 = true := by simpa [s2, s1, evalSeq, GateSeq.len] using hx
              rw [hx'] at h; simpa using h.symm
            have hg1_le : ∀ x, evalSeq s2 x 1 = true → threshold 3 2 x = true := by
              intro x hx; have h := h01 x; rw [hx] at h; simpa using h.symm
            -- gC must be .and (.var p) (.var q) with p ≠ q (else gC ≡ false so g1 = MAJ_3!)
            have hgC_not_false : ∃ x, evalGate (evalSeq .nil x) x gC = true := by
              apply Classical.byContradiction
              intro hno
              apply hg1_ne; funext x
              have h0f : evalSeq s2 x 0 = false := by
                cases h : evalSeq s2 x 0
                · rfl
                · exfalso; apply hno; exact ⟨x, by simpa [s2, s1, evalSeq, GateSeq.len] using h⟩
              have := h01 x; simpa [h0f] using this
            have hgC_form : ∃ p q : Fin 3, p ≠ q ∧
                ∀ x, evalSeq s2 x 0 = (x p && x q) := by
              cases gC with
              | not _ => simp [Gate.isBin] at hg0bin
              | or a b =>
                have ha := wire_le_maj3_of_wf0 hg0wf.1 (fun x hx => hg0_le x (by simp [evalGate, hx]))
                have hb := wire_le_maj3_of_wf0 hg0wf.2 (fun x hx => hg0_le x (by simp [evalGate, hx]))
                subst ha; subst hb
                rcases hgC_not_false with ⟨x, hx⟩; simp [evalGate, evalWire] at hx
              | and a b =>
                cases a with
                | gate _ => simp [Gate.wf, Wire.wf, GateSeq.len] at hg0wf
                | const ba =>
                  cases ba
                  · rcases hgC_not_false with ⟨x, hx⟩; simp [evalGate, evalWire] at hx
                  · have hb := wire_le_maj3_of_wf0 hg0wf.2 (fun x hx => hg0_le x (by rw [evalGate, evalWire, Bool.true_and]; exact hx))
                    subst hb; rcases hgC_not_false with ⟨x, hx⟩; simp [evalGate, evalWire] at hx
                | var p =>
                  cases b with
                  | gate _ => simp [Gate.wf, Wire.wf, GateSeq.len] at hg0wf
                  | const bb =>
                    cases bb
                    · rcases hgC_not_false with ⟨x, hx⟩; simp [evalGate, evalWire] at hx
                    · have h := hg0_le (eVert p) (by simp [evalGate, evalWire, eVert])
                      rw [maj3_eVert] at h; contradiction
                  | var q =>
                    by_cases hpq : p = q
                    · subst hpq
                      have h := hg0_le (eVert p) (by simp [evalGate, evalWire, eVert])
                      rw [maj3_eVert] at h; contradiction
                    · exact ⟨p, q, hpq, fun x => by simp [s2, s1, evalSeq, GateSeq.len, evalGate, evalWire]⟩
            rcases hgC_form with ⟨p, q, hpq, hg0_pq⟩
            rcases fin3_other hpq with ⟨r, hrp, hrq, hcover3⟩
            have hpr_g1 : evalSeq s2 (pairVert p r) 1 = true := by
              have hm := h01 (pairVert p r)
              rw [maj3_pairVert hrp.symm, hg0_pq] at hm
              simp [pairVert, hpq.symm, hrq.symm] at hm; exact hm
            have hqr_g1 : evalSeq s2 (pairVert q r) 1 = true := by
              have hm := h01 (pairVert q r)
              rw [maj3_pairVert hrq.symm, hg0_pq] at hm
              simp [pairVert, hpq, hrp.symm] at hm; exact hm
            -- Now inspect gB (which computes evalSeq s2 x 1 from wires wf 1)!
            have hs1_eq : ∀ x, evalSeq s1 x 0 = (x p && x q) := fun x => by
              simpa [s2, s1, evalSeq, GateSeq.len] using hg0_pq x
            have hs2_1 : ∀ x, evalSeq s2 x 1 = evalGate (evalSeq s1 x) x gB := fun x => by
              have hlen1 : s1.len = 1 := rfl
              simp [s2, evalSeq, hlen1]
            cases gB with
            | not _ => simp [Gate.isBin] at hg1bin
            | or a b =>
              have hw1_le : ∀ w : Wire 3, w.wf 1 →
                  (∀ x, evalWire (evalSeq s1 x) x w = true → threshold 3 2 x = true) →
                  evalWire (evalSeq s1 (pairVert p r)) (pairVert p r) w = false := by
                intro w hw1 hle
                cases w with
                | const bc =>
                  cases bc
                  · rfl
                  · have := hle (zeroVert 3) rfl; simp [threshold, weight_zeroVert] at this
                | var i =>
                  have := hle (eVert i) (by simp [evalWire, eVert]); rw [maj3_eVert] at this; contradiction
                | gate idx =>
                  simp only [Wire.wf] at hw1
                  have : idx = 0 := by omega
                  subst this; rw [evalWire, hs1_eq]; simp [pairVert, hpq.symm, hrq.symm]
              have ha := hw1_le a hg1wf.1 (fun x hx => hg1_le x (by rw [hs2_1]; simp [evalGate, hx]))
              have hb := hw1_le b hg1wf.2 (fun x hx => hg1_le x (by rw [hs2_1]; simp [evalGate, hx]))
              rw [hs2_1] at hpr_g1
              simp only [evalGate, ha, hb] at hpr_g1
              contradiction
            | and a b =>
              have hw1_on_er : ∀ w : Wire 3, w.wf 1 →
                  evalWire (evalSeq s1 (pairVert p r)) (pairVert p r) w = true →
                  evalWire (evalSeq s1 (pairVert q r)) (pairVert q r) w = true →
                  evalWire (evalSeq s1 (eVert r)) (eVert r) w = true := by
                intro w hw1 h1 h2
                cases w with
                | const bc => exact h1
                | var i =>
                  rcases hcover3 i with rfl | rfl | rfl
                  · simp [evalWire, pairVert, hpq, hrp.symm] at h2
                  · simp [evalWire, pairVert, hpq.symm, hrq.symm] at h1
                  · simp [evalWire, eVert]
                | gate idx =>
                  simp only [Wire.wf] at hw1
                  have : idx = 0 := by omega
                  subst this; rw [evalWire, hs1_eq] at h1
                  simp [pairVert, hpq.symm, hrq.symm] at h1
              rw [hs2_1] at hpr_g1 hqr_g1
              simp only [evalGate, Bool.and_eq_true] at hpr_g1 hqr_g1
              have ha := hw1_on_er a hg1wf.1 hpr_g1.1 hqr_g1.1
              have hb := hw1_on_er b hg1wf.2 hpr_g1.2 hqr_g1.2
              have her := hg1_le (eVert r) (by rw [hs2_1]; simp [evalGate, ha, hb])
              rw [maj3_eVert] at her; contradiction
          | and u v =>
            -- Exact dual of the OR case!
            have hu := hw2_ge u hg2wf.1 (fun x hx => by
              have h := hmaj_g2 x; rw [hx] at h; simp [evalGate, Bool.and_eq_true] at h; exact h.1)
            have hv := hw2_ge v hg2wf.2 (fun x hx => by
              have h := hmaj_g2 x; rw [hx] at h; simp [evalGate, Bool.and_eq_true] at h; exact h.2)
            have h01 : ∀ x, (evalSeq s2 x 0 && evalSeq s2 x 1) = threshold 3 2 x := by
              rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
              · exfalso; have h := hmaj_g2 (zeroVert 3); simp [evalGate, evalWire, threshold, weight_zeroVert] at h
              · exfalso; apply hg0_ne; funext x; simpa [evalGate, evalWire] using hmaj_g2 x
              · exfalso; apply hg1_ne; funext x; simpa [evalGate, evalWire] using hmaj_g2 x
              · exfalso; apply hg0_ne; funext x; simpa [evalGate, evalWire] using hmaj_g2 x
              · exfalso; apply hg0_ne; funext x; simpa [evalGate, evalWire] using hmaj_g2 x
              · intro x; simpa [evalGate, evalWire] using hmaj_g2 x
              · exfalso; apply hg1_ne; funext x; simpa [evalGate, evalWire] using hmaj_g2 x
              · intro x; have := hmaj_g2 x; simp only [evalGate, evalWire] at this; rw [Bool.and_comm]; exact this
              · exfalso; apply hg1_ne; funext x; simpa [evalGate, evalWire] using hmaj_g2 x
            have hg0_ge : ∀ x, threshold 3 2 x = true → evalGate (evalSeq .nil x) x gC = true := by
              intro x hx
              have h := h01 x; rw [hx] at h
              simp only [Bool.and_eq_true] at h
              simpa [s2, s1, evalSeq, GateSeq.len] using h.1
            have hg1_ge : ∀ x, threshold 3 2 x = true → evalSeq s2 x 1 = true := by
              intro x hx; have h := h01 x; rw [hx] at h
              simp only [Bool.and_eq_true] at h; exact h.2
            have hgC_not_true : ∃ x, evalGate (evalSeq .nil x) x gC = false := by
              apply Classical.byContradiction
              intro hno
              apply hg1_ne; funext x
              have h0t : evalSeq s2 x 0 = true := by
                cases h : evalSeq s2 x 0
                · exfalso; apply hno; exact ⟨x, by simpa [s2, s1, evalSeq, GateSeq.len] using h⟩
                · rfl
              have := h01 x; simpa [h0t] using this
            have hgC_form : ∃ p q : Fin 3, p ≠ q ∧
                ∀ x, evalSeq s2 x 0 = (x p || x q) := by
              cases gC with
              | not _ => simp [Gate.isBin] at hg0bin
              | and a b =>
                have ha := wire_ge_maj3_of_wf0 hg0wf.1 (fun x hx => by
                  have h := hg0_ge x hx; simp [evalGate, Bool.and_eq_true] at h; exact h.1)
                have hb := wire_ge_maj3_of_wf0 hg0wf.2 (fun x hx => by
                  have h := hg0_ge x hx; simp [evalGate, Bool.and_eq_true] at h; exact h.2)
                subst ha; subst hb
                rcases hgC_not_true with ⟨x, hx⟩; simp [evalGate, evalWire] at hx
              | or a b =>
                cases a with
                | gate _ => simp [Gate.wf, Wire.wf, GateSeq.len] at hg0wf
                | const ba =>
                  cases ba
                  · have hb := wire_ge_maj3_of_wf0 hg0wf.2 (fun x hx => by
                      have h := hg0_ge x hx; simpa [evalGate, evalWire] using h)
                    subst hb; rcases hgC_not_true with ⟨x, hx⟩; simp [evalGate, evalWire] at hx
                  · rcases hgC_not_true with ⟨x, hx⟩; simp [evalGate, evalWire] at hx
                | var p =>
                  cases b with
                  | gate _ => simp [Gate.wf, Wire.wf, GateSeq.len] at hg0wf
                  | const bb =>
                    cases bb
                    · have hp := wire_ge_maj3_of_wf0 (w := .var p) trivial (fun x hx => by
                        have h := hg0_ge x hx; simpa [evalGate, evalWire] using h)
                      cases hp
                    · rcases hgC_not_true with ⟨x, hx⟩; simp [evalGate, evalWire] at hx
                  | var q =>
                    by_cases hpq : p = q
                    · subst hpq
                      have hp := wire_ge_maj3_of_wf0 (w := .var p) trivial (fun x hx => by
                        have h := hg0_ge x hx; simpa [evalGate, evalWire] using h)
                      cases hp
                    · exact ⟨p, q, hpq, fun x => by simp [s2, s1, evalSeq, GateSeq.len, evalGate, evalWire]⟩
            rcases hgC_form with ⟨p, q, hpq, hg0_pq⟩
            rcases fin3_other hpq with ⟨r, hrp, hrq, hcover3⟩
            have hep_g1 : evalSeq s2 (eVert p) 1 = false := by
              have hm := h01 (eVert p)
              rw [maj3_eVert, hg0_pq] at hm
              simp [eVert] at hm; exact hm
            have heq_g1 : evalSeq s2 (eVert q) 1 = false := by
              have hm := h01 (eVert q)
              rw [maj3_eVert, hg0_pq] at hm
              simp [eVert] at hm; exact hm
            have hs1_eq : ∀ x, evalSeq s1 x 0 = (x p || x q) := fun x => by
              simpa [s2, s1, evalSeq, GateSeq.len] using hg0_pq x
            have hs2_1 : ∀ x, evalSeq s2 x 1 = evalGate (evalSeq s1 x) x gB := fun x => by
              have hlen1 : s1.len = 1 := rfl
              simp [s2, evalSeq, hlen1]
            cases gB with
            | not _ => simp [Gate.isBin] at hg1bin
            | and a b =>
              have hw1_ge : ∀ w : Wire 3, w.wf 1 →
                  (∀ x, threshold 3 2 x = true → evalWire (evalSeq s1 x) x w = true) →
                  evalWire (evalSeq s1 (eVert p)) (eVert p) w = true := by
                intro w hw1 hge
                cases w with
                | const bc =>
                  cases bc
                  · have := hge (oneVert 3) (by simp [threshold, weight_oneVert]); simp [evalWire] at this
                  · rfl
                | var i =>
                  have hi := wire_ge_maj3_of_wf0 (w := .var i) trivial hge
                  cases hi
                | gate idx =>
                  simp only [Wire.wf] at hw1
                  have : idx = 0 := by omega
                  subst this; rw [evalWire, hs1_eq]; simp [eVert]
              have ha := hw1_ge a hg1wf.1 (fun x hx => by
                have h := hg1_ge x hx; rw [hs2_1] at h; simp [evalGate, Bool.and_eq_true] at h; exact h.1)
              have hb := hw1_ge b hg1wf.2 (fun x hx => by
                have h := hg1_ge x hx; rw [hs2_1] at h; simp [evalGate, Bool.and_eq_true] at h; exact h.2)
              rw [hs2_1] at hep_g1
              simp only [evalGate, ha, hb] at hep_g1
              contradiction
            | or a b =>
              have hw1_on_pq : ∀ w : Wire 3, w.wf 1 →
                  evalWire (evalSeq s1 (eVert p)) (eVert p) w = false →
                  evalWire (evalSeq s1 (eVert q)) (eVert q) w = false →
                  evalWire (evalSeq s1 (pairVert p q)) (pairVert p q) w = false := by
                intro w hw1 h1 h2
                cases w with
                | const bc => exact h1
                | var i =>
                  rcases hcover3 i with rfl | rfl | rfl
                  · simp [evalWire, eVert] at h1
                  · simp [evalWire, eVert] at h2
                  · simp [evalWire, pairVert, hrp, hrq]
                | gate idx =>
                  simp only [Wire.wf] at hw1
                  have : idx = 0 := by omega
                  subst this; rw [evalWire, hs1_eq] at h1; simp [eVert] at h1
              rw [hs2_1] at hep_g1 heq_g1
              simp only [evalGate, Bool.or_eq_false_iff] at hep_g1 heq_g1
              have ha := hw1_on_pq a hg1wf.1 hep_g1.1 heq_g1.1
              have hb := hw1_on_pq b hg1wf.2 hep_g1.2 heq_g1.2
              have hpq_true := hg1_ge (pairVert p q) (maj3_pairVert hpq)
              rw [hs2_1] at hpq_true
              simp only [evalGate, ha, hb] at hpq_true
              contradiction

/-- Deleting the `T_1^3` gate via `compileSubst(..., true)` proves `C_m(T_1^3, MAJ_3) ≥ C_m(MAJ_3) + 1`. -/
theorem pair_t1_maj3_ge_five :
    5 ≤ monoCircuitSizePair (threshold 3 1) (threshold 3 2) := by
  rcases exists_opt_mono_pairCircuit (isMonotone_threshold 3 1) (isMonotone_threshold 3 2) with
    ⟨P, hev1, hev2, hnP, hsP⟩
  have h1_gate : ∃ k1 : Nat, P.out1 = .gate k1 ∧ k1 < P.gates.len := by
    cases ho : P.out1 with
    | const b =>
      exfalso
      cases b
      · have := congrFun hev1 (oneVert 3); simp [PairCircuit.eval1, ho, evalWire, threshold, weight_oneVert] at this
      · have := congrFun hev1 (zeroVert 3); simp [PairCircuit.eval1, ho, evalWire, threshold, weight_zeroVert] at this
    | var i =>
      exfalso
      rcases fin3_other_two i with ⟨j, _, _, hji, _⟩
      have := congrFun hev1 (eVert j)
      simp [PairCircuit.eval1, ho, evalWire, eVert, hji.symm, threshold, weight_eVert] at this
    | gate k1 =>
      have hw := P.wf_out1; rw [ho] at hw
      exact ⟨k1, rfl, hw⟩
  rcases h1_gate with ⟨k1, hout1, hk1⟩
  have honly := P.gates.onlyNotAt_of_negCount_zero hnP k1
  rcases compileSubst_spec P.gates P.wf_gates honly true with ⟨hewf, he0, hbin, hmwf, hmev⟩
  let st := compileSubst P.gates k1 true
  -- Gate k1 is binary (since negCount = 0), so compileSubst skips k1 itself -> skips ≥ 1!
  have hskips1 : 1 ≤ st.skips := by
    have hk_skip : ∀ (q : GateSeq 3), q.negCount = 0 → k1 < q.len →
        1 ≤ (compileSubst q k1 true).skips := by
      intro q hq0 hlt
      induction q with
      | nil => simp [GateSeq.len] at hlt
      | snoc prev g ih =>
        have hgb : g.isBin = true := by
          cases g <;> simp [GateSeq.negCount, Gate.isNot, Gate.isBin] at hq0 ⊢
        have hp0 : prev.negCount = 0 := by
          cases g <;> simp [GateSeq.negCount, Gate.isNot] at hq0 <;> omega
        by_cases h : prev.len = k1
        · simp only [compileSubst, h, ↓reduceIte, hgb]; omega
        · simp only [GateSeq.len] at hlt
          exact Nat.le_trans (ih hp0 (by omega)) (compileSubst_skips_mono_snoc prev g k1 true)
    exact hk_skip P.gates hnP hk1
  have hmw : (mapWire st.map P.out2).wf st.emitted.len := by
    cases ho : P.out2 with
    | const _ => trivial
    | var _ => trivial
    | gate idx => have hw := P.wf_out2; rw [ho] at hw; exact hmwf idx hw
  let M : Circuit 3 := ⟨st.emitted, mapWire st.map P.out2, hewf, hmw⟩
  have hMev : M.eval = threshold 3 2 := by
    funext x
    have hsubst_eq : M.eval x = evalWire (evalSeqSubst P.gates k1 true x) x P.out2 := by
      rw [Circuit.eval]; dsimp only [M]
      cases ho : P.out2 with
      | const _ => rfl
      | var _ => rfl
      | gate idx => have hw := P.wf_out2; rw [ho] at hw; exact hmev idx hw x
    rw [hsubst_eq]
    by_cases hx0 : weight x = 0
    · -- x = 000: by monotonicity of M and M(eVert 0) = MAJ_3(eVert 0) = false!
      have hxe : Ble x (eVert ⟨0, by omega⟩) := by
        intro i hxi
        have hpos : 0 < weight x := by
          unfold weight
          have hmem : i ∈ (allFins 3).filter x := List.mem_filter.mpr ⟨mem_allFins i, hxi⟩
          exact List.length_pos_of_mem hmem
        omega
      have he0_val : evalSeq P.gates (eVert ⟨0, by omega⟩) k1 = true := by
        have := congrFun hev1 (eVert ⟨0, by omega⟩)
        simpa [PairCircuit.eval1, hout1, evalWire, threshold, weight_eVert] using this
      have hMe0 : evalWire (evalSeqSubst P.gates k1 true (eVert ⟨0, by omega⟩)) (eVert ⟨0, by omega⟩) P.out2 = false := by
        have hfun := funext (evalSeqSubst_eq_evalSeq_of_eq P.gates (eVert ⟨0, by omega⟩) he0_val)
        rw [hfun]
        have := congrFun hev2 (eVert ⟨0, by omega⟩)
        simpa [PairCircuit.eval2, maj3_eVert] using this
      simp only [threshold, hx0, show ¬ (2 ≤ 0) by omega, decide_false]
      cases hval : evalWire (evalSeqSubst P.gates k1 true x) x P.out2
      · rfl
      · have := evalWire_subst_mono P.gates honly P.out2 hxe id hval
        rw [hMe0] at this; contradiction
    · have hk1_true : evalSeq P.gates x k1 = true := by
        have := congrFun hev1 x
        simp only [PairCircuit.eval1, hout1, evalWire, threshold] at this
        rw [this]; exact decide_eq_true (by omega)
      have hfun := funext (evalSeqSubst_eq_evalSeq_of_eq P.gates x hk1_true)
      rw [hfun]
      exact congrFun hev2 x
  have hle := monoCircuitSize_le M hMev he0
  have hmaj := maj3_monoCircuitSize_ge_four
  have hbin' : M.binSize + st.skips = P.binSize := hbin
  omega

/-- Dual deletion of `T_3^3` via `compileSubst(..., false)` proves `C_m(T_3^3, MAJ_3) ≥ C_m(MAJ_3) + 1`. -/
theorem pair_t3_maj3_ge_five :
    5 ≤ monoCircuitSizePair (threshold 3 3) (threshold 3 2) := by
  rcases exists_opt_mono_pairCircuit (isMonotone_threshold 3 3) (isMonotone_threshold 3 2) with
    ⟨P, hev1, hev2, hnP, hsP⟩
  have h1_gate : ∃ k1 : Nat, P.out1 = .gate k1 ∧ k1 < P.gates.len := by
    cases ho : P.out1 with
    | const b =>
      exfalso
      cases b
      · have := congrFun hev1 (oneVert 3); simp [PairCircuit.eval1, ho, evalWire, threshold, weight_oneVert] at this
      · have := congrFun hev1 (zeroVert 3); simp [PairCircuit.eval1, ho, evalWire, threshold, weight_zeroVert] at this
    | var i =>
      exfalso
      have := congrFun hev1 (eVert i)
      simp [PairCircuit.eval1, ho, evalWire, eVert, threshold, weight_eVert] at this
    | gate k1 =>
      have hw := P.wf_out1; rw [ho] at hw
      exact ⟨k1, rfl, hw⟩
  rcases h1_gate with ⟨k1, hout1, hk1⟩
  have honly := P.gates.onlyNotAt_of_negCount_zero hnP k1
  rcases compileSubst_spec P.gates P.wf_gates honly false with ⟨hewf, he0, hbin, hmwf, hmev⟩
  let st := compileSubst P.gates k1 false
  have hskips1 : 1 ≤ st.skips := by
    have hk_skip : ∀ (q : GateSeq 3), q.negCount = 0 → k1 < q.len →
        1 ≤ (compileSubst q k1 false).skips := by
      intro q hq0 hlt
      induction q with
      | nil => simp [GateSeq.len] at hlt
      | snoc prev g ih =>
        have hgb : g.isBin = true := by
          cases g <;> simp [GateSeq.negCount, Gate.isNot, Gate.isBin] at hq0 ⊢
        have hp0 : prev.negCount = 0 := by
          cases g <;> simp [GateSeq.negCount, Gate.isNot] at hq0 <;> omega
        by_cases h : prev.len = k1
        · simp only [compileSubst, h, ↓reduceIte, hgb]; omega
        · simp only [GateSeq.len] at hlt
          exact Nat.le_trans (ih hp0 (by omega)) (compileSubst_skips_mono_snoc prev g k1 false)
    exact hk_skip P.gates hnP hk1
  have hmw : (mapWire st.map P.out2).wf st.emitted.len := by
    cases ho : P.out2 with
    | const _ => trivial
    | var _ => trivial
    | gate idx => have hw := P.wf_out2; rw [ho] at hw; exact hmwf idx hw
  let M : Circuit 3 := ⟨st.emitted, mapWire st.map P.out2, hewf, hmw⟩
  have hMev : M.eval = threshold 3 2 := by
    funext x
    have hsubst_eq : M.eval x = evalWire (evalSeqSubst P.gates k1 false x) x P.out2 := by
      rw [Circuit.eval]; dsimp only [M]
      cases ho : P.out2 with
      | const _ => rfl
      | var _ => rfl
      | gate idx => have hw := P.wf_out2; rw [ho] at hw; exact hmev idx hw x
    rw [hsubst_eq]
    by_cases hx3 : weight x = 3
    · -- x = 111: by monotonicity of M and M(pairVert 0 1) = MAJ_3(pairVert 0 1) = true!
      have h01_ne : (0 : Fin 3) ≠ 1 := by decide
      have hex : Ble (pairVert 0 1) x := by
        intro i _
        cases hxi : x i
        · exfalso
          have hlt : weight x < 3 := by
            have hle_sub : ∀ (l : List (Fin 3)), i ∈ l → (l.filter x).length < l.length := by
              intro l hl
              induction l with
              | nil => cases hl
              | cons a t ih =>
                simp only [List.mem_cons] at hl
                rcases hl with rfl | ht
                · simp only [List.filter_cons, hxi, Bool.false_eq_true, ↓reduceIte, List.length_cons]
                  have := List.length_filter_le x t; omega
                · have := ih ht
                  cases hxa : x a
                  · simp only [List.filter_cons, hxa, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
                  · simp only [List.filter_cons, hxa, ↓reduceIte, List.length_cons]; omega
            have := hle_sub (allFins 3) (mem_allFins i)
            rw [length_allFins] at this
            exact this
          omega
        · rfl
      have hp01_val : evalSeq P.gates (pairVert 0 1) k1 = false := by
        have := congrFun hev1 (pairVert 0 1)
        simpa [PairCircuit.eval1, hout1, evalWire, threshold, weight_pairVert h01_ne] using this
      have hMp01 : evalWire (evalSeqSubst P.gates k1 false (pairVert 0 1)) (pairVert 0 1) P.out2 = true := by
        have hfun := funext (evalSeqSubst_eq_evalSeq_of_eq P.gates (pairVert 0 1) hp01_val)
        rw [hfun]
        have := congrFun hev2 (pairVert 0 1)
        simpa [PairCircuit.eval2, maj3_pairVert h01_ne] using this
      simp only [threshold, hx3, show 2 ≤ 3 by omega, decide_true]
      exact evalWire_subst_mono P.gates honly P.out2 hex id hMp01
    · have hk1_false : evalSeq P.gates x k1 = false := by
        have := congrFun hev1 x
        have hle := weight_le x
        simp only [PairCircuit.eval1, hout1, evalWire, threshold] at this
        rw [this]; exact decide_eq_false (by omega)
      have hfun := funext (evalSeqSubst_eq_evalSeq_of_eq P.gates x hk1_false)
      rw [hfun]
      exact congrFun hev2 x
  have hle := monoCircuitSize_le M hMev he0
  have hmaj := maj3_monoCircuitSize_ge_four
  have hbin' : M.binSize + st.skips = P.binSize := hbin
  omega

/-- **Theorem 4 Corollary (`xor3_one_not_circuit_ge_seven`)**:
    `C^(1)(XOR_3) ≥ 7` (strictly exceeding `C_{U_2}(XOR_3) = 6`). -/
theorem xor3_one_not_circuit_ge_seven :
    7 ≤ circuitSizeOneNot (xorN 3) := by
  have hsym : ∀ x : Vert 3, xorN 3 x = (fun k => decide (k % 2 = 1)) (weight x) := fun _ => rfl
  have hf_ct : ChainTight (xorN 3) 1 := by
    have h := symmetric_chainTight (w := fun k => decide (k % 2 = 1)) hsym
    rwa [prefixDrops_xor] at h
  have h0 : xorN 3 (zeroVert 3) = false := by simp [xorN, weight_zeroVert]
  have h1 : xorN 3 (oneVert 3) = true := by simp [xorN, weight_oneVert]
  have hbound := one_not_circuit_ge_two_of_zero_one hf_ct h0 h1
  -- Identify ρ_0(XOR_3) = T_1^3, δ_1(XOR_3) = T_2^3, ρ_1(XOR_3) = T_3^3!
  have hphi : ∀ x : Vert 3, potential (xorN 3) hf_ct x = weight x / 2 := by
    intro x
    have hpot := symmetric_potential (w := fun k => decide (k % 2 = 1)) hsym x
    rcases exists_mpath_from_zero x with ⟨p⟩
    rw [← potential_eq_drops hf_ct p, potential_eq_drops (symmetric_chainTight (w := fun k => decide (k % 2 = 1)) hsym) p, hpot, prefixDrops_xor]
  have hrho0 : rhoFn (xorN 3) hf_ct 0 = threshold 3 1 := by
    funext x
    simp only [rhoFn, threshold, xorN, hphi x]
    have hle := weight_le x
    have : weight x = 0 ∨ weight x = 1 ∨ weight x = 2 ∨ weight x = 3 := by omega
    rcases this with h | h | h | h <;> simp [h]
  have hdelta1 : deltaFn (xorN 3) hf_ct 1 = threshold 3 2 := by
    funext x
    simp only [deltaFn, threshold, hphi x]
    have hle := weight_le x
    have : weight x = 0 ∨ weight x = 1 ∨ weight x = 2 ∨ weight x = 3 := by omega
    rcases this with h | h | h | h <;> simp [h]
  have hrho1 : rhoFn (xorN 3) hf_ct 1 = threshold 3 3 := by
    funext x
    simp only [rhoFn, threshold, xorN, hphi x]
    have hle := weight_le x
    have : weight x = 0 ∨ weight x = 1 ∨ weight x = 2 ∨ weight x = 3 := by omega
    rcases this with h | h | h | h <;> simp [h]
  rw [hrho0, hdelta1, hrho1] at hbound
  have h5a := pair_t1_maj3_ge_five
  have h5b := pair_t3_maj3_ge_five
  omega

end NegationTightFormulas
