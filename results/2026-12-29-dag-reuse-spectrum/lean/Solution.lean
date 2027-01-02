module

public import DagReuseSpectrum

public section

/-!
# Exact General DAG Boolean Circuit Complexity and the Wire-Split Reuse Spectrum (Solution)

Supplies complete, zero-`sorry`, zero-`native_decide` proofs for all seven
headline theorems declared in `Challenge.lean`.
-/

namespace DagReuseSpectrum

theorem Circuit.exists_deadFree_thm (C : Circuit B n) (hnc : ¬ IsConstant C.eval) :
    ∃ C' : Circuit B n,
      C'.eval = C.eval ∧
      C'.size ≤ C.size ∧
      C'.reuse ≤ C.reuse ∧
      C'.IsDeadFree :=
  C.exists_deadFree hnc

theorem Circuit.euler_wire_split_thm (C : Circuit B n) (hdf : C.IsDeadFree) :
    C.size + 1 = C.W_in + C.reuse :=
  C.euler_wire_split hdf

theorem universal_reuse_lifting_circuit_thm {B : Basis} {n m : Nat} (hm : 0 < m)
    (f : (Fin n → Bool) → Bool) (hf_nc : ¬ IsConstant f)
    (g : (Fin m → Bool) → Bool) (hg_dep : DependsOnAll g)
    (hBm : B = .Bm → IsMonotone g)
    (C : Circuit B (n * m)) (heval : C.eval = comp f g) :
    ∃ C' : Circuit B n,
      C'.eval = f ∧
      C'.reuse ≤ C.reuse ∧
      C'.IsDeadFree ∧
      m * (C'.size + 1) ≤ C.size + 1 + (m - 1) * C.reuse :=
  universal_reuse_lifting_circuit hm f hf_nc g hg_dep hBm C heval

theorem universal_reuse_lifting_thm {B : Basis} {n m R : Nat} (hm : 0 < m)
    (f : (Fin n → Bool) → Bool) (hf_nc : ¬ IsConstant f)
    (g : (Fin m → Bool) → Bool) (hg_dep : DependsOnAll g)
    (hBm : B = .Bm → IsMonotone g)
    (hexF : ∀ r, r ≤ R → ∃ s, HasCircuit B (some r) f s)
    (hexFG : ∃ s, HasCircuit B (some R) (comp f g) s)
    (Bnd : Nat)
    (hBnd : ∀ r (hr : r ≤ R), Bnd + (m - 1) * r ≤ m * (circuitSize B (some r) f (hexF r hr) + 1) - 1) :
    Bnd ≤ circuitSize B (some R) (comp f g) hexFG :=
  universal_reuse_lifting hm f hf_nc g hg_dep hBm hexF hexFG Bnd hBnd

theorem Circuit.restrict_drop_1_thm (C : Circuit B n) (x : Fin n) (ε : Bool)
    (hnc : ¬ IsConstant (fun α => C.eval (fun v => if v == x then ε else α v)))
    (g1 : Nat) (hg1 : g1 < C.gates.length) (hu1 : C.gates[g1].usesVar x) :
    ∃ C' : Circuit B n,
      (∀ α, C'.eval α = C.eval (fun v => if v == x then ε else α v)) ∧
      C'.size + 1 ≤ C.size :=
  C.restrict_drop_1 x ε hnc g1 hg1 hu1

theorem Circuit.restrict_drop_2_thm (C : Circuit B n) (x : Fin n) (ε : Bool)
    (hnc : ¬ IsConstant (fun α => C.eval (fun v => if v == x then ε else α v)))
    (g1 g2 : Nat) (hg1 : g1 < C.gates.length) (hg2 : g2 < C.gates.length) (hne : g1 ≠ g2)
    (hu1 : C.gates[g1].usesVar x) (hu2 : C.gates[g2].usesVar x) :
    ∃ C' : Circuit B n,
      (∀ α, C'.eval α = C.eval (fun v => if v == x then ε else α v)) ∧
      C'.size + 2 ≤ C.size :=
  C.restrict_drop_2 x ε hnc g1 g2 hg1 hg2 hne hu1 hu2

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
      C'.size + 3 ≤ C.size :=
  C.restrict_drop_3 x ε c hnc g1 g2 h hg1 hg2 hh h12 h13 h23 hblk hu2 huh

end DagReuseSpectrum
