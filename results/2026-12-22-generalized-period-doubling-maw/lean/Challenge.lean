module

public import Mathlib

@[expose] public section

/-!
# Minimal Absent Words of Generalized Period-Doubling Words (Challenge)

This module contains the self-contained mathematical specification for the
four headline theorems characterizing minimal absent words (MAWs) of the
generalized period-doubling word `w k n = nu k (n + 1) % 2` for `k ≥ 2`:
the three-family structural classification, the lifted-family bijection and
cardinality recurrence, and the closed-form count via `phi` and the `k`-free
core `core`.
-/

namespace P93

def nu (k : ℕ) (x : ℕ) : ℕ :=
  if _h : x > 0 ∧ k ∣ x ∧ k ≥ 2 then nu k (x / k) + 1 else 0
termination_by x
decreasing_by
  obtain ⟨hx, _, hk⟩ := _h
  exact Nat.div_lt_self hx (by omega)

def w (k n : ℕ) : ℕ := nu k (n+1) % 2

def FactAt (k L : ℕ) (u : Fin L → ℕ) (p : ℕ) : Prop := ∀ t : Fin L, w k (p + t.val) = u t

def Fact (k L : ℕ) (u : Fin L → ℕ) : Prop := ∃ p, FactAt k L u p

def twoEndsWord (L : ℕ) : Fin L → ℕ := fun t => if t.val = 0 ∨ t.val = L-1 then 1 else 0

def dropFirst {L : ℕ} (u : Fin L → ℕ) (h : 1 ≤ L) : Fin (L-1) → ℕ :=
  fun t => u ⟨t.val + 1, by have := t.isLt; omega⟩

def dropLast {L : ℕ} (u : Fin L → ℕ) (h : 1 ≤ L) : Fin (L-1) → ℕ :=
  fun t => u ⟨t.val, by have := t.isLt; omega⟩

def IsMAW (k L : ℕ) (u : Fin L → ℕ) (h : 1 ≤ L) : Prop :=
  ¬ Fact k L u ∧ Fact k (L-1) (dropFirst u h) ∧ Fact k (L-1) (dropLast u h)

def liftLen (k m : ℕ) : ℕ := 1 + k*(m-1)

def sigmaVal (k m : ℕ) (β : Fin m → ℕ) (t : ℕ) : ℕ :=
  if h : k ∣ t ∧ t / k < m then 1 - β ⟨t / k, h.2⟩ else 0

def sigmaWord (k m : ℕ) (β : Fin m → ℕ) : Fin (liftLen k m) → ℕ :=
  fun t => sigmaVal k m β t.val

def core (k t : ℕ) : ℕ :=
  if _h : 2 ≤ k ∧ 0 < t ∧ k ∣ t then core k (t / k) else t
termination_by t
decreasing_by
  obtain ⟨_, ht, _⟩ := _h
  exact Nat.div_lt_self ht (by omega)

def phi (k j : ℕ) : ℕ :=
  if j = 2*k - 1 then 2 else if 2 ≤ j ∧ j ≤ 2*k - 2 then 1 else 0

def zeroWord (L : ℕ) : Fin L → ℕ := fun _ => 0

def MAWset (k L : ℕ) (h : 1 ≤ L) : Set (Fin L → ℕ) := {u | IsMAW k L u h}

def onesWord (m : ℕ) : Fin m → ℕ := fun _ => 1

noncomputable def mawCard (k L : ℕ) : ℕ :=
  if h : 1 ≤ L then (MAWset k L h).ncard else 0

/-- Structural classification: every minimal absent word of `p_k` of length `L ≥ 2`
    belongs to one of three families (`0^{2k}`, `10^{L-2}1`, or a `σ_k`-lift of a
    non-all-ones MAW of length `m ≥ 2`). -/
theorem maw_three_families_thm (k L : ℕ) (hk : 2 ≤ k) (hL : 2 ≤ L) (h : 1 ≤ L)
    (u : Fin L → ℕ) :
    u ∈ MAWset k L h ↔
      (u = zeroWord L ∧ L = 2*k) ∨
      (u = twoEndsWord L ∧ L ≤ 2*k ∧ L ≠ k+1) ∨
      (∃ (m : ℕ) (hm2 : 2 ≤ m) (β : Fin m → ℕ) (hLift : liftLen k m = L),
        β ∈ MAWset k m (by omega) ∧ β ≠ onesWord m ∧
        ∀ t : Fin L, u t = sigmaWord k m β (Fin.cast hLift.symm t)) := by
  sorry

/-- Closed-form cardinality: for all `k ≥ 2` and `L ≥ 3`,
    `|ℳ_L| = φ_k(core_k(L - 1))`. -/
theorem closed_form_general_thm (k : ℕ) (hk : 2 ≤ k) :
    ∀ L, 3 ≤ L → mawCard k L = phi k (core k (L - 1)) := by
  sorry

/-- Lifted-family characterization: a word of length `liftLen k m = 1 + k(m - 1)`
    is a MAW of `p_k` iff it is `sigmaWord k m β` for a MAW `β ≠ 1^m` of length `m`. -/
theorem mawset_lift_iff_thm (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m)
    (u : Fin (liftLen k m) → ℕ) :
    u ∈ MAWset k (liftLen k m) (by unfold liftLen; omega) ↔
      ∃ (β : Fin m → ℕ), β ∈ MAWset k m (by omega) ∧ β ≠ onesWord m ∧
        u = sigmaWord k m β := by
  sorry

/-- Cardinality recurrence under lifting:
    `|ℳ_{1 + k(m - 1)}| = |ℳ_m| - (if m = 2 then 1 else 0)`. -/
theorem mawset_ncard_lift_thm (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) :
    (MAWset k (liftLen k m) (by unfold liftLen; omega)).ncard =
      (MAWset k m (by omega)).ncard - (if m = 2 then 1 else 0) := by
  sorry

end P93
