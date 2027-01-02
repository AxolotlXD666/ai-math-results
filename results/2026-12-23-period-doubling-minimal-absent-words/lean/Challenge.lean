module

public import Mathlib

@[expose] public section

/-!
# Minimal Absent Words of the Period-Doubling Word (Challenge)

This module contains the self-contained mathematical specification for the
four headline theorems characterizing the minimal absent words (MAWs) of the
classical period-doubling word `p_2(n) = nu_2(n + 1) mod 2` (OEIS A096268):
the exact set of nonempty MAW lengths `{2} ∪ {3 * 2^e + 1 : e ≥ 0}`, the exact
counts `|ℳ_2| = 1` and `|ℳ_{3 * 2^e + 1}| = 2`, and the explicit lifting
recurrence.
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

def MAWset (k L : ℕ) (h : 1 ≤ L) : Set (Fin L → ℕ) := {u | IsMAW k L u h}

def onesWord (m : ℕ) : Fin m → ℕ := fun _ => 1

end P93

namespace P87

open P93

/-- The set of lengths `L ≥ 2` at which the period-doubling word admits a minimal
    absent word is precisely `{2} ∪ {3 * 2^e + 1 : e ∈ ℕ}`. -/
theorem maw_length_set_thm (L : ℕ) (hL : 2 ≤ L) :
    (P93.MAWset 2 L (by omega)).Nonempty ↔ (L = 2 ∨ ∃ e, L = 3 * 2^e + 1) := by
  sorry

/-- There is exactly one minimal absent word of length `2` (namely `11`). -/
theorem maw_card_two_thm : (P93.MAWset 2 2 (by norm_num)).ncard = 1 := by
  sorry

/-- For every `e : ℕ`, there are exactly two minimal absent words of length
    `3 * 2^e + 1`. -/
theorem maw_card_Lk_thm (e : ℕ) :
    (P93.MAWset 2 (3 * 2^e + 1) (by omega)).ncard = 2 := by
  sorry

/-- Explicit lifting recurrence: for `m ≥ 2`, the minimal absent words of length
    `2m - 1 = liftLen 2 m` are precisely the `sigmaWord 2 m`-images of MAWs of
    length `m` other than `1^m`. -/
theorem maw_recursion_thm (m : ℕ) (hm : 2 ≤ m) (u : Fin (P93.liftLen 2 m) → ℕ) :
    u ∈ P93.MAWset 2 (P93.liftLen 2 m) (by unfold P93.liftLen; omega) ↔
      ∃ β : Fin m → ℕ, β ∈ P93.MAWset 2 m (by omega) ∧ β ≠ P93.onesWord m ∧
        u = P93.sigmaWord 2 m β := by
  sorry

end P87
