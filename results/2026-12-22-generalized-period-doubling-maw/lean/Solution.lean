module

public import Problems.P93

public section

/-!
# Minimal Absent Words of Generalized Period-Doubling Words (Solution)

Supplies complete, zero-`sorry`, zero-`native_decide` proofs for all four
headline theorems declared in `Challenge.lean`, importing the full development
from `Problems.P93`.
-/

namespace P93

theorem maw_three_families_thm (k L : ℕ) (hk : 2 ≤ k) (hL : 2 ≤ L) (h : 1 ≤ L)
    (u : Fin L → ℕ) :
    u ∈ MAWset k L h ↔
      (u = zeroWord L ∧ L = 2*k) ∨
      (u = twoEndsWord L ∧ L ≤ 2*k ∧ L ≠ k+1) ∨
      (∃ (m : ℕ) (hm2 : 2 ≤ m) (β : Fin m → ℕ) (hLift : liftLen k m = L),
        β ∈ MAWset k m (by omega) ∧ β ≠ onesWord m ∧
        ∀ t : Fin L, u t = sigmaWord k m β (Fin.cast hLift.symm t)) :=
  maw_three_families k L hk hL h u

theorem closed_form_general_thm (k : ℕ) (hk : 2 ≤ k) :
    ∀ L, 3 ≤ L → mawCard k L = phi k (core k (L - 1)) :=
  closed_form_general k hk

theorem mawset_lift_iff_thm (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m)
    (u : Fin (liftLen k m) → ℕ) :
    u ∈ MAWset k (liftLen k m) (by unfold liftLen; omega) ↔
      ∃ (β : Fin m → ℕ), β ∈ MAWset k m (by omega) ∧ β ≠ onesWord m ∧
        u = sigmaWord k m β :=
  mawset_lift_iff k m hk hm u

theorem mawset_ncard_lift_thm (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) :
    (MAWset k (liftLen k m) (by unfold liftLen; omega)).ncard =
      (MAWset k m (by omega)).ncard - (if m = 2 then 1 else 0) :=
  mawset_ncard_lift k m hk hm

end P93
