module

public import Problems.P87

public section

/-!
# Minimal Absent Words of the Period-Doubling Word (Solution)

Supplies complete, zero-`sorry`, zero-`native_decide` proofs for all four
headline theorems declared in `Challenge.lean`, importing the full development
from `Problems.P87`.
-/

namespace P87

open P93

theorem maw_length_set_thm (L : ℕ) (hL : 2 ≤ L) :
    (P93.MAWset 2 L (by omega)).Nonempty ↔ (L = 2 ∨ ∃ e, L = 3 * 2^e + 1) :=
  maw_length_set L hL

theorem maw_card_two_thm : (P93.MAWset 2 2 (by norm_num)).ncard = 1 :=
  maw_card_two

theorem maw_card_Lk_thm (e : ℕ) :
    (P93.MAWset 2 (3 * 2^e + 1) (by omega)).ncard = 2 :=
  maw_card_Lk e

theorem maw_recursion_thm (m : ℕ) (hm : 2 ≤ m) (u : Fin (P93.liftLen 2 m) → ℕ) :
    u ∈ P93.MAWset 2 (P93.liftLen 2 m) (by unfold P93.liftLen; omega) ↔
      ∃ β : Fin m → ℕ, β ∈ P93.MAWset 2 m (by omega) ∧ β ≠ P93.onesWord m ∧
        u = P93.sigmaWord 2 m β :=
  maw_recursion m hm u

end P87
