module

public import Problems.P94

public section

/-!
# Factor Period Profiles of $\nu_2$-Toeplitz Words (Solution)

Supplies complete, zero-`sorry`, zero-`native_decide` proofs for all six
headline theorems declared in `Challenge.lean`, importing the full development
from `Problems.P94`.
-/

namespace P94

theorem theorem1_thm (f : Nat → Nat) (p : Nat)
    (hp : p ≠ 0) (hB : ∀ u, 1 ≤ u → Bset f (nu2 p) u) :
    HasPeriodLen f p (p + 2^nu2 p - 1) ∧
      ∀ l, HasPeriodLen f p l → l ≤ p + 2^nu2 p - 1 :=
  theorem1 f p hp hB

theorem theorem2_thm (f : Nat → Nat) (p : Nat)
    (hp : p ≠ 0) (hB : ∀ u, Bset f (nu2 p) u ↔ u % 2 = 1) :
    HasPeriodLen f p (p + 3 * 2^nu2 p - 1) ∧
      ∀ l, HasPeriodLen f p l → l ≤ p + 3 * 2^nu2 p - 1 :=
  theorem2 f p hp hB

theorem theorem3_period_thm (f : Nat → Nat) (p : Nat) (hp : p ≠ 0)
    (hB : ∀ u, ¬ Bset f (nu2 p) u) :
    ∀ j, 1 ≤ j → c f (j + 2^nu2 p) = c f j :=
  theorem3_period f p hp hB

theorem CE_L2_eq_7_thm :
    (∃ i, 1 ≤ i ∧ PeriodAt f3 2 i 7) ∧
    (∀ l, (∃ i, 1 ≤ i ∧ PeriodAt f3 2 i l) → l ≤ 7) :=
  CE_L2_eq_7

theorem CE_L6_eq_9_thm :
    (∃ i, 1 ≤ i ∧ PeriodAt f3 6 i 9) ∧
    (∀ l, (∃ i, 1 ≤ i ∧ PeriodAt f3 6 i l) → l ≤ 9) :=
  CE_L6_eq_9

theorem CE_no_uniform_g_thm :
    ¬ ∃ g : Nat → Nat, g 1 = 5 ∧ g 1 = 3 :=
  CE_no_uniform_g

end P94
