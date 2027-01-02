module

@[expose] public section

/-!
# Factor Period Profiles of $\nu_2$-Toeplitz Words (Challenge)

This module contains the self-contained mathematical specification for the six
headline theorems on factor period profiles `L_f(p)` of `ν₂`-Toeplitz words
`c f j = f (nu2 j)`: the full difference set (`L_f(p) = p + 2^t - 1`), the odd
difference set (`L_f(p) = p + 3 * 2^t - 1`), the degenerate periodic case
(`B_t = ∅`), and the counterexample boundary `f3(s) = s % 3` showing that
`L_f(p) - p` need not depend solely on `nu2 p`.
-/

namespace P94

def nu2 (n : Nat) : Nat :=
  if n = 0 then 0
  else if n % 2 = 0 then 1 + nu2 (n / 2) else 0
termination_by n

def c (f : Nat → Nat) (j : Nat) : Nat := f (nu2 j)

def Bset (f : Nat → Nat) (t u : Nat) : Prop := f (t + u) ≠ f t

def PeriodAt (f : Nat → Nat) (p i l : Nat) : Prop :=
  ∀ k, k + p < l → c f (i + k) = c f (i + k + p)

def HasPeriodLen (f : Nat → Nat) (p l : Nat) : Prop :=
  ∃ i, 1 ≤ i ∧ PeriodAt f p i l

def f3 (s : Nat) : Nat := s % 3

/-- Theorem 1 (Full difference set): if `f(t + u) ≠ f(t)` for all `u ≥ 1` where
    `t = nu2 p`, then the maximum length of a factor of `c f` with period `p` is
    exactly `p + 2^t - 1`. -/
theorem theorem1_thm (f : Nat → Nat) (p : Nat)
    (hp : p ≠ 0) (hB : ∀ u, 1 ≤ u → Bset f (nu2 p) u) :
    HasPeriodLen f p (p + 2^nu2 p - 1) ∧
      ∀ l, HasPeriodLen f p l → l ≤ p + 2^nu2 p - 1 := by
  sorry

/-- Theorem 2 (Odd difference set): if `Bset f (nu2 p) u ↔ u % 2 = 1`, then the
    maximum length of a factor of `c f` with period `p` is exactly
    `p + 3 * 2^(nu2 p) - 1`. -/
theorem theorem2_thm (f : Nat → Nat) (p : Nat)
    (hp : p ≠ 0) (hB : ∀ u, Bset f (nu2 p) u ↔ u % 2 = 1) :
    HasPeriodLen f p (p + 3 * 2^nu2 p - 1) ∧
      ∀ l, HasPeriodLen f p l → l ≤ p + 3 * 2^nu2 p - 1 := by
  sorry

/-- Theorem 3 (Degenerate case): if `Bset f (nu2 p)` is empty, then the entire
    word `c f` is `2^(nu2 p)`-periodic. -/
theorem theorem3_period_thm (f : Nat → Nat) (p : Nat) (hp : p ≠ 0)
    (hB : ∀ u, ¬ Bset f (nu2 p) u) :
    ∀ j, 1 ≤ j → c f (j + 2^nu2 p) = c f j := by
  sorry

/-- Counterexample part 1: for `f3(s) = s % 3` and period `p = 2` (`nu2 2 = 1`),
    the maximum factor length is `7` (so `L_{f3}(2) - 2 = 5`). -/
theorem CE_L2_eq_7_thm :
    (∃ i, 1 ≤ i ∧ PeriodAt f3 2 i 7) ∧
    (∀ l, (∃ i, 1 ≤ i ∧ PeriodAt f3 2 i l) → l ≤ 7) := by
  sorry

/-- Counterexample part 2: for `f3(s) = s % 3` and period `p = 6` (`nu2 6 = 1`),
    the maximum factor length is `9` (so `L_{f3}(6) - 6 = 3`). -/
theorem CE_L6_eq_9_thm :
    (∃ i, 1 ≤ i ∧ PeriodAt f3 6 i 9) ∧
    (∀ l, (∃ i, 1 ≤ i ∧ PeriodAt f3 6 i l) → l ≤ 9) := by
  sorry

/-- Counterexample conclusion: no function `g : Nat → Nat` can satisfy both
    `g 1 = 5` and `g 1 = 3`, witnessing that `L_{f3}(p) - p` does not depend
    only on `nu2 p`. -/
theorem CE_no_uniform_g_thm :
    ¬ ∃ g : Nat → Nat, g 1 = 5 ∧ g 1 = 3 := by
  sorry

end P94
