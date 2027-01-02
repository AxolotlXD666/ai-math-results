module

public import Problems.P95

public section

/-!
# Antipalindromic Factors of Zimin Words under Arbitrary Alphabet Involutions (Solution)

Supplies complete, zero-`sorry`, zero-`native_decide` proofs for all four
headline theorems declared in `Challenge.lean`, importing the full development
from `Problems.P95`.
-/

namespace P95

theorem main_classification_thm (τ : Nat → Nat) (k : Nat) (hk : 2 ≤ k)
    (hτ : ∀ x, τ (τ x) = x) (hbk : ∀ x, x ≤ k → τ x ≤ k)
    (hbp : ∀ x, 1 ≤ x → x ≤ k → 1 ≤ τ x) :
    (τ 1 = 1 ∧ ∀ i l, 1 ≤ i → 1 ≤ l → i + l - 1 ≤ 2^k - 1 → ¬ APAt τ i l) ∨
    (τ 1 ≠ 1 ∧ let j := 2^(τ 1 - 1)
      APAt τ (j - 1) 2 ∧ APAt τ j 2 ∧
      (∀ i l, 1 ≤ i → 1 ≤ l → i + l - 1 ≤ 2^k - 1 → APAt τ i l →
        l = 2 ∧ ((entry i = 1 ∧ entry (i+1) = τ 1) ∨
                 (entry i = τ 1 ∧ entry (i+1) = 1)))) :=
  main_classification τ k hk hτ hbk hbp

theorem main_set_thm (τ : Nat → Nat) (k : Nat) (hk : 2 ≤ k)
    (hτ : ∀ x, τ (τ x) = x) (hbk : ∀ x, x ≤ k → τ x ≤ k)
    (hbp : ∀ x, 1 ≤ x → x ≤ k → 1 ≤ τ x) :
    (τ 1 = 1 ∧ ∀ u, ¬ (Occurs k u ∧ AntiPalList τ u)) ∨
    (τ 1 ≠ 1 ∧ ∀ u, Occurs k u ∧ AntiPalList τ u ↔ u = [1, τ 1] ∨ u = [τ 1, 1]) :=
  main_set τ k hk hτ hbk hbp

theorem corollary_ab_thm (i l : Nat) (hi : 1 ≤ i) (hl : 1 ≤ l)
    (hb : i + l - 1 ≤ 2^2 - 1) (h : APAt tauAB i l) :
    l = 2 ∧ ((entry i = 1 ∧ entry (i+1) = 2) ∨
             (entry i = 2 ∧ entry (i+1) = 1)) :=
  corollary_ab i l hi hl hb h

theorem corollary_ab_exists_thm :
    (∃ j, j = 2^(2 - 1) ∧ APAt tauAB (j - 1) 2 ∧ APAt tauAB j 2) :=
  corollary_ab_exists

end P95
