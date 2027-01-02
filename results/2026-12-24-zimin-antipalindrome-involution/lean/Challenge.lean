module

@[expose] public section

/-!
# Antipalindromic Factors of Zimin Words under Arbitrary Alphabet Involutions (Challenge)

This module contains the self-contained mathematical specification for the four
headline theorems classifying strict `τ`-antipalindromic factors of the `k`-th
Zimin word `Z_k` (`k ≥ 2`) under an arbitrary alphabet involution `τ`:
if `τ(1) = 1` there are none, and if `τ(1) ≠ 1` the set of strict
`τ`-antipalindromic factors is precisely `{[1, τ 1], [τ 1, 1]}`.
-/

namespace P94

def nu2 (n : Nat) : Nat :=
  if n = 0 then 0
  else if n % 2 = 0 then 1 + nu2 (n / 2) else 0
termination_by n

end P94

namespace P95

def entry (j : Nat) : Nat := 1 + P94.nu2 j

def APAt (τ : Nat → Nat) (i l : Nat) : Prop :=
  (∀ t, t < l → τ (entry (i+t)) ≠ entry (i+t)) ∧
  (∀ t, t < l → entry (i+t) = τ (entry (i+l-1-t)))

def tauAB (x : Nat) : Nat :=
  if x = 1 then 2 else if x = 2 then 1 else x

def FactorAt (i l : Nat) : List Nat :=
  (List.range l).map (fun t => entry (i+t))

def AntiPalList (τ : Nat → Nat) (u : List Nat) : Prop :=
  (∀ x, x ∈ u → τ x ≠ x) ∧
  ∀ t, t < u.length → ∃ a b,
    u[t]? = some a ∧ u[u.length - 1 - t]? = some b ∧ a = τ b

def Occurs (k : Nat) (u : List Nat) : Prop :=
  ∃ i l, 1 ≤ i ∧ 1 ≤ l ∧ i + l - 1 ≤ 2^k - 1 ∧ u = FactorAt i l

/-- Theorem 1.2 (Positional classification): for every `k ≥ 2` and every
    alphabet involution `τ` on `{1, ..., k}`, either `τ 1 = 1` and no strict
    `τ`-antipalindromic factor occurs in `Z_k`, or `τ 1 ≠ 1` and strict
    `τ`-antipalindromic factors occur at `j - 1` and `j` (for `j = 2^(τ 1 - 1)`)
    and every such factor has length `2` with entries `(1, τ 1)` or `(τ 1, 1)`. -/
theorem main_classification_thm (τ : Nat → Nat) (k : Nat) (hk : 2 ≤ k)
    (hτ : ∀ x, τ (τ x) = x) (hbk : ∀ x, x ≤ k → τ x ≤ k)
    (hbp : ∀ x, 1 ≤ x → x ≤ k → 1 ≤ τ x) :
    (τ 1 = 1 ∧ ∀ i l, 1 ≤ i → 1 ≤ l → i + l - 1 ≤ 2^k - 1 → ¬ APAt τ i l) ∨
    (τ 1 ≠ 1 ∧ let j := 2^(τ 1 - 1)
      APAt τ (j - 1) 2 ∧ APAt τ j 2 ∧
      (∀ i l, 1 ≤ i → 1 ≤ l → i + l - 1 ≤ 2^k - 1 → APAt τ i l →
        l = 2 ∧ ((entry i = 1 ∧ entry (i+1) = τ 1) ∨
                 (entry i = τ 1 ∧ entry (i+1) = 1)))) := by
  sorry

/-- Theorem 1.2 (Set-level classification): for every `k ≥ 2` and every alphabet
    involution `τ` on `{1, ..., k}`, the set of strict `τ`-antipalindromic
    factors of `Z_k` is empty if `τ 1 = 1`, and `{[1, τ 1], [τ 1, 1]}` otherwise. -/
theorem main_set_thm (τ : Nat → Nat) (k : Nat) (hk : 2 ≤ k)
    (hτ : ∀ x, τ (τ x) = x) (hbk : ∀ x, x ≤ k → τ x ≤ k)
    (hbp : ∀ x, 1 ≤ x → x ≤ k → 1 ≤ τ x) :
    (τ 1 = 1 ∧ ∀ u, ¬ (Occurs k u ∧ AntiPalList τ u)) ∨
    (τ 1 ≠ 1 ∧ ∀ u, Occurs k u ∧ AntiPalList τ u ↔ u = [1, τ 1] ∨ u = [τ 1, 1]) := by
  sorry

/-- Corollary 1.3 (Classification for transposition of `a = 1` and `b = 2` in `Z_2`). -/
theorem corollary_ab_thm (i l : Nat) (hi : 1 ≤ i) (hl : 1 ≤ l)
    (hb : i + l - 1 ≤ 2^2 - 1) (h : APAt tauAB i l) :
    l = 2 ∧ ((entry i = 1 ∧ entry (i+1) = 2) ∨
             (entry i = 2 ∧ entry (i+1) = 1)) := by
  sorry

/-- Corollary 1.3 (Existence of the two length-2 antipalindromic occurrences for `tauAB`). -/
theorem corollary_ab_exists_thm :
    (∃ j, j = 2^(2 - 1) ∧ APAt tauAB (j - 1) 2 ∧ APAt tauAB j 2) := by
  sorry

end P95
