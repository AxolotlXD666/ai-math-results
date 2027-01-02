module

@[expose] public section

/-!
# Four New Narrow Admissible $k$-Tuple Upper Bounds (Challenge)

Self-contained, Mathlib-free Lean 4 specification of the four narrow admissible
$k$-tuple upper bounds ($k = 1473, 3098, 3097, 3096$):
- $H(1473) \le 12060$,
- $H(3098) \le 27578$,
- $H(3097) \le 27570$,
- $H(3096) \le 27562$.
-/

namespace NarrowAdmissible

/-- Standard textbook definition of a prime natural number. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- A finite list `H` of natural numbers is admissible if for every prime `p`,
    some residue class `r < p` is avoided modulo `p` by all elements of `H`. -/
def IsAdmissible (H : List Nat) : Prop :=
  ∀ p : Nat, IsPrime p → ∃ r : Nat, r < p ∧ ∀ h ∈ H, h % p ≠ r

/-- Strict monotonicity of a list of natural numbers. -/
def IsStrictlyIncreasing (H : List Nat) : Prop :=
  H.Pairwise (· < ·)

/-- **New World Record ($k = 1473$)**: $H(1473) \le 12060$. -/
theorem narrow_admissible_1473_thm :
    ∃ H : List Nat,
      H.length = 1473 ∧
      IsStrictlyIncreasing H ∧
      H.head? = some 0 ∧
      H.getLast? = some 12060 ∧
      IsAdmissible H := by
  sorry

/-- **New World Record ($k = 3098$)**: $H(3098) \le 27578$. -/
theorem narrow_admissible_3098_thm :
    ∃ H : List Nat,
      H.length = 3098 ∧
      IsStrictlyIncreasing H ∧
      H.head? = some 0 ∧
      H.getLast? = some 27578 ∧
      IsAdmissible H := by
  sorry

/-- **New World Record ($k = 3097$)**: $H(3097) \le 27570$. -/
theorem narrow_admissible_3097_thm :
    ∃ H : List Nat,
      H.length = 3097 ∧
      IsStrictlyIncreasing H ∧
      H.head? = some 0 ∧
      H.getLast? = some 27570 ∧
      IsAdmissible H := by
  sorry

/-- **New World Record ($k = 3096$)**: $H(3096) \le 27562$. -/
theorem narrow_admissible_3096_thm :
    ∃ H : List Nat,
      H.length = 3096 ∧
      IsStrictlyIncreasing H ∧
      H.head? = some 0 ∧
      H.getLast? = some 27562 ∧
      IsAdmissible H := by
  sorry

end NarrowAdmissible
