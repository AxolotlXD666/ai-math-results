module

public import NarrowAdmissible

public section

/-!
# Four New Narrow Admissible $k$-Tuple Upper Bounds (Solution)

Supplies complete, zero-`sorry`, zero-`native_decide`, Mathlib-free proofs for
all four headline theorems declared in `Challenge.lean` by delegating to
`NarrowAdmissible`.
-/

namespace NarrowAdmissible

theorem narrow_admissible_1473_thm :
    ∃ H : List Nat,
      H.length = 1473 ∧
      IsStrictlyIncreasing H ∧
      H.head? = some 0 ∧
      H.getLast? = some 12060 ∧
      IsAdmissible H :=
  narrow_admissible_1473

theorem narrow_admissible_3098_thm :
    ∃ H : List Nat,
      H.length = 3098 ∧
      IsStrictlyIncreasing H ∧
      H.head? = some 0 ∧
      H.getLast? = some 27578 ∧
      IsAdmissible H :=
  narrow_admissible_3098

theorem narrow_admissible_3097_thm :
    ∃ H : List Nat,
      H.length = 3097 ∧
      IsStrictlyIncreasing H ∧
      H.head? = some 0 ∧
      H.getLast? = some 27570 ∧
      IsAdmissible H :=
  narrow_admissible_3097

theorem narrow_admissible_3096_thm :
    ∃ H : List Nat,
      H.length = 3096 ∧
      IsStrictlyIncreasing H ∧
      H.head? = some 0 ∧
      H.getLast? = some 27562 ∧
      IsAdmissible H :=
  narrow_admissible_3096

end NarrowAdmissible
