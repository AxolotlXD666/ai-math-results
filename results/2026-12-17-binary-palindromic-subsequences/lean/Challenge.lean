module

public import Mathlib

@[expose] public section

/-!
# Maximum Number of Distinct Palindromic Subsequences of a Binary Word (Challenge)

This module contains the self-contained mathematical specification for the six
headline theorems on the maximum number `M(n)` of distinct non-empty palindromic
subsequences of a binary word of length `n`, the full classification of extremal
words (`Alt` or `CDp`), and the pointwise anchor-count refinement against the
Fibonacci-min triangle `T(r, k) = F_{min(k, r - k) + 2}` (OEIS A204026 / A238374).
-/

namespace PalindromicSubsequences

open List

abbrev F (k : Nat) : Nat := Nat.fib k

def N (k : Nat) : Nat := F (k / 2 + 2)

def A (K : Nat) : Nat := ∑ t ∈ Finset.range (K + 1), N t

def IsPal (p : List Bool) : Bool := decide (p.reverse = p)

def isPalPred (p : List Bool) : Bool := IsPal p && !p.isEmpty

def PS (w : List Bool) : Finset (List Bool) :=
  (w.sublists.filter isPalPred).toFinset

def SP (w : List Bool) : Nat := (PS w).card

def wordOf (n c : Nat) : List Bool := (List.range n).map (fun i => (c / 2 ^ i) % 2 == 1)

def allWords (n : Nat) : List (List Bool) := (List.range (2 ^ n)).map (wordOf n)

def M (n : Nat) : Nat := ((allWords n).toFinset).sup SP

def Alt : List Bool → Prop
  | [] => True
  | [_] => True
  | (a :: b :: t) => (a ≠ b ∧ Alt (b :: t))

def CDp (w : List Bool) : Prop := ∃ h, Alt h ∧ h ≠ [] ∧ w = h ++ h.reverse

def T (r k : Nat) : Nat := F (min k (r - k) + 2)

def firstPos (c : Bool) (w : List Bool) : Nat := w.idxOf c

def lastPos (c : Bool) (w : List Bool) : Nat := w.length - 1 - w.reverse.idxOf c

def innerWin (c : Bool) (w : List Bool) : List Bool :=
  (w.drop (firstPos c w + 1)).take (lastPos c w - firstPos c w - 1)

def anchor (w : List Bool) (p : List Bool) : Nat :=
  match p with
  | [] => 0
  | [c] => firstPos c w
  | [c, _] => lastPos c w
  | c :: d :: e :: t =>
      let q := (d :: e :: t).take ((c :: d :: e :: t).length - 2)
      firstPos c w + 1 + anchor (innerWin c w) q
termination_by p.length
decreasing_by
  simp_wf

def C (w : List Bool) (k : Nat) : Nat :=
  ((PS w).filter (fun p => anchor w p = k)).card

/-- Every binary word `w` has at most `A (w.length - 1)` distinct non-empty palindromic
    subsequences. -/
theorem main_bound_thm (w : List Bool) : SP w ≤ A (w.length - 1) := by
  sorry

/-- For every `n ≥ 1`, the maximum `M n` of `SP w` over all binary words of length `n`
    equals `A (n - 1)` (OEIS A238374). -/
theorem M_eq_thm (n : Nat) (h : 1 ≤ n) : M n = A (n - 1) := by
  sorry

/-- A non-empty binary word `w` attains `SP w = A (w.length - 1)` if and only if `w` is
    alternating (`Alt w`) or a doubled-center alternating palindrome (`CDp w`). -/
theorem attain_iff_thm (w : List Bool) (hne : w ≠ []) :
    SP w = A (w.length - 1) ↔ Alt w ∨ CDp w := by
  sorry

/-- The anchor counts `C w k` partition `PS w`, so their sum over `k < w.length` equals `SP w`. -/
theorem C_sum_eq_SP_thm (w : List Bool) :
    (∑ k ∈ Finset.range w.length, C w k) = SP w := by
  sorry

/-- Pointwise Fibonacci-min triangle bound: for every `k < w.length`,
    `C w k ≤ T (w.length - 1) k = F (min k (w.length - 1 - k) + 2)`. -/
theorem C_le_triangle_thm (w : List Bool) (k : Nat) (hk : k < w.length) :
    C w k ≤ T (w.length - 1) k := by
  sorry

/-- Pointwise equality holds for every `k < w.length` if and only if `w` is alternating
    or a doubled-center alternating palindrome. -/
theorem C_eq_triangle_iff_thm {w : List Bool} (hw : w ≠ []) :
    (∀ k < w.length, C w k = T (w.length - 1) k) ↔ Alt w ∨ CDp w := by
  sorry

end PalindromicSubsequences
