module

public import NarrowAdmissibleData

@[expose] public section

/-!
# End-to-End Formal Verification of Four New Narrow Admissible $k$-Tuple Records

This file contains a completely self-contained, Mathlib-free, kernel-checked Lean 4 proof
of four new upper bounds on the minimum diameter $H(k)$ of an admissible $k$-tuple:
- $H(1473) \le 12060$ (improving Engelsma 2006 / Polymath8 `12066` by $-6$),
- $H(3096) \le 27562$ (improving Engelsma 2006 / Polymath8 `27566` by $-4$),
- $H(3097) \le 27570$ (improving Engelsma 2006 / Polymath8 `27574` by $-4$),
- $H(3098) \le 27578$ (improving Engelsma 2006 / Polymath8 `27580` by $-2$).

All theorems are proved end-to-end with zero `sorry`, zero `native_decide`, and zero
non-standard axioms. Admissibility is proved for *all* primes $p \in \mathbb{N}$:
- For $p > k$, via an explicit Lean 4 proof of the pigeonhole principle (`admissible_of_gt_length`);
- For $p = 2$, via evenness of every element in the tuple;
- For odd primes $3 \le p \le k$, via a verified `BitTree` arithmetic-progression-skip
  certificate (`admissible_of_bitTree_cert`).
-/

namespace NarrowAdmissible

open NarrowAdmissibleData

/-! ## 1. Core Definitions -/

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

/-! ## 2. Pigeonhole Principle for Large Primes ($p > |H|$) -/

private theorem filter_lt_step (L : List Nat) (n : Nat) (hn : n ∈ L) :
    (L.filter (fun x => decide (x < n))).length <
    (L.filter (fun x => decide (x < n + 1))).length := by
  induction L with
  | nil => cases hn
  | cons a t ih =>
    simp only [List.mem_cons] at hn
    simp only [List.filter_cons]
    rcases hn with rfl | ht
    · have h1 : decide (n < n) = false := by simp
      have h2 : decide (n < n + 1) = true := by simp
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hle : (t.filter (fun x => decide (x < n))).length ≤
                 (t.filter (fun x => decide (x < n + 1))).length := by
        clear ih
        induction t with
        | nil => simp
        | cons b bs ihb =>
          simp only [List.filter_cons]
          by_cases hb1 : b < n
          · have hb2 : b < n + 1 := by omega
            simp [hb1, hb2]; omega
          · by_cases hb2 : b < n + 1
            · simp [hb1, hb2]; omega
            · simp [hb1, hb2]; exact ihb
      omega
    · have ih' := ih ht
      by_cases ha1 : a < n
      · have ha2 : a < n + 1 := by omega
        simp [ha1, ha2]; omega
      · by_cases ha2 : a < n + 1
        · simp [ha1, ha2]; omega
        · simp [ha1, ha2]; exact ih'

private theorem exists_not_mem_of_filter_lt :
    ∀ (n : Nat) (L : List Nat),
      (L.filter (fun x => decide (x < n))).length < n →
      ∃ r : Nat, r < n ∧ r ∉ L
  | 0, _, h => by omega
  | n + 1, L, h => by
    by_cases hmem : n ∈ L
    · have hstep := filter_lt_step L n hmem
      have hlt : (L.filter (fun x => decide (x < n))).length < n := by omega
      obtain ⟨r, hr, hrnot⟩ := exists_not_mem_of_filter_lt n L hlt
      exact ⟨r, by omega, hrnot⟩
    · exact ⟨n, by omega, hmem⟩

private theorem filter_mod_eq (H : List Nat) (p : Nat) (hp : 0 < p) :
    (H.map (· % p)).filter (fun x => decide (x < p)) = H.map (· % p) := by
  induction H with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.filter_cons]
    have hlt : a % p < p := Nat.mod_lt a hp
    simp [hlt, ih]

/-- Pigeonhole principle: any list `H` of length `< p` automatically misses at least one
    residue class modulo `p`. -/
theorem admissible_of_gt_length (H : List Nat) (p : Nat) (hp : 0 < p) (hlen : H.length < p) :
    ∃ r : Nat, r < p ∧ ∀ h ∈ H, h % p ≠ r := by
  have hflt : ((H.map (· % p)).filter (fun x => decide (x < p))).length < p := by
    rw [filter_mod_eq H p hp, List.length_map]
    exact hlen
  obtain ⟨r, hr, hrnot⟩ := exists_not_mem_of_filter_lt p (H.map (· % p)) hflt
  refine ⟨r, hr, fun h hh heq => hrnot ?_⟩
  rw [List.mem_map]
  exact ⟨h, hh, heq⟩

/-! ## 3. Structural Invariance Lemmas (Subset, Shift, Even Scaling) -/

theorem IsAdmissible.of_subset {H H' : List Nat} (hA : IsAdmissible H)
    (hsub : ∀ x ∈ H', x ∈ H) : IsAdmissible H' := by
  intro p hp
  obtain ⟨r, hr, hne⟩ := hA p hp
  exact ⟨r, hr, fun h hh => hne h (hsub h hh)⟩

theorem IsAdmissible.shift_sub {H : List Nat} {c : Nat} (hA : IsAdmissible H)
    (hge : ∀ h ∈ H, c ≤ h) : IsAdmissible (H.map (· - c)) := by
  intro p hp
  have hp0 : 0 < p := by have := hp.1; omega
  obtain ⟨r, hr, hne⟩ := hA p hp
  let r' := (r + p - c % p) % p
  refine ⟨r', Nat.mod_lt _ hp0, ?_⟩
  intro x hx heq
  rw [List.mem_map] at hx
  obtain ⟨h, hh, rfl⟩ := hx
  have hch : c ≤ h := hge h hh
  have hcm : c % p < p := Nat.mod_lt c hp0
  have hadd : h = (h - c) + c := by omega
  have hmod : h % p = ((h - c) % p + c % p) % p := by
    conv => lhs; rw [hadd]
    exact Nat.add_mod (h - c) c p
  rw [heq] at hmod
  have hsimp : ((r + p - c % p) % p + c % p) % p = r := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1 : r + p - c % p + c % p = r + p := by omega
    rw [h1, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt hr
  rw [hsimp] at hmod
  exact hne h hh hmod

private theorem dvd_of_mod_eq_zero {d p : Nat} (h : p % d = 0) : d ∣ p :=
  ⟨p / d, by have := Nat.div_add_mod p d; omega⟩

private theorem odd_prime_mod_two {p : Nat} (hp : IsPrime p) (hne2 : p ≠ 2) : p % 2 = 1 := by
  by_cases h0 : p % 2 = 0
  · have hdvd : 2 ∣ p := dvd_of_mod_eq_zero h0
    rcases hp.2 2 hdvd with h1 | h2
    · omega
    · exact absurd h2.symm hne2
  · omega

private theorem mul_two_mod_inj {p a b : Nat} (hodd : p % 2 = 1)
    (heq : (2 * a) % p = (2 * b) % p) : a % p = b % p := by
  have hp0 : 0 < p := by omega
  let u := a % p
  let v := b % p
  have hu : u < p := Nat.mod_lt a hp0
  have hv : v < p := Nat.mod_lt b hp0
  have heq' : (2 * u) % p = (2 * v) % p := by
    have ha : (2 * a) % p = (2 * u) % p := by
      rw [Nat.mul_mod, Nat.mul_mod 2 u, Nat.mod_mod]
    have hb : (2 * b) % p = (2 * v) % p := by
      rw [Nat.mul_mod, Nat.mul_mod 2 v, Nat.mod_mod]
    rw [← ha, ← hb, heq]
  have hmod_u : (2 * u) % p = if 2 * u < p then 2 * u else 2 * u - p := by
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  have hmod_v : (2 * v) % p = if 2 * v < p then 2 * v else 2 * v - p := by
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  rw [hmod_u, hmod_v] at heq'
  change u = v
  split at heq' <;> split at heq' <;> omega

/-! ## 4. BitTree Collector and Arithmetic-Progression-Skip Certificate Soundness -/

def collectBitsAux (t : BitTree) : Nat → List Nat → List Nat
  | 0, acc => if t.test 0 then 0 :: acc else acc
  | n + 1, acc => collectBitsAux t n (if t.test (n + 1) then (n + 1) :: acc else acc)

def collectBits (t : BitTree) (L : Nat) : List Nat :=
  collectBitsAux t L []

private theorem mem_collectBitsAux (t : BitTree) :
    ∀ (n : Nat) (acc : List Nat) (x : Nat),
      x ∈ collectBitsAux t n acc → (x ≤ n ∧ t.test x = true) ∨ x ∈ acc
  | 0, acc, x, hx => by
    simp only [collectBitsAux] at hx
    split at hx
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hacc
      · exact Or.inl ⟨by omega, ‹_›⟩
      · exact Or.inr hacc
    · exact Or.inr hx
  | n + 1, acc, x, hx => by
    simp only [collectBitsAux] at hx
    have ih := mem_collectBitsAux t n _ x hx
    rcases ih with ⟨hle, htest⟩ | hacc
    · exact Or.inl ⟨by omega, htest⟩
    · split at hacc
      · simp only [List.mem_cons] at hacc
        rcases hacc with rfl | hacc'
        · exact Or.inl ⟨by omega, ‹_›⟩
        · exact Or.inr hacc'
      · exact Or.inr hacc

theorem mem_collectBits (t : BitTree) (L x : Nat) (hx : x ∈ collectBits t L) :
    x ≤ L ∧ t.test x = true := by
  rcases mem_collectBitsAux t L [] x hx with h | h
  · exact h
  · cases h

private theorem pairwise_collectBitsAux (t : BitTree) :
    ∀ (n : Nat) (acc : List Nat),
      acc.Pairwise (· < ·) → (∀ y ∈ acc, n < y) →
      (collectBitsAux t n acc).Pairwise (· < ·)
  | 0, acc, hpw, hgt => by
    simp only [collectBitsAux]
    split
    · exact List.pairwise_cons.mpr ⟨hgt, hpw⟩
    · exact hpw
  | n + 1, acc, hpw, hgt => by
    simp only [collectBitsAux]
    apply pairwise_collectBitsAux t n
    · split
      · exact List.pairwise_cons.mpr ⟨hgt, hpw⟩
      · exact hpw
    · intro y hy
      split at hy
      · simp only [List.mem_cons] at hy
        rcases hy with rfl | hy'
        · omega
        · have := hgt y hy'; omega
      · have := hgt y hy; omega

theorem collectBits_strictlyIncreasing (t : BitTree) (L : Nat) :
    IsStrictlyIncreasing (collectBits t L) :=
  pairwise_collectBitsAux t L [] List.Pairwise.nil (fun _ h => by cases h)

private theorem pairwise_map_mul_two {L : List Nat} (hpw : L.Pairwise (· < ·)) :
    (L.map (2 * ·)).Pairwise (· < ·) := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    rw [List.pairwise_cons] at hpw
    simp only [List.map_cons, List.pairwise_cons]
    refine ⟨?_, ih hpw.2⟩
    intro b hb
    rw [List.mem_map] at hb
    obtain ⟨y, hy, rfl⟩ := hb
    have := hpw.1 y hy
    omega

private theorem pairwise_map_sub {L : List Nat} {c : Nat} (hpw : L.Pairwise (· < ·))
    (hge : ∀ x ∈ L, c ≤ x) : (L.map (· - c)).Pairwise (· < ·) := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    rw [List.pairwise_cons] at hpw
    simp only [List.map_cons, List.pairwise_cons]
    have ha : c ≤ a := hge a (by simp)
    refine ⟨?_, ih hpw.2 (fun x hx => hge x (by simp [hx]))⟩
    intro b hb
    rw [List.mem_map] at hb
    obtain ⟨y, hy, rfl⟩ := hb
    have hlt := hpw.1 y hy
    omega

private theorem mem_of_mem_dropLast {L : List Nat} {x : Nat} (hx : x ∈ L.dropLast) : x ∈ L := by
  induction L with
  | nil => simp at hx
  | cons a t ih =>
    cases t with
    | nil => simp at hx
    | cons b bs =>
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b bs), List.mem_cons] at hx
      rcases hx with rfl | ht
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem a (ih ht)

private theorem pairwise_dropLast {L : List Nat} (hpw : L.Pairwise (· < ·)) :
    L.dropLast.Pairwise (· < ·) := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    cases t with
    | nil => exact List.Pairwise.nil
    | cons b bs =>
      rw [List.pairwise_cons] at hpw
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b bs), List.pairwise_cons]
      refine ⟨?_, ih hpw.2⟩
      intro y hy
      exact hpw.1 y (mem_of_mem_dropLast hy)

private theorem pairwise_drop_one {L : List Nat} (hpw : L.Pairwise (· < ·)) :
    (L.drop 1).Pairwise (· < ·) := by
  cases L with
  | nil => exact List.Pairwise.nil
  | cons a t =>
    rw [List.pairwise_cons] at hpw
    exact hpw.2

/-- Arithmetic-progression-skip checker: verifies `t.test (x + j * p) = false`
    for all `j < fuel` with `x + j * p ≤ L`. -/
def checkSkip (t : BitTree) (L p : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, x =>
    if x ≤ L then
      (!t.test x) && checkSkip t L p fuel (x + p)
    else
      true

private theorem checkSkip_sound (t : BitTree) (L p : Nat) :
    ∀ (fuel x : Nat), checkSkip t L p fuel x = true →
      ∀ j : Nat, j < fuel → x + j * p ≤ L → t.test (x + j * p) = false
  | 0, _, _, _, hj, _ => by omega
  | fuel + 1, x, hchk, j, hj, hle => by
    simp only [checkSkip] at hchk
    have hxle : x ≤ L := by omega
    rw [if_pos hxle] at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
    cases j with
    | zero =>
      simpa using hchk.1
    | succ j' =>
      have h1 : x + (j' + 1) * p = (x + p) + j' * p := by
        rw [Nat.succ_mul]; omega
      rw [h1] at hle ⊢
      exact checkSkip_sound t L p fuel (x + p) hchk.2 j' (by omega) hle

private theorem avoid_of_checkSkip {t : BitTree} {L p r m : Nat}
    (hp : 0 < p) (hr : r < p)
    (hchk : checkSkip t L p (L / p + 1) r = true)
    (hmL : m ≤ L) (htest : t.test m = true) : m % p ≠ r := by
  intro heq
  have hdecomp : r + (m / p) * p = m := by
    have h1 := Nat.div_add_mod m p
    rw [heq, Nat.mul_comm p (m / p), Nat.add_comm] at h1
    exact h1
  have hjlt : m / p < L / p + 1 := by
    have hle : m / p ≤ L / p := Nat.div_le_div_right hmL
    omega
  have hfalse := checkSkip_sound t L p (L / p + 1) r hchk (m / p) hjlt (by omega)
  rw [hdecomp] at hfalse
  rw [hfalse] at htest
  cases htest

/-- Single entry checker for certificate index `n`. -/
def checkCertEntry (t : BitTree) (L n : Nat) (e : Nat × Nat) : Bool :=
  if n < 2 then true
  else if n == 2 then e.1 == 1 && e.2 == 1
  else if e.1 == 0 then
    decide (2 ≤ e.2) && decide (e.2 < n) && (n % e.2 == 0)
  else
    decide (e.2 < n) && checkSkip t L n (L / n + 1) e.2

def checkCertAux (t : BitTree) (L : Nat) : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | n, e :: es => checkCertEntry t L n e && checkCertAux t L (n + 1) es

private theorem checkCertAux_sound (t : BitTree) (L : Nat) :
    ∀ (idx : Nat) (cs : List (Nat × Nat)) (j : Nat) (hj : j < cs.length),
      checkCertAux t L idx cs = true →
      checkCertEntry t L (idx + j) (cs[j]'hj) = true
  | _, [], _, hj, _ => by simp at hj
  | idx, e :: es, 0, _, hchk => by
    simp only [checkCertAux, Bool.and_eq_true] at hchk
    simpa using hchk.1
  | idx, e :: es, j + 1, hj, hchk => by
    simp only [checkCertAux, Bool.and_eq_true] at hchk
    have hj' : j < es.length := by simp at hj; omega
    have ih := checkCertAux_sound t L (idx + 1) es j hj' hchk.2
    have heq : idx + (j + 1) = (idx + 1) + j := by omega
    rw [heq]
    exact ih

/-- Master soundness theorem: a verified `BitTree` and prime/composite certificate implies
    `IsAdmissible` for *every* prime `p ∈ ℕ`. -/
theorem admissible_of_bitTree_cert (t : BitTree) (L : Nat) (cert : List (Nat × Nat))
    (hcert : checkCertAux t L 0 cert = true)
    (hlen : (collectBits t L).length < cert.length) :
    IsAdmissible ((collectBits t L).map (2 * ·)) := by
  intro p hp
  have hp2 : 2 ≤ p := hp.1
  have hp0 : 0 < p := by omega
  by_cases hpc : p < cert.length
  · have hentry := checkCertAux_sound t L 0 cert p hpc hcert
    simp only [Nat.zero_add] at hentry
    by_cases hpeq2 : p = 2
    · subst hpeq2
      refine ⟨1, by omega, ?_⟩
      intro h hh
      rw [List.mem_map] at hh
      obtain ⟨m, _, rfl⟩ := hh
      omega
    · have hodd : p % 2 = 1 := odd_prime_mod_two hp hpeq2
      let e := cert[p]'hpc
      change checkCertEntry t L p e = true at hentry
      simp only [checkCertEntry] at hentry
      have hnotlt2 : ¬ (p < 2) := by omega
      have hnot2 : (p == 2) = false := by simp [hpeq2]
      rw [if_neg hnotlt2, hnot2] at hentry
      simp only [Bool.false_eq_true, ↓reduceIte] at hentry
      by_cases he0 : (e.1 == 0) = true
      · rw [he0] at hentry
        simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hentry
        have hdvd : e.2 ∣ p := dvd_of_mod_eq_zero hentry.2
        rcases hp.2 e.2 hdvd with h1 | h2
        · omega
        · omega
      · rw [if_neg he0] at hentry
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hentry
        obtain ⟨hrlt, hskip⟩ := hentry
        refine ⟨(2 * e.2) % p, Nat.mod_lt _ hp0, ?_⟩
        intro h hh heq
        rw [List.mem_map] at hh
        obtain ⟨m, hm, rfl⟩ := hh
        obtain ⟨hmL, hmtest⟩ := mem_collectBits t L m hm
        have hminj := mul_two_mod_inj hodd heq
        rw [Nat.mod_eq_of_lt hrlt] at hminj
        exact avoid_of_checkSkip hp0 hrlt hskip hmL hmtest hminj
  · apply admissible_of_gt_length
    · exact hp0
    · rw [List.length_map]; omega

/-! ## 5. Concrete Witness Tuples and End-to-End World-Record Theorems -/

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

def H1473 : List Nat := (collectBits tree1473 L1473).map (2 * ·)
def H3098 : List Nat := (collectBits tree3098 L3098).map (2 * ·)
def H3097 : List Nat := H3098.dropLast
def H3096 : List Nat := (H3098.drop 1).dropLast.map (· - 8)

private theorem cert1473_ok : checkCertAux tree1473 L1473 0 cert1473 = true := by rfl
private theorem len1473_ok : H1473.length = 1473 := by rfl
private theorem head1473_ok : H1473.head? = some 0 := by rfl
private theorem last1473_ok : H1473.getLast? = some 12060 := by rfl
private theorem cert1473_len : cert1473.length = 1474 := by rfl

/-- **New World Record ($k = 1473$)**: $H(1473) \le 12060$, strictly improving
    Engelsma's 2006 / Polymath8 record `12066` by $-6$. -/
theorem narrow_admissible_1473 :
    ∃ H : List Nat,
      H.length = 1473 ∧
      IsStrictlyIncreasing H ∧
      H.head? = some 0 ∧
      H.getLast? = some 12060 ∧
      IsAdmissible H := by
  refine ⟨H1473, len1473_ok, pairwise_map_mul_two (collectBits_strictlyIncreasing tree1473 L1473),
          head1473_ok, last1473_ok, ?_⟩
  apply admissible_of_bitTree_cert tree1473 L1473 cert1473 cert1473_ok
  have h1 : (collectBits tree1473 L1473).length = 1473 := by
    have := len1473_ok
    unfold H1473 at this
    rw [List.length_map] at this
    exact this
  rw [h1, cert1473_len]; omega

private theorem cert3098_ok : checkCertAux tree3098 L3098 0 cert3098 = true := by rfl
private theorem len3098_ok : H3098.length = 3098 := by rfl
private theorem head3098_ok : H3098.head? = some 0 := by rfl
private theorem last3098_ok : H3098.getLast? = some 27578 := by rfl
private theorem cert3098_len : cert3098.length = 3099 := by rfl

private theorem H3098_admissible : IsAdmissible H3098 := by
  apply admissible_of_bitTree_cert tree3098 L3098 cert3098 cert3098_ok
  have h1 : (collectBits tree3098 L3098).length = 3098 := by
    have := len3098_ok
    unfold H3098 at this
    rw [List.length_map] at this
    exact this
  rw [h1, cert3098_len]; omega

private theorem H3098_inc : IsStrictlyIncreasing H3098 :=
  pairwise_map_mul_two (collectBits_strictlyIncreasing tree3098 L3098)

/-- **New World Record ($k = 3098$)**: $H(3098) \le 27578$, strictly improving
    Engelsma's 2006 / Polymath8 record `27580` by $-2$. -/
theorem narrow_admissible_3098 :
    ∃ H : List Nat,
      H.length = 3098 ∧
      IsStrictlyIncreasing H ∧
      H.head? = some 0 ∧
      H.getLast? = some 27578 ∧
      IsAdmissible H :=
  ⟨H3098, len3098_ok, H3098_inc, head3098_ok, last3098_ok, H3098_admissible⟩

private theorem len3097_ok : H3097.length = 3097 := by rfl
private theorem head3097_ok : H3097.head? = some 0 := by rfl
private theorem last3097_ok : H3097.getLast? = some 27570 := by rfl

/-- **New World Record ($k = 3097$)**: $H(3097) \le 27570$, strictly improving
    Engelsma's 2006 / Polymath8 record `27574` by $-4$. -/
theorem narrow_admissible_3097 :
    ∃ H : List Nat,
      H.length = 3097 ∧
      IsStrictlyIncreasing H ∧
      H.head? = some 0 ∧
      H.getLast? = some 27570 ∧
      IsAdmissible H :=
  ⟨H3097, len3097_ok, pairwise_dropLast H3098_inc, head3097_ok, last3097_ok,
   H3098_admissible.of_subset (fun _ hx => mem_of_mem_dropLast hx)⟩

private theorem len3096_ok : H3096.length = 3096 := by rfl
private theorem head3096_ok : H3096.head? = some 0 := by rfl
private theorem last3096_ok : H3096.getLast? = some 27562 := by rfl

private theorem all_ge8_3096 : ((H3098.drop 1).dropLast.all (fun x => decide (8 ≤ x))) = true := by
  rfl

private theorem mem_of_all_ge {L : List Nat} {c : Nat}
    (hall : L.all (fun x => decide (c ≤ x)) = true) : ∀ x ∈ L, c ≤ x := by
  induction L with
  | nil => intro _ h; cases h
  | cons a t ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | ht
    · exact hall.1
    · exact ih hall.2 x ht

private theorem mem_ge8_3096 : ∀ x ∈ (H3098.drop 1).dropLast, 8 ≤ x :=
  mem_of_all_ge all_ge8_3096

private theorem mem_drop_one {L : List Nat} {x : Nat} (hx : x ∈ L.drop 1) : x ∈ L := by
  cases L with
  | nil => cases hx
  | cons a t => exact List.mem_cons_of_mem a hx

/-- **New World Record ($k = 3096$)**: $H(3096) \le 27562$, strictly improving
    Engelsma's 2006 / Polymath8 record `27566` by $-4$. -/
theorem narrow_admissible_3096 :
    ∃ H : List Nat,
      H.length = 3096 ∧
      IsStrictlyIncreasing H ∧
      H.head? = some 0 ∧
      H.getLast? = some 27562 ∧
      IsAdmissible H := by
  have hsub_adm : IsAdmissible ((H3098.drop 1).dropLast) :=
    H3098_admissible.of_subset (fun _ hx => mem_drop_one (mem_of_mem_dropLast hx))
  have hsub_inc : IsStrictlyIncreasing ((H3098.drop 1).dropLast) :=
    pairwise_dropLast (pairwise_drop_one H3098_inc)
  exact ⟨H3096, len3096_ok, pairwise_map_sub hsub_inc mem_ge8_3096,
         head3096_ok, last3096_ok, hsub_adm.shift_sub mem_ge8_3096⟩

end NarrowAdmissible
