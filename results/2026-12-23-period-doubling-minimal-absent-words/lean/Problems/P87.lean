module

public import Problems.P93

@[expose] public section

namespace P87

open P93




def pdWord (n : ℕ) : ℕ := P93.w 2 n


theorem pdWord_even (n : ℕ) : pdWord (2*n) = 0 := by
  have h := P93.block_zero 2 n 0 (by norm_num) (by norm_num : 0 ≤ 2 - 2)
  have e : 2*n + 0 = 2*n := by omega
  rw [e] at h
  exact h


theorem pdWord_odd (n : ℕ) : pdWord (2*n+1) = 1 - pdWord n := by
  unfold pdWord
  have h := P93.block_last 2 n (by norm_num)
  have e : 2*n + (2-1) = 2*n+1 := by omega
  rw [e] at h
  exact h


theorem liftLen_two (m : ℕ) (hm : 1 ≤ m) : P93.liftLen 2 m = 2*m - 1 := by
  unfold P93.liftLen
  omega


def iota2 (m : ℕ) (x : Fin m → ℕ) : Fin (P93.liftLen 2 m) → ℕ :=
  fun t => if h : 2 ∣ t.val ∧ t.val / 2 < m then x ⟨t.val/2, h.2⟩ else 0



theorem sigmaWord_two_eq_iota2 (m : ℕ) (hm : 1 ≤ m) (x : Fin m → ℕ) (hx : ∀ j, x j ≤ 1) :
    P93.sigmaWord 2 m (fun j => 1 - x j) = iota2 m x := by
  funext t
  unfold iota2 sigmaWord sigmaVal
  have ht := t.isLt
  by_cases hd : 2 ∣ t.val
  · have hj : t.val / 2 < m := by
      unfold P93.liftLen at ht
      omega
    have hcond : 2 ∣ t.val ∧ t.val / 2 < m := ⟨hd, hj⟩
    simp only [hcond]
    have hxj := hx ⟨t.val/2, hj⟩
    show 1 - (1 - x ⟨t.val/2, hj⟩) = x ⟨t.val/2, hj⟩
    omega
  · have hnot : ¬ (2 ∣ t.val ∧ t.val / 2 < m) := fun h => hd h.1
    simp only [hnot, ↓reduceDIte]




theorem maw_card_two : (P93.MAWset 2 2 (by norm_num)).ncard = 1 := by
  rw [P93.mawset_two_eq 2 (by norm_num)]
  exact Set.ncard_singleton _


theorem maw_card_Lk (e : ℕ) :
    (P93.MAWset 2 (3 * 2^e + 1) (by omega)).ncard = 2 := by
  have hp : 1 ≤ 2^e := Nat.one_le_two_pow
  have hL : 3 ≤ 3 * 2^e + 1 := by omega
  have h1 : (P93.MAWset 2 (3 * 2^e + 1) (by omega)).ncard = P93.mawCard 2 (3 * 2^e + 1) :=
    (P93.mawCard_eq 2 _ (by omega)).symm
  rw [h1, P93.closed_form_general 2 (by norm_num) _ hL]
  have hcore : P93.core 2 (3 * 2^e + 1 - 1) = 3 := by
    have e1 : 3 * 2^e + 1 - 1 = 3 * 2^e := by omega
    rw [e1]
    exact P93.core_two_pow e
  rw [hcore]
  exact P93.phi_top 2 (by norm_num)


theorem maw_length_set (L : ℕ) (hL : 2 ≤ L) :
    (P93.MAWset 2 L (by omega)).Nonempty ↔ (L = 2 ∨ ∃ e, L = 3 * 2^e + 1) := by
  have hfin := P93.mawset_finite 2 L hL (by omega)
  have hpos : (P93.MAWset 2 L (by omega)).Nonempty ↔ 0 < (P93.MAWset 2 L (by omega)).ncard :=
    (Set.ncard_pos hfin).symm
  rw [hpos]
  have hcard : (P93.MAWset 2 L (by omega)).ncard = P93.mawCard 2 L :=
    (P93.mawCard_eq 2 L (by omega)).symm
  rw [hcard]
  rcases Nat.lt_or_ge L 3 with h2 | h3
  · have hL2 : L = 2 := by omega
    subst hL2
    constructor
    · intro _; left; rfl
    · intro _
      rw [P93.mawCard_eq 2 2 (by norm_num), maw_card_two]; omega
  · rw [P93.closed_form_general 2 (by norm_num) L h3]
    constructor
    · intro hpos'
      have hne : P93.phi 2 (P93.core 2 (L - 1)) ≠ 0 := by omega
      exact Or.inr ((P93.closed_form_two L h3).1 hne)
    · rintro (rfl | ⟨e, rfl⟩)
      · omega
      · have hp : 1 ≤ 2^e := Nat.one_le_two_pow
        have hcore : P93.core 2 (3 * 2^e + 1 - 1) = 3 := by
          have e1 : 3 * 2^e + 1 - 1 = 3 * 2^e := by omega
          rw [e1]; exact P93.core_two_pow e
        rw [hcore, P93.phi_top 2 (by norm_num)]; omega


theorem maw_lengths_unbounded (N : ℕ) :
    ∃ (L : ℕ) (hL : 1 ≤ L), N ≤ L ∧ (P93.MAWset 2 L hL).Nonempty := by
  have hp : 1 ≤ 2^N := Nat.one_le_two_pow
  have hlt : N < 2 ^ N := Nat.lt_two_pow_self
  refine ⟨3 * 2^N + 1, by omega, ?_, ?_⟩
  · omega
  · have h2 : 2 ≤ 3 * 2^N + 1 := by omega
    exact (maw_length_set _ h2).2 (Or.inr ⟨N, rfl⟩)





theorem maw_recursion (m : ℕ) (hm : 2 ≤ m) (u : Fin (P93.liftLen 2 m) → ℕ) :
    u ∈ P93.MAWset 2 (P93.liftLen 2 m) (by unfold P93.liftLen; omega) ↔
      ∃ β : Fin m → ℕ, β ∈ P93.MAWset 2 m (by omega) ∧ β ≠ P93.onesWord m ∧
        u = P93.sigmaWord 2 m β :=
  P93.mawset_lift_iff 2 m (by norm_num) hm u


theorem maw_recursion_iota (m : ℕ) (hm : 2 ≤ m) (u : Fin (P93.liftLen 2 m) → ℕ) :
    u ∈ P93.MAWset 2 (P93.liftLen 2 m) (by unfold P93.liftLen; omega) ↔
      ∃ x : Fin m → ℕ, (∀ j, x j ≤ 1) ∧
        (fun j => 1 - x j) ∈ P93.MAWset 2 m (by omega) ∧
        x ≠ P93.zeroWord m ∧ u = iota2 m x := by
  rw [maw_recursion m hm u]
  constructor
  · rintro ⟨β, hβ, hne, rfl⟩
    have hβ1 := P93.mawset_values_le_one 2 m (by omega) (by omega) β hβ
    have hcomp : ∀ j, (1 - β j) ≤ 1 := fun j => by have := hβ1 j; omega
    refine ⟨fun j => 1 - β j, hcomp, ?_, ?_, ?_⟩
    · have : (fun j => 1 - (1 - β j)) = β := by
        funext j; have := hβ1 j; omega
      rw [this]; exact hβ
    · intro hzero
      apply hne
      funext j
      have hzj := congrFun hzero j
      simp only [P93.zeroWord_apply] at hzj
      show β j = 1
      have := hβ1 j
      omega
    · have h2 := sigmaWord_two_eq_iota2 m (by omega) (fun j => 1 - β j) hcomp
      have hid : (fun j => 1 - (1 - β j)) = β := by
        funext j; have := hβ1 j; omega
      rw [hid] at h2
      exact h2
  · rintro ⟨x, hx1, hxM, hxz, rfl⟩
    refine ⟨fun j => 1 - x j, hxM, ?_, ?_⟩
    · intro hone
      apply hxz
      funext j
      have h1j := congrFun hone j
      simp only [P93.onesWord] at h1j
      have := hx1 j
      show x j = 0
      omega
    · rw [← sigmaWord_two_eq_iota2 m (by omega) x hx1]



theorem maw_two_set : P93.MAWset 2 2 (by norm_num) = {P93.onesWord 2} :=
  P93.mawset_two_eq 2 (by norm_num)

theorem maw_four_set :
    P93.MAWset 2 4 (by norm_num) = {P93.zeroWord 4, P93.twoEndsWord 4} :=
  P93.mawset_two_k_eq 2 (by norm_num)


theorem liftLen_two_Lk (e : ℕ) :
    P93.liftLen 2 (3 * 2^e + 1) = 3 * 2^(e+1) + 1 := by
  unfold P93.liftLen
  have h : 2 * (3 * 2^e) = 3 * 2^(e+1) := by rw [pow_succ]; ring
  omega



theorem maw_recursion_chain (e : ℕ) (u : Fin (P93.liftLen 2 (3 * 2^e + 1)) → ℕ) :
    u ∈ P93.MAWset 2 (P93.liftLen 2 (3 * 2^e + 1)) (by unfold P93.liftLen; omega) ↔
      ∃ β : Fin (3 * 2^e + 1) → ℕ,
        β ∈ P93.MAWset 2 (3 * 2^e + 1) (by omega) ∧
        β ≠ P93.onesWord (3 * 2^e + 1) ∧ u = P93.sigmaWord 2 (3 * 2^e + 1) β := by
  have hp : 1 ≤ 2^e := Nat.one_le_two_pow
  exact P93.mawset_lift_iff 2 (3 * 2^e + 1) (by norm_num) (by omega) u

end P87
