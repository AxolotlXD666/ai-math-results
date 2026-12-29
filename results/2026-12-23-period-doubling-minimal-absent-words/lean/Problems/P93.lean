

























































































import Mathlib

namespace P93

def nu (k : ℕ) (x : ℕ) : ℕ :=
  if _h : x > 0 ∧ k ∣ x ∧ k ≥ 2 then nu k (x / k) + 1 else 0
termination_by x
decreasing_by
  obtain ⟨hx, _, hk⟩ := _h
  exact Nat.div_lt_self hx (by omega)
theorem nu_pos_def (k x : ℕ) (c : x > 0 ∧ k ∣ x ∧ k ≥ 2) : nu k x = nu k (x / k) + 1 := by
  conv => lhs; rw [nu]; rw [dite_eq_left c]
theorem nu_not (k x : ℕ) (c : ¬(x > 0 ∧ k ∣ x ∧ k ≥ 2)) : nu k x = 0 := by
  conv => lhs; rw [nu]; rw [dite_eq_right c]
def w (k n : ℕ) : ℕ := nu k (n+1) % 2
theorem mod_k_low (k n r : ℕ) (hk : 2 ≤ k) (hr : r ≤ k-2) : (k*n + r + 1) % k = r+1 := by
  have h1 : k*n + r + 1 = k*n + (r+1) := by omega
  rw [h1, Nat.mul_add_mod]
  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : r < k), Nat.mod_eq_of_lt (by omega : 1 < k)]
  rw [Nat.mod_eq_of_lt (by omega : r + 1 < k)]
theorem block_zero (k n r : ℕ) (hk : 2 ≤ k) (hr : r ≤ k-2) : w k (k*n + r) = 0 := by
  unfold w
  have hnd : ¬ k ∣ k*n + r + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero, mod_k_low k n r hk hr]; omega
  rw [nu_not k _ (by tauto)]
theorem block_last (k n : ℕ) (hk : 2 ≤ k) : w k (k*n + (k-1)) = 1 - w k n := by
  unfold w
  have harg : k*n + (k-1) + 1 = k*(n+1) := by
    have hk1 : 1 ≤ k := by omega
    zify [hk1]; ring
  have hpos : k*(n+1) > 0 := by positivity
  rw [harg, nu_pos_def k _ ⟨hpos, ⟨n+1, rfl⟩, hk⟩]
  rw [Nat.mul_div_cancel_left (n+1) (by omega : 0 < k)]
  have : (nu k (n+1) + 1) % 2 = 1 - nu k (n+1) % 2 := by omega
  exact this
theorem w_le_one (k n : ℕ) : w k n ≤ 1 := by unfold w; omega
theorem w_eq_zero_of_ne (k n : ℕ) (hk : 2 ≤ k) (h : n % k ≠ k-1) : w k n = 0 := by
  have hdm : k * (n / k) + n % k = n := Nat.div_add_mod n k
  have hr : n % k ≤ k - 2 := by
    have h1 := Nat.mod_lt n (by omega : 0 < k); omega
  rw [← hdm]; exact block_zero k (n/k) (n%k) hk hr
theorem w_one_mod (k n : ℕ) (hk : 2 ≤ k) (h : w k n = 1) : n % k = k-1 := by
  by_cases hc : n % k = k-1
  · exact hc
  · exact absurd (w_eq_zero_of_ne k n hk hc) (by omega)
theorem w_col (k n : ℕ) (hk : 2 ≤ k) : w k (k*n + (k-1)) = 1 ↔ w k n = 0 := by
  rw [block_last k n hk]; have h := w_le_one k n; omega


theorem w_zero_mod (k n : ℕ) (hk : 2 ≤ k) (hm : n % k = k-1) (h : w k (n/k) = 1) :
    w k n = 0 := by
  have hdm : n = k*(n/k) + (k-1) := by conv => lhs; rw [← Nat.div_add_mod n k, hm]
  rw [hdm, block_last k (n/k) hk]
  have := w_le_one k (n/k); omega


theorem w_one_iff (k i : ℕ) (hk : 2 ≤ k) :
    w k i = 1 ↔ ∃ n, i = k*n + (k-1) ∧ w k n = 0 := by
  constructor
  · intro h
    have hm := w_one_mod k i hk h
    have hdiv : i = k * (i/k) + (k-1) := by
      conv => lhs; rw [← Nat.div_add_mod i k, hm]
    refine ⟨i / k, hdiv, ?_⟩
    have hw : w k (k*(i/k) + (k-1)) = 1 := by rw [← hdiv]; exact h
    rw [block_last k (i/k) hk] at hw
    have := w_le_one k (i/k); omega
  · rintro ⟨n, rfl, hn⟩
    rw [w_col k n hk]; exact hn


theorem no_adjacent_ones (k n : ℕ) (hk : 2 ≤ k) :
    ¬(w k n = 1 ∧ w k (n+1) = 1) := by
  rintro ⟨h1, h2⟩
  have e1 := w_one_mod k n hk h1
  have e2 := w_one_mod k (n+1) hk h2
  have hmod : (n+1) % k = (n % k + 1) % k := by rw [Nat.add_mod]; norm_num
  rw [e1, Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.mod_self] at hmod
  omega


theorem w_zero_zero (k : ℕ) (hk : 2 ≤ k) : w k 0 = 0 := by
  unfold w
  show nu k 1 % 2 = 0
  rw [nu_not k 1 (by
    intro c
    obtain ⟨_, hd, _⟩ := c
    have hle := Nat.le_of_dvd (by norm_num) hd
    omega)]


theorem one_k_sub_1 (k : ℕ) (hk : 2 ≤ k) : w k (k-1) = 1 := by
  have h0 : w k 0 = 0 := w_zero_zero k hk
  have hc := w_col k 0 hk
  rw [Nat.mul_zero, Nat.zero_add] at hc
  rw [hc]; exact h0


theorem zero_in_pair (k n : ℕ) (hk : 2 ≤ k) : w k n = 0 ∨ w k (n+1) = 0 := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have e1 : w k n = 1 := by have := w_le_one k n; omega
  have e2 : w k (n+1) = 1 := by have := w_le_one k (n+1); omega
  exact no_adjacent_ones k n hk ⟨e1, e2⟩


theorem zero_within_two (k n : ℕ) (hk : 2 ≤ k) (_h : w k n = 0) :
    w k (n+1) = 0 ∨ w k (n+2) = 0 := by
  rcases zero_in_pair k (n+1) hk with h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1




theorem next_one_le (k i : ℕ) (hk : 2 ≤ k) (hi : w k i = 1) :
    ∃ j, i < j ∧ j ≤ i + 2*k ∧ w k j = 1 := by
  obtain ⟨z, rfl, hz⟩ := (w_one_iff k i hk).1 hi
  have hz' : w k (z+1) = 0 ∨ w k (z+2) = 0 := zero_within_two k z hk hz
  rcases hz' with h1 | h2
  · refine ⟨k*(z+1)+(k-1), by nlinarith, by nlinarith, ?_⟩
    rw [w_col k (z+1) hk]; exact h1
  · refine ⟨k*(z+2)+(k-1), by nlinarith, by nlinarith, ?_⟩
    rw [w_col k (z+2) hk]; exact h2


theorem zero_block (k t : ℕ) (hk : 2 ≤ k) (ht : t < 2*k-1) :
    w k (k*k - k + t) = 0 := by
  have hk1 : 1 ≤ k := by omega
  have hsub : k*k - k = k*(k-1) := by rw [Nat.mul_sub, Nat.mul_one, Nat.mul_comm]
  rw [hsub]
  rcases Nat.lt_or_ge t k with htk | htk
  · rcases Nat.lt_or_ge t (k-1) with hlt | hge
    · exact block_zero k (k-1) t hk (by omega)
    · have hte : t = k-1 := by omega
      rw [hte, block_last k (k-1) hk, one_k_sub_1 k hk]
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le htk
    have h2 : k*(k-1) + (k + s) = k*k + s := by zify [hk1]; ring_nf
    rw [h2]
    exact block_zero k k s hk (by omega)





theorem no_two_k_zeros (k : ℕ) (hk : 2 ≤ k) : ∀ a, ¬ ∀ t, t < 2*k → w k (a + t) = 0 := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro h
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have := h (k-1) (by omega)
      rw [Nat.zero_add, one_k_sub_1 k hk] at this
      omega
    · by_cases hprev : w k (a-1) = 0
      · have h' : ∀ t, t < 2*k → w k ((a-1) + t) = 0 := by
          intro t ht
          rcases Nat.eq_zero_or_pos t with ht0 | htpos
          · subst ht0; simpa using hprev
          · have he : (a-1) + t = a + (t-1) := by omega
            rw [he]
            exact h (t-1) (by omega)
        exact ih (a-1) (by omega) h'
      · have h1 : w k (a-1) = 1 := by have := w_le_one k (a-1); omega
        obtain ⟨j, hj1, hj2, hj3⟩ := next_one_le k (a-1) hk h1
        have hja : a ≤ j := by omega
        have hjt : j - a < 2*k := by omega
        have := h (j - a) hjt
        rw [Nat.add_sub_cancel' hja] at this
        rw [this] at hj3
        omega








def FactAt (k L : ℕ) (u : Fin L → ℕ) (p : ℕ) : Prop := ∀ t : Fin L, w k (p + t.val) = u t
def Fact (k L : ℕ) (u : Fin L → ℕ) : Prop := ∃ p, FactAt k L u p
def twoEndsWord (L : ℕ) : Fin L → ℕ := fun t => if t.val = 0 ∨ t.val = L-1 then 1 else 0
def firstOne (n : ℕ) : Fin n → ℕ := fun t => if t.val = 0 then 1 else 0
def lastOne (n : ℕ) : Fin n → ℕ := fun t => if t.val = n-1 then 1 else 0
def dropFirst {L : ℕ} (u : Fin L → ℕ) (h : 1 ≤ L) : Fin (L-1) → ℕ :=
  fun t => u ⟨t.val + 1, by have := t.isLt; omega⟩
def dropLast {L : ℕ} (u : Fin L → ℕ) (h : 1 ≤ L) : Fin (L-1) → ℕ :=
  fun t => u ⟨t.val, by have := t.isLt; omega⟩
def IsMAW (k L : ℕ) (u : Fin L → ℕ) (h : 1 ≤ L) : Prop :=
  ¬ Fact k L u ∧ Fact k (L-1) (dropFirst u h) ∧ Fact k (L-1) (dropLast u h)

theorem arith_flank (k : ℕ) (hk : 2 ≤ k) : k*k - k + (2*k-1) = k*k + k - 1 := by
  have e : 2*k-1 = k + (k-1) := by omega
  rw [e]
  have h1 : k ≤ k*k := by nlinarith
  omega
theorem arith_flank_left (k : ℕ) (hk : 2 ≤ k) : k*k - k - 1 = k*(k-2) + (k-1) := by
  have h2 : k*(k-2) = k*k - k*2 := Nat.mul_sub k k 2
  have h2k : k*2 = 2*k := by ring
  have hkk : k*2 ≤ k*k := by nlinarith
  omega
theorem flank_left (k : ℕ) (hk : 2 ≤ k) : w k (k*k - k - 1) = 1 := by
  rw [arith_flank_left k hk, block_last k (k-2) hk]
  have hz : w k (k-2) = 0 := by have h := block_zero k 0 (k-2) hk (by omega); simpa using h
  rw [hz]
theorem flank_right (k : ℕ) (hk : 2 ≤ k) : w k (k*k + k - 1) = 1 := by
  have e : k*k + k - 1 = k*k + (k-1) := by omega
  rw [e, block_last k k hk]
  have hz : w k k = 0 := by have h := block_zero k 1 0 hk (by omega); simpa using h
  rw [hz]


theorem gap_k_mid (k : ℕ) (hk : 3 ≤ k) (t : ℕ) (ht0 : 0 < t) (htk : t < k) :
    w k (k-1 + t) = 0 := by
  have e : k-1 + t = k*1 + (t-1) := by omega
  rw [e]; exact block_zero k 1 (t-1) (by omega) (by omega)

theorem gap_k_right (k : ℕ) (hk : 3 ≤ k) : w k (k-1 + k) = 1 := by
  have e : k-1 + k = 2*k - 1 := by omega
  rw [e]
  have e2 : 2*k - 1 = k*1 + (k-1) := by
    have h2 : 2*k = k + k := by ring
    omega
  rw [e2, block_last k 1 (by omega)]
  have h1 : w k 1 = 0 := by have h := block_zero k 0 1 (by omega) (by omega); simpa using h
  rw [h1]


theorem twoEnds_at (k L p : ℕ) (hL : 2 ≤ L)
    (h0 : w k p = 1) (hlast : w k (p + (L-1)) = 1)
    (hmid : ∀ t, 0 < t → t < L-1 → w k (p + t) = 0) :
    Fact k L (twoEndsWord L) := by
  refine ⟨p, ?_⟩
  intro t
  show w k (p + t.val) = twoEndsWord L t
  unfold twoEndsWord
  rcases Nat.eq_zero_or_pos t.val with ht | ht
  · rw [ht, Nat.add_zero, if_pos (Or.inl rfl)]; exact h0
  · rcases Nat.lt_or_eq_of_le (by have := t.isLt; omega : t.val ≤ L-1) with hlt | heq
    · rw [if_neg (by omega)]; exact hmid t.val ht hlt
    · rw [if_pos (Or.inr heq), heq]; exact hlast


theorem twoEnds_fact_k_big (k L : ℕ) (hk : 3 ≤ k) (hL : 2 ≤ L) (h : L - 1 = k) :
    Fact k L (twoEndsWord L) := by
  apply twoEnds_at k L (k-1) hL
  · exact one_k_sub_1 k (by omega)
  · show w k (k-1 + (L-1)) = 1
    rw [h]; exact gap_k_right k hk
  · intro t ht0 htk
    show w k (k-1 + t) = 0
    exact gap_k_mid k hk t ht0 (by omega)


theorem twoEnds_fact_k_two : Fact 2 3 (twoEndsWord 3) := by
  have h5 : w 2 5 = 1 := by
    unfold w; rw [nu_pos_def 2 6 ⟨by norm_num, ⟨3, by norm_num⟩, by norm_num⟩,
      show 6/2 = 3 from by norm_num, nu_not 2 3 (by intro c; obtain ⟨_,hd,_⟩ := c; omega)]
  have h6 : w 2 (5+1) = 0 := by
    unfold w; rw [nu_not 2 7 (by intro c; obtain ⟨_,hd,_⟩ := c; omega)]
  have h7 : w 2 (5 + (3-1)) = 1 := by
    have e : 5 + (3-1) = 7 := by norm_num
    rw [e]; unfold w
    rw [nu_pos_def 2 8 ⟨by norm_num, ⟨4, by norm_num⟩, by norm_num⟩,
      show 8/2 = 4 from by norm_num,
      nu_pos_def 2 4 ⟨by norm_num, ⟨2, by norm_num⟩, by norm_num⟩,
      show 4/2 = 2 from by norm_num,
      nu_pos_def 2 2 ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩,
      show 2/2 = 1 from by norm_num,
      nu_not 2 1 (by intro c; obtain ⟨_,hd,_⟩ := c; omega)]
  apply twoEnds_at 2 3 5 (by norm_num) h5 h7
  intro t ht0 htk
  have ht : t = 1 := by omega
  rw [ht]; exact h6

end P93

namespace P93

theorem kk_sub_k_pos (k : ℕ) (hk : 2 ≤ k) : 1 ≤ k*k - k := by
  have h : k*k - k = k*(k-1) := by rw [Nat.mul_sub, Nat.mul_one]
  rw [h]
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))


theorem twoEnds_fact_2k (k L : ℕ) (hk : 2 ≤ k) (hL : 2 ≤ L) (h : L - 1 = 2*k) :
    Fact k L (twoEndsWord L) := by
  apply twoEnds_at k L (k*k - k - 1) hL
  · exact flank_left k hk
  · show w k (k*k - k - 1 + (L-1)) = 1
    have g : k*k - k - 1 + (L-1) = k*k - k + (2*k-1) := by
      rw [h]; have hM1 := kk_sub_k_pos k hk
      generalize k*k - k = M at *; omega
    rw [g, arith_flank k hk]; exact flank_right k hk
  · intro t ht0 htk
    show w k (k*k - k - 1 + t) = 0
    have e : k*k - k - 1 + t = k*k - k + (t-1) := by
      have hM1 := kk_sub_k_pos k hk
      generalize k*k - k = M at *
      omega
    rw [e]; exact zero_block k (t-1) hk (by omega)


theorem dropFirst_twoEnds (L : ℕ) (hL : 2 ≤ L) :
    dropFirst (twoEndsWord L) (by omega) = lastOne (L-1) := by
  funext t
  have ht : t.val < L - 1 := by have := t.isLt; omega
  simp only [dropFirst, twoEndsWord, lastOne, Fin.val_mk]
  split_ifs with h1 h2 <;> simp_all <;> omega


theorem dropLast_twoEnds (L : ℕ) (hL : 2 ≤ L) :
    dropLast (twoEndsWord L) (by omega) = firstOne (L-1) := by
  funext t
  have ht : t.val < L - 1 := by have := t.isLt; omega
  simp only [dropLast, twoEndsWord, firstOne, Fin.val_mk]
  split_ifs with h1 h2 <;> simp_all <;> omega

end P93

namespace P93


theorem firstOne_fact (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) :
    Fact k n (firstOne n) ↔ n ≤ 2*k := by
  constructor
  · intro h
    by_contra hc; push_neg at hc
    obtain ⟨p, hp⟩ := h
    apply no_two_k_zeros k hk (p+1)
    intro t ht
    have hzt : firstOne n ⟨t+1, by omega⟩ = 0 := by
      show (if (⟨t+1, by omega⟩ : Fin n).val = 0 then (1:ℕ) else 0) = 0
      rw [if_neg (by simp)]
    have := hp ⟨t+1, by omega⟩
    rw [hzt, show p + (t+1) = (p+1) + t from by omega] at this; exact this
  · intro hn2
    refine ⟨k*k - k - 1, ?_⟩
    intro t
    show w k (k*k - k - 1 + t.val) = (if t.val = 0 then 1 else 0)
    rcases Nat.eq_zero_or_pos t.val with ht | ht
    · rw [show (if t.val = 0 then (1:ℕ) else 0) = 1 from if_pos ht]
      rw [ht, Nat.add_zero]; exact flank_left k hk
    · rw [show (if t.val = 0 then (1:ℕ) else 0) = 0 from if_neg (by omega)]
      have hM1 := kk_sub_k_pos k hk
      have harg : k*k - k - 1 + t.val = k*k - k + (t.val - 1) := by
        generalize k*k - k = M at *; omega
      rw [harg]; exact zero_block k (t.val-1) hk (by have := t.isLt; omega)


theorem lastOne_fact (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) :
    Fact k n (lastOne n) ↔ n ≤ 2*k := by
  constructor
  · intro h
    by_contra hc; push_neg at hc
    obtain ⟨p, hp⟩ := h
    apply no_two_k_zeros k hk p
    intro t ht
    have hzt : lastOne n ⟨t, by omega⟩ = 0 := by
      show (if (⟨t, by omega⟩ : Fin n).val = n-1 then (1:ℕ) else 0) = 0
      rw [if_neg (by simp; omega)]
    have := hp ⟨t, by omega⟩; rw [hzt] at this; exact this
  · intro hn2
    set s := 2*k-n with hs_def
    have hsa : n + s = 2*k := by omega
    refine ⟨k*k - k + s, ?_⟩
    intro t
    show w k (k*k - k + s + t.val) = (if t.val = n-1 then 1 else 0)
    have htle : t.val ≤ n-1 := by have := t.isLt; omega
    rcases Nat.lt_or_eq_of_le htle with ht | ht
    · rw [show (if t.val = n-1 then (1:ℕ) else 0) = 0 from if_neg (by omega)]
      rw [show k*k - k + s + t.val = k*k - k + (s + t.val) from by omega]
      exact zero_block k (s + t.val) hk (by omega)
    · rw [show (if t.val = n-1 then (1:ℕ) else 0) = 1 from if_pos ht]
      have hst : s + t.val = 2*k - 1 := by rw [ht]; omega
      rw [show k*k - k + s + t.val = k*k + k - 1 from by
        rw [Nat.add_assoc, hst, arith_flank k hk]]
      exact flank_right k hk

end P93

namespace P93


theorem gap_mem (k i j : ℕ) (hk : 2 ≤ k) (hij : i < j)
    (hi : w k i = 1) (hj : w k j = 1)
    (hmid : ∀ m, i < m → m < j → w k m = 0) :
    j - i = k ∨ j - i = 2*k := by
  obtain ⟨h1, hi_eq, hh1⟩ := (w_one_iff k i hk).1 hi
  obtain ⟨h2, hj_eq, hh2⟩ := (w_one_iff k j hk).1 hj
  have hle : h1 ≤ h2 := by
    by_contra hc; push_neg at hc
    have : k*h2 + (k-1) < k*h1 + (k-1) := by nlinarith
    omega
  have hlt : h1 < h2 := by
    rcases Nat.lt_or_eq_of_le hle with h | h
    · exact h
    · rw [← h] at hj_eq; omega
  set d := h2 - h1 with hd_def
  have hd_eq : h2 = h1 + d := by omega
  have hdvd : j - i = k*d := by
    rw [hi_eq, hj_eq, hd_eq]
    have e : k*(h1+d) + (k-1) - (k*h1 + (k-1)) = k*d := by
      rw [Nat.mul_add]; omega
    rw [e]
  have hdle : d ≤ 2 := by
    by_contra hc; push_neg at hc
    rcases zero_within_two k h1 hk hh1 with hz1 | hz2
    · have hm1 : w k (k*(h1+1) + (k-1)) = 1 := (w_col k (h1+1) hk).2 hz1
      have hgt : i < k*(h1+1) + (k-1) := by rw [hi_eq]; nlinarith
      have hlt2 : k*(h1+1) + (k-1) < j := by rw [hj_eq, hd_eq]; nlinarith
      have h0 := hmid _ hgt hlt2; omega
    · have hm2 : w k (k*(h1+2) + (k-1)) = 1 := (w_col k (h1+2) hk).2 hz2
      have hgt : i < k*(h1+2) + (k-1) := by rw [hi_eq]; nlinarith
      have hlt2 : k*(h1+2) + (k-1) < j := by rw [hj_eq, hd_eq]; nlinarith
      have h0 := hmid _ hgt hlt2; omega
  have hd12 : d = 1 ∨ d = 2 := by omega
  rw [hdvd]
  rcases hd12 with h | h
  · left; rw [h]; ring
  · right; rw [h]; ring


theorem twoEnds_absent (k L : ℕ) (hk : 2 ≤ k) (hL : 2 ≤ L)
    (hne : L - 1 ≠ k) (hne2 : L - 1 ≠ 2*k) :
    ¬ Fact k L (twoEndsWord L) := by
  intro h
  obtain ⟨p, hp⟩ := h
  have h0 : w k p = 1 := by
    have ht := hp ⟨0, by omega⟩
    have : twoEndsWord L ⟨0, by omega⟩ = 1 := by unfold twoEndsWord; rw [if_pos (Or.inl rfl)]
    rw [this] at ht; exact ht
  have hlast : w k (p + (L-1)) = 1 := by
    have ht := hp ⟨L-1, by omega⟩
    have hlt : L - 1 < L := by omega
    have : twoEndsWord L ⟨L-1, hlt⟩ = 1 := by unfold twoEndsWord; rw [if_pos (Or.inr rfl)]
    rw [this] at ht; exact ht
  have hmid : ∀ m, p < m → m < p + (L-1) → w k m = 0 := by
    intro m h1 h2
    obtain ⟨t, rfl⟩ : ∃ t, m = p + t := ⟨m - p, by omega⟩
    have ht0 : 0 < t := by omega
    have htlt : t < L-1 := by omega
    have ht := hp ⟨t, by omega⟩
    have : twoEndsWord L ⟨t, by omega⟩ = 0 := by
      unfold twoEndsWord; simp only [Fin.val_mk]; rw [if_neg (by omega)]
    rw [this] at ht; exact ht
  have hgap := gap_mem k p (p + (L-1)) hk (by omega) h0 hlast hmid
  have hsub : p + (L-1) - p = L - 1 := by omega
  rw [hsub] at hgap
  rcases hgap with hh | hh
  · exact hne hh
  · exact hne2 hh

end P93

namespace P93


theorem twoEnds_fact_k (k L : ℕ) (hk : 2 ≤ k) (hL : 2 ≤ L) (h : L - 1 = k) :
    Fact k L (twoEndsWord L) := by
  rcases Nat.lt_or_ge k 3 with hk2 | hk3
  · 
    have hk2' : k = 2 := by omega
    subst hk2'
    have hL3 : L = 3 := by omega
    subst hL3
    exact twoEnds_fact_k_two
  · exact twoEnds_fact_k_big k L hk3 hL h


theorem family2_maw (k L : ℕ) (hk : 2 ≤ k) (hL : 2 ≤ L) :
    IsMAW k L (twoEndsWord L) (by omega) ↔ (L ≤ 2*k ∧ L ≠ k+1) := by
  unfold IsMAW
  have e1 : dropFirst (twoEndsWord L) (by omega) = lastOne (L-1) := dropFirst_twoEnds L hL
  have e2 : dropLast (twoEndsWord L) (by omega) = firstOne (L-1) := dropLast_twoEnds L hL
  rw [e1, e2]
  have hn : 1 ≤ L - 1 := by omega
  have hL1 := lastOne_fact k (L-1) hk hn
  have hL2 := firstOne_fact k (L-1) hk hn
  constructor
  · rintro ⟨habs, hf1, hf2⟩
    have hle : L - 1 ≤ 2*k := hL1.1 hf1
    have hnek : L - 1 ≠ k := by intro h; exact habs (twoEnds_fact_k k L hk hL h)
    have hne2 : L - 1 ≠ 2*k := by intro h; exact habs (twoEnds_fact_2k k L hk hL h)
    refine ⟨by omega, by omega⟩
  · rintro ⟨hle, hne⟩
    have hL1le : L - 1 ≤ 2*k := by omega
    have hnek : L - 1 ≠ k := by omega
    have hne2 : L - 1 ≠ 2*k := by omega
    exact ⟨twoEnds_absent k L hk hL hnek hne2, hL1.2 hL1le, hL2.2 hL1le⟩

end P93

namespace P93















def liftLen (k m : ℕ) : ℕ := 1 + k*(m-1)

theorem j_lt_m_of (k m j : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (h : k*j < liftLen k m) : j < m := by
  unfold liftLen at h
  have h2 : k*j ≤ k*(m-1) := by omega
  have h3 : j ≤ m-1 := Nat.le_of_mul_le_mul_left h2 (by omega)
  omega


def sigmaVal (k m : ℕ) (β : Fin m → ℕ) (t : ℕ) : ℕ :=
  if h : k ∣ t ∧ t / k < m then 1 - β ⟨t / k, h.2⟩ else 0


def sigmaWord (k m : ℕ) (β : Fin m → ℕ) : Fin (liftLen k m) → ℕ :=
  fun t => sigmaVal k m β t.val

theorem sigmaVal_col (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) (β : Fin m → ℕ)
    (j : ℕ) (hj : j < m) :
    sigmaVal k m β (k*j) = 1 - β ⟨j, hj⟩ := by
  have hdvd : k ∣ k*j := ⟨j, rfl⟩
  have hdiv : (k*j)/k = j := Nat.mul_div_cancel_left j (by omega)
  have hlt : (k*j)/k < m := by rw [hdiv]; exact hj
  have hfin : (⟨(k*j)/k, hlt⟩ : Fin m) = ⟨j, hj⟩ := Fin.ext hdiv
  unfold sigmaVal
  rw [dite_eq_left ⟨hdvd, hlt⟩, hfin]

theorem sigmaVal_off (k m : ℕ) (β : Fin m → ℕ) (t : ℕ) (h : ¬ k ∣ t) :
    sigmaVal k m β t = 0 := by
  unfold sigmaVal
  rw [dite_eq_right (by intro c; exact h c.1)]

theorem dec_off (k m t : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) (hlt : t < liftLen k m)
    (hndvd : ¬ k ∣ t) :
    ∃ j s, j < m ∧ s < k-1 ∧ t = k*j + (s+1) := by
  have hmod := Nat.mod_lt t (by omega : 0 < k)
  have hmod_ne : t % k ≠ 0 := by
    intro h; exact hndvd ⟨t/k, by have := Nat.div_add_mod t k; omega⟩
  have hdiv_lt : t/k < m := by
    have h2 : k*(t/k) ≤ k*(m-1) := by
      have hd : t = k*(t/k) + t%k := (Nat.div_add_mod t k).symm
      unfold liftLen at hlt; omega
    have := Nat.le_of_mul_le_mul_left h2 (by omega)
    omega
  refine ⟨t/k, t%k - 1, hdiv_lt, by omega, ?_⟩
  have := Nat.div_add_mod t k; omega


theorem sigma_fact (k m a : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m)
    (β : Fin m → ℕ) (hβ : ∀ t : Fin m, w k (a + t.val) = β t) :
    Fact k (liftLen k m) (sigmaWord k m β) := by
  refine ⟨k*a + (k-1), ?_⟩
  intro t
  show w k ((k*a + (k-1)) + t.val) = sigmaVal k m β t.val
  have ht := t.isLt
  by_cases hdvd : k ∣ t.val
  · obtain ⟨j, hj_eq⟩ := hdvd
    have hjlt : j < m := j_lt_m_of k m j (by omega) hm (by rw [← hj_eq]; exact ht)
    have hval : t.val = k*j := hj_eq
    rw [hval, sigmaVal_col k m hk hm β j hjlt]
    have e : k*a + (k-1) + k*j = k*(a+j) + (k-1) := by
      have : k*a + k*j = k*(a+j) := by ring
      omega
    rw [e, block_last k (a+j) hk]
    have hb : w k (a+j) = β ⟨j, hjlt⟩ := by have := hβ ⟨j, hjlt⟩; simpa using this
    rw [hb]
  · rw [sigmaVal_off k m β t.val hdvd]
    obtain ⟨j, s, hjlt, hs, heq⟩ := dec_off k m t.val hk hm ht hdvd
    have e : k*a + (k-1) + t.val = k*(a+j+1) + s := by
      rw [heq]
      have : k*(a+j+1) = k*a + k*j + k := by ring
      omega
    rw [e, block_zero k (a+j+1) s hk (by omega)]


theorem q_decomp (k q : ℕ) (hk : 2 ≤ k) (h : q % k = k-1) :
    q = k*(q/k) + (k-1) := by
  have := Nat.div_add_mod q k; omega


theorem sigma_occ_mod (k m q : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) (β : Fin m → ℕ)
    (hne : ∃ j, β j = 0)
    (hocc : ∀ t : Fin (liftLen k m), w k (q + t.val) = sigmaWord k m β t) :
    q % k = k-1 := by
  obtain ⟨j, hj0⟩ := hne
  have hjlt : j.val < m := j.isLt
  have hklt : k*j.val < liftLen k m := by
    have h1 : k*j.val ≤ k*(m-1) := Nat.mul_le_mul_left k (by omega)
    unfold liftLen; omega
  have h1 : sigmaVal k m β (k * j.val) = 1 := by
    rw [sigmaVal_col k m hk hm β j.val hjlt, hj0]
  have hw1 : w k (q + k*j.val) = 1 := by
    have := hocc ⟨k*j.val, hklt⟩
    have hs : sigmaWord k m β ⟨k*j.val, hklt⟩ = 1 := by unfold sigmaWord; exact h1
    rw [hs] at this; exact this
  have hmod := w_one_mod k (q + k*j.val) hk hw1
  have e : (q + k*j.val) % k = q % k := by simp
  rw [e] at hmod; exact hmod



theorem sigma_rev_at (k m q : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) (β : Fin m → ℕ)
    (hβ1 : ∀ j, β j ≤ 1)
    (hmod : q % k = k-1)
    (hocc : ∀ t : Fin (liftLen k m), w k (q + t.val) = sigmaWord k m β t) :
    ∀ j : Fin m, w k (q/k + j.val) = β j := by
  intro j
  have hjlt : j.val < m := j.isLt
  have hq : q = k*(q/k) + (k-1) := q_decomp k q hk hmod
  have hcol : w k (q + k*j.val) = 1 - β j := by
    have hklt : k*j.val < liftLen k m := by
      have h1 : k*j.val ≤ k*(m-1) := Nat.mul_le_mul_left k (by omega)
      unfold liftLen; omega
    have := hocc ⟨k*j.val, hklt⟩
    have hs : sigmaWord k m β ⟨k*j.val, hklt⟩ = 1 - β j := by
      unfold sigmaWord
      rw [sigmaVal_col k m hk hm β j.val hjlt]
    rw [hs] at this; exact this
  have e : q + k*j.val = k*(q/k + j.val) + (k-1) := by
    have hmul : k*(q/k + j.val) = k*(q/k) + k*j.val := Nat.mul_add k (q/k) j.val
    omega
  rw [e, block_last k (q/k + j.val) hk] at hcol
  have hw1 : w k (q/k + j.val) ≤ 1 := w_le_one k _
  have hb1 : β j ≤ 1 := hβ1 j
  omega

end P93

namespace P93











theorem liftLen_pred (k m : ℕ) (hm : 2 ≤ m) : liftLen k (m-1) = 1 + k*(m-2) := by
  unfold liftLen
  have e : m - 1 - 1 = m - 2 := by omega
  rw [e]

theorem mkm2 (k m : ℕ) (hm : 2 ≤ m) : k*(m-1) = k*(m-2) + k := by
  have h : m - 2 + 1 = m - 1 := by omega
  rw [← h]; ring

theorem fact_take (k L L' : ℕ) (u : Fin L → ℕ) (hLL' : L' ≤ L)
    (hu : Fact k L u) : Fact k L' (fun t => u ⟨t.val, by have := t.isLt; omega⟩) := by
  obtain ⟨p, hp⟩ := hu
  exact ⟨p, fun t => hp ⟨t.val, by have := t.isLt; omega⟩⟩

theorem fact_drop (k L L' : ℕ) (u : Fin L → ℕ) (hLL' : L' ≤ L)
    (hu : Fact k L u) :
    Fact k L' (fun t => u ⟨t.val + (L - L'), by have := t.isLt; omega⟩) := by
  obtain ⟨p, hp⟩ := hu
  refine ⟨p + (L - L'), ?_⟩
  intro t
  have h := hp ⟨t.val + (L-L'), by have := t.isLt; omega⟩
  rw [show p + (L - L') + t.val = p + (t.val + (L-L')) by omega]
  exact h

theorem div_lt_pred_of (k m t : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m)
    (hd : k ∣ t) (hlt : t < 1 + k*(m-2)) : t/k < m-1 := by
  apply Nat.div_lt_of_lt_mul
  have h1 : t ≤ k*(m-2) := by
    have : 1 + k*(m-2) = k*(m-2) + 1 := Nat.add_comm _ _
    omega
  have h2 : k*(m-2) < k*(m-1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  exact Nat.lt_of_le_of_lt h1 h2

theorem not_dvd_of (k m t : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m)
    (h1 : 1 + k*(m-2) ≤ t) (h2 : t < k*(m-1)) : ¬ k ∣ t := by
  intro hd
  obtain ⟨q, hq⟩ := hd
  have hq_lt : q < m-1 := by
    apply Nat.lt_of_mul_lt_mul_left
    rw [← hq]; omega
  have : k*q ≤ k*(m-2) := Nat.mul_le_mul_left k (by omega)
  omega

theorem tail_is_zero (k m a t : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m)
    (h1 : 1 + k*(m-2) ≤ t) (h2 : t < k*(m-1)) :
    w k (k*a + (k-1) + t) = 0 := by
  have h2' : t < k*(m-2) + k := by rw [← mkm2 k m hm]; exact h2
  have hs : t - (1 + k*(m-2)) ≤ k-2 := by omega
  have key : k*a + (k-1) + t = k*(a+(m-1)) + (t - (1 + k*(m-2))) := by
    have hta : t = (1 + k*(m-2)) + (t - (1 + k*(m-2))) := by omega
    rw [hta]
    have : k*(a+(m-1)) = k*a + k*(m-1) := Nat.mul_add k a (m-1)
    rw [this]
    have hkm2 : k*(m-1) = k*(m-2) + k := mkm2 k m hm
    rw [hkm2]; omega
  rw [key]
  exact block_zero k (a+(m-1)) (t - (1 + k*(m-2))) hk hs

theorem B_core (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (β : Fin m → ℕ)
    (t : ℕ) (hge : k-1 ≤ t) (ht : t < liftLen k m - 1) :
    sigmaVal k m β (t+1)
      = sigmaVal k (m-1) (fun j => β ⟨j.val+1, by have:=j.isLt; omega⟩) (t-(k-1)) := by
  unfold sigmaVal
  have hts : t + 1 = (t-(k-1)) + k := by omega
  by_cases hd : k ∣ (t-(k-1))
  · have hd1 : k ∣ (t+1) := by rw [hts]; exact Dvd.dvd.add hd (dvd_refl k)
    have hdiv1 : (t+1)/k = (t-(k-1))/k + 1 := by
      rw [hts]
      rw [show (t - (k - 1)) + k = (t - (k - 1)) + 1*k by ring, Nat.add_mul_div_right _ 1 (by omega : 0 < k)]
    have hslt : (t-(k-1))/k < m-1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < k)]
      have hsbound : t-(k-1) < k*(m-1) := by unfold liftLen at ht; omega
      have : (m-1)*k = k*(m-1) := Nat.mul_comm _ _
      omega
    have hdivlt : (t+1)/k < m := by rw [hdiv1]; omega
    rw [dite_eq_left ⟨hd1, hdivlt⟩]
    rw [dite_eq_left ⟨hd, hslt⟩]
    have hidx : (⟨(t+1)/k, hdivlt⟩ : Fin m) = ⟨(t-(k-1))/k + 1, by omega⟩ := by
      apply Fin.ext; exact hdiv1
    rw [hidx]
  · have hd1 : ¬ k ∣ (t+1) := by
      rw [hts]; intro h
      apply hd
      have hk2 : k ∣ k + (t-(k-1)) := by rwa [Nat.add_comm]
      exact (Nat.dvd_add_self_left).mp hk2
    rw [dite_eq_right (by intro c; exact hd1 c.1)]
    rw [dite_eq_right (by intro c; exact hd c.1)]

theorem sigmaVal_off_use (k m : ℕ) (β : Fin m → ℕ) (t : ℕ) (h : ¬ k ∣ t) :
    sigmaVal k m β t = 0 := sigmaVal_off k m β t h

theorem dropFirst_sigma_eq (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (β : Fin m → ℕ) :
    dropFirst (sigmaWord k m β) (by unfold liftLen; omega)
      = (fun t : Fin (liftLen k m - 1) =>
          if h : t.val < k-1 then 0
          else sigmaVal k (m-1) (fun j => β ⟨j.val+1, by have:=j.isLt; omega⟩) (t.val-(k-1))) := by
  funext t
  show sigmaVal k m β (t.val + 1) = _
  by_cases hlt : t.val < k-1
  · rw [dif_pos hlt]
    apply sigmaVal_off k m β (t.val+1)
    intro hd
    have hpos : 0 < t.val + 1 := by omega
    have hltk : t.val + 1 < k := by omega
    obtain ⟨c, hc⟩ := hd
    rcases Nat.eq_zero_or_pos c with hc0 | hcp
    · rw [hc0, Nat.mul_zero] at hc; omega
    · have : k ≤ k*c := by
        calc k = k*1 := by ring
          _ ≤ k*c := Nat.mul_le_mul_left k hcp
      omega
  · rw [dif_neg hlt]
    exact B_core k m hk hm β t.val (by omega) (by have := t.isLt; unfold liftLen at *; omega)

theorem dropLast_sigma_eq (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (β : Fin m → ℕ) :
    dropLast (sigmaWord k m β) (by unfold liftLen; omega)
      = (fun t : Fin (liftLen k m - 1) =>
          if h : t.val < liftLen k (m-1) then
            sigmaVal k (m-1) (fun j => β ⟨j.val, by have:=j.isLt; omega⟩) t.val
          else 0) := by
  funext t
  show sigmaVal k m β t.val = _
  by_cases hlt : t.val < liftLen k (m-1)
  · rw [dif_pos hlt]
    have hlt' : t.val < 1 + k*(m-2) := by rw [← liftLen_pred k m hm]; exact hlt
    unfold sigmaVal
    by_cases hd : k ∣ t.val
    · have hdiv : t.val/k < m := by
        apply Nat.div_lt_of_lt_mul
        have hlt2 : t.val < k*(m-1) := by have := t.isLt; unfold liftLen at this; omega
        have hkm : k*(m-1) ≤ k*m := Nat.mul_le_mul_left k (by omega)
        exact Nat.lt_of_lt_of_le hlt2 hkm
      have hdiv2 : t.val/k < m-1 := div_lt_pred_of k m t.val hk hm hd hlt'
      rw [dite_eq_left ⟨hd, hdiv⟩]
      rw [dite_eq_left ⟨hd, hdiv2⟩]
    · rw [dite_eq_right (by intro c; exact hd c.1)]
      rw [dite_eq_right (by intro c; exact hd c.1)]
  · rw [dif_neg hlt]
    unfold sigmaVal
    rw [dite_eq_right (by
      intro c
      have h1 : 1 + k*(m-2) ≤ t.val := by rw [← liftLen_pred k m hm]; omega
      have h2 : t.val < k*(m-1) := by have := t.isLt; unfold liftLen at this; omega
      exact not_dvd_of k m t.val hk hm h1 h2 c.1)]





theorem sigma_at_witness (k m a : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m)
    (β : Fin m → ℕ) (hβ : ∀ t : Fin m, w k (a + t.val) = β t) (s : ℕ) (hs : s < liftLen k m) :
    w k ((k*a + (k-1)) + s) = sigmaVal k m β s := by
  have hklt := hs
  by_cases hdvd : k ∣ s
  · obtain ⟨j, hj_eq⟩ := hdvd
    have hjlt : j < m := j_lt_m_of k m j (by omega) hm (by rw [← hj_eq]; exact hs)
    have hval : s = k*j := hj_eq
    rw [hval, sigmaVal_col k m hk hm β j hjlt]
    have e : k*a + (k-1) + k*j = k*(a+j) + (k-1) := by
      have : k*a + k*j = k*(a+j) := by ring
      omega
    rw [e, block_last k (a+j) hk]
    have hb : w k (a+j) = β ⟨j, hjlt⟩ := by have := hβ ⟨j, hjlt⟩; simpa using this
    rw [hb]
  · rw [sigmaVal_off k m β s hdvd]
    obtain ⟨j, q, hjlt, hq, heq⟩ := dec_off k m s hk hm hs hdvd
    have e : k*a + (k-1) + s = k*(a+j+1) + q := by
      rw [heq]
      have : k*(a+j+1) = k*a + k*j + k := by ring
      omega
    rw [e, block_zero k (a+j+1) q hk (by omega)]



theorem dropLast_sigma_fact_of (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (β : Fin m → ℕ)
    (hsub : Fact k (m-1) (dropLast β (by omega))) :
    Fact k (liftLen k m - 1) (dropLast (sigmaWord k m β) (by unfold liftLen; omega)) := by
  obtain ⟨a, ha⟩ := hsub
  rw [dropLast_sigma_eq k m hk hm β]
  refine ⟨k*a + (k-1), ?_⟩
  intro t
  have ht := t.isLt
  show w k (k*a + (k-1) + t.val) = (if h : t.val < liftLen k (m-1) then sigmaVal k (m-1) (fun j => β ⟨j.val, by have:=j.isLt; omega⟩) t.val else 0)
  by_cases hlt : t.val < liftLen k (m-1)
  · rw [dif_pos hlt]
    
    have hβ' : ∀ s : Fin (m-1), w k (a + s.val)
        = (fun j => β ⟨j.val, by have:=j.isLt; omega⟩) s := by
      intro s; exact ha s
    apply sigma_at_witness k (m-1) a hk (by omega)
      (fun j => β ⟨j.val, by have:=j.isLt; omega⟩) hβ' t.val
    
    have hle : liftLen k (m-1) ≤ liftLen k m := by
      unfold liftLen; exact Nat.add_le_add_left (Nat.mul_le_mul_left k (by omega)) 1
    omega
  · rw [dif_neg hlt]
    have h1 : 1 + k*(m-2) ≤ t.val := by rw [← liftLen_pred k m hm]; omega
    have h2 : t.val < k*(m-1) := by have := t.isLt; unfold liftLen at this; omega
    exact tail_is_zero k m a t.val hk hm h1 h2


theorem dropFirst_sigma_fact_of (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (β : Fin m → ℕ)
    (hsub : Fact k (m-1) (dropFirst β (by omega))) :
    Fact k (liftLen k m - 1) (dropFirst (sigmaWord k m β) (by unfold liftLen; omega)) := by
  obtain ⟨a, ha⟩ := hsub
  rw [dropFirst_sigma_eq k m hk hm β]
  refine ⟨k*a, ?_⟩
  intro t
  have ht := t.isLt
  show w k (k*a + t.val) = (if h : t.val < k-1 then 0 else sigmaVal k (m-1) (fun j => β ⟨j.val+1, by have:=j.isLt; omega⟩) (t.val-(k-1)))
  by_cases hlt : t.val < k-1
  · rw [dif_pos hlt]
    
    have e : k*a + t.val = k*a + t.val := rfl
    rw [e]; exact block_zero k a t.val hk (by omega)
  · rw [dif_neg hlt]
    
    have hβ' : ∀ s : Fin (m-1), w k (a + s.val)
        = (fun j => β ⟨j.val+1, by have:=j.isLt; omega⟩) s := by
      intro s; exact ha s
    have ht' : t.val - (k-1) < liftLen k (m-1) := by
      rw [liftLen_pred k m hm]   
      have hlm : liftLen k m - 1 = k*(m-1) := by unfold liftLen; omega
      have hkm2 : k*(m-1) = k*(m-2) + k := mkm2 k m hm
      omega
    have key : k*a + t.val = (k*a + (k-1)) + (t.val - (k-1)) := by omega
    rw [key]
    exact sigma_at_witness k (m-1) a hk (by omega)
      (fun j => β ⟨j.val+1, by have:=j.isLt; omega⟩) hβ' (t.val-(k-1)) ht'


theorem fact_sigma_rev (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) (β : Fin m → ℕ)
    (hβ1 : ∀ j, β j ≤ 1) (hzero : ∃ j, β j = 0)
    (hfactor : Fact k (liftLen k m) (sigmaWord k m β)) : Fact k m β := by
  obtain ⟨q, hq⟩ := hfactor
  have hmod : q % k = k-1 := sigma_occ_mod k m q hk hm β hzero hq
  exact ⟨q/k, sigma_rev_at k m q hk hm β hβ1 hmod hq⟩


theorem isMAW_sigma_fwd (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (β : Fin m → ℕ)
    (hβ1 : ∀ j, β j ≤ 1) (hzero : ∃ j, β j = 0)
    (hmaw : IsMAW k m β (by omega)) :
    IsMAW k (liftLen k m) (sigmaWord k m β) (by unfold liftLen; omega) := by
  unfold IsMAW at hmaw ⊢
  obtain ⟨habs, hdf, hdl⟩ := hmaw
  refine ⟨?_, ?_, ?_⟩
  · 
    intro hf
    exact habs (fact_sigma_rev k m hk (by omega) β hβ1 hzero hf)
  · 
    
    exact dropFirst_sigma_fact_of k m hk hm β hdf
  · exact dropLast_sigma_fact_of k m hk hm β hdl

end P93

namespace P93












theorem fact_zero_len (k L : ℕ) (hk : 2 ≤ k) (h : Fact k L (fun _ => 0)) : L < 2*k := by
  by_contra hge
  push Not at hge
  obtain ⟨p, hp⟩ := h
  exact no_two_k_zeros k hk p (fun t ht => by
    have hL : t < L := by omega
    simpa using hp ⟨t, hL⟩)

theorem fact_len_one (k : ℕ) (hk : 2 ≤ k) (u : Fin 1 → ℕ) (hu : u 0 ≤ 1) : Fact k 1 u := by
  have hu0 : u 0 = 0 ∨ u 0 = 1 := by omega
  have hfin : ∀ t : Fin 1, t = 0 := by intro t; exact Fin.ext (by have := t.isLt; omega)
  rcases hu0 with h0 | h1
  · refine ⟨0, ?_⟩
    intro t
    rw [hfin t]
    have hval : (0 : Fin 1).val = 0 := rfl
    rw [hval, Nat.zero_add, w_zero_zero k hk]; exact h0.symm
  · refine ⟨k-1, ?_⟩
    intro t
    rw [hfin t]
    have hval : (0 : Fin 1).val = 0 := rfl
    rw [hval, Nat.add_zero, one_k_sub_1 k hk]; exact h1.symm

theorem sigmaVal_ones_zero (k n : ℕ) (t : ℕ) : sigmaVal k n (fun _ => 1) t = 0 := by
  unfold sigmaVal
  by_cases h : k ∣ t ∧ t / k < n
  · rw [dite_eq_left h]; simp
  · rw [dite_eq_right h]

theorem dropLast_sigma_ones_eq (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (β : Fin m → ℕ)
    (hones : ∀ t : Fin (m-1), (fun s : Fin (m-1) => β ⟨s.val, by have := s.isLt; omega⟩) t = 1) :
    dropLast (sigmaWord k m β) (by unfold liftLen; omega) = (fun _ => 0) := by
  rw [dropLast_sigma_eq k m hk hm β]
  funext t
  show (if h : t.val < liftLen k (m-1) then sigmaVal k (m-1) (fun j => β ⟨j.val, by have := j.isLt; omega⟩) t.val else 0) = 0
  by_cases hlt : t.val < liftLen k (m-1)
  · rw [dif_pos hlt]
    have hb : (fun j : Fin (m-1) => β ⟨j.val, by have := j.isLt; omega⟩) = (fun _ => 1) := by
      funext j; exact hones j
    rw [hb, sigmaVal_ones_zero]
  · rw [dif_neg hlt]

theorem m_eq_two_of_dropLast_fact (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (β : Fin m → ℕ)
    (hones : ∀ t : Fin (m-1), (fun s : Fin (m-1) => β ⟨s.val, by have := s.isLt; omega⟩) t = 1)
    (hf : Fact k (liftLen k m - 1) (dropLast (sigmaWord k m β) (by unfold liftLen; omega))) :
    m = 2 := by
  rw [dropLast_sigma_ones_eq k m hk hm β hones] at hf
  have hlen := fact_zero_len k (liftLen k m - 1) hk hf
  have h2 : liftLen k m - 1 = k*(m-1) := by
    show 1 + k*(m-1) - 1 = k*(m-1)
    rw [Nat.add_sub_cancel_left]
  rw [h2] at hlen
  have hk1 : 0 < k := by omega
  have hlt2 : m - 1 < 2 := by
    have h2k : k*(m-1) < k*2 := by omega
    exact (Nat.mul_lt_mul_left hk1).mp h2k
  omega

theorem dropFirst_sigma_ones_eq (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (β : Fin m → ℕ)
    (hones : ∀ t : Fin (m-1), (fun s : Fin (m-1) => β ⟨s.val+1, by have := s.isLt; omega⟩) t = 1) :
    dropFirst (sigmaWord k m β) (by unfold liftLen; omega) = (fun _ => 0) := by
  rw [dropFirst_sigma_eq k m hk hm β]
  funext t
  show (if h : t.val < k-1 then 0 else sigmaVal k (m-1) (fun j => β ⟨j.val+1, by have := j.isLt; omega⟩) (t.val-(k-1))) = 0
  by_cases hlt : t.val < k-1
  · rw [dif_pos hlt]
  · rw [dif_neg hlt]
    have hb : (fun j : Fin (m-1) => β ⟨j.val+1, by have := j.isLt; omega⟩) = (fun _ => 1) := by
      funext j; exact hones j
    rw [hb, sigmaVal_ones_zero]

theorem m_eq_two_of_dropFirst_fact (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (β : Fin m → ℕ)
    (hones : ∀ t : Fin (m-1), (fun s : Fin (m-1) => β ⟨s.val+1, by have := s.isLt; omega⟩) t = 1)
    (hf : Fact k (liftLen k m - 1) (dropFirst (sigmaWord k m β) (by unfold liftLen; omega))) :
    m = 2 := by
  rw [dropFirst_sigma_ones_eq k m hk hm β hones] at hf
  have hlen := fact_zero_len k (liftLen k m - 1) hk hf
  have h2 : liftLen k m - 1 = k*(m-1) := by
    show 1 + k*(m-1) - 1 = k*(m-1)
    rw [Nat.add_sub_cancel_left]
  rw [h2] at hlen
  have hk1 : 0 < k := by omega
  have hlt2 : m - 1 < 2 := by
    have h2k : k*(m-1) < k*2 := by omega
    exact (Nat.mul_lt_mul_left hk1).mp h2k
  omega

theorem fact_dropLast_sigma_rev (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (β : Fin m → ℕ)
    (hβ1 : ∀ j, β j ≤ 1)
    (hzero : ∃ j : Fin (m-1), (fun t : Fin (m-1) => β ⟨t.val, by have := t.isLt; omega⟩) j = 0)
    (hf : Fact k (liftLen k m - 1) (dropLast (sigmaWord k m β) (by unfold liftLen; omega))) :
    Fact k (m-1) (dropLast β (by omega)) := by
  rw [dropLast_sigma_eq k m hk hm β] at hf
  have hLL' : liftLen k (m-1) ≤ liftLen k m - 1 := by
    have h1 : liftLen k (m-1) = 1 + k*(m-2) := liftLen_pred k m hm
    have h2 : liftLen k m - 1 = k*(m-1) := by
      show 1 + k*(m-1) - 1 = k*(m-1)
      rw [Nat.add_sub_cancel_left]
    have h3 : k*(m-1) = k*(m-2) + k := mkm2 k m hm
    omega
  have hpre := fact_take k (liftLen k m - 1) (liftLen k (m-1))
    (fun s => if h : s.val < liftLen k (m-1) then sigmaVal k (m-1) (fun j => β ⟨j.val, by have := j.isLt; omega⟩) s.val else 0)
    hLL' hf
  have heq : (fun t : Fin (liftLen k (m-1)) =>
      (fun s : Fin (liftLen k m - 1) =>
        if h : s.val < liftLen k (m-1) then sigmaVal k (m-1) (fun j => β ⟨j.val, by have := j.isLt; omega⟩) s.val else 0)
      ⟨t.val, by have := t.isLt; omega⟩)
      = sigmaWord k (m-1) (fun j => β ⟨j.val, by have := j.isLt; omega⟩) := by
    funext t
    show (if h : t.val < liftLen k (m-1) then sigmaVal k (m-1) (fun j => β ⟨j.val, by have := j.isLt; omega⟩) t.val else 0) = sigmaVal k (m-1) (fun j => β ⟨j.val, by have := j.isLt; omega⟩) t.val
    rw [dif_pos t.isLt]
  rw [heq] at hpre
  exact fact_sigma_rev k (m-1) hk (by omega)
    (fun j => β ⟨j.val, by have := j.isLt; omega⟩) (fun j => hβ1 _) hzero hpre

theorem fact_dropFirst_sigma_rev (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (β : Fin m → ℕ)
    (hβ1 : ∀ j, β j ≤ 1)
    (hzero : ∃ j : Fin (m-1), (fun t : Fin (m-1) => β ⟨t.val+1, by have := t.isLt; omega⟩) j = 0)
    (hf : Fact k (liftLen k m - 1) (dropFirst (sigmaWord k m β) (by unfold liftLen; omega))) :
    Fact k (m-1) (dropFirst β (by omega)) := by
  rw [dropFirst_sigma_eq k m hk hm β] at hf
  have hLm : liftLen k m - 1 = k*(m-1) := by
    show 1 + k*(m-1) - 1 = k*(m-1)
    rw [Nat.add_sub_cancel_left]
  have hLp : liftLen k (m-1) = 1 + k*(m-2) := liftLen_pred k m hm
  have hmul : k*(m-1) = k*(m-2) + k := mkm2 k m hm
  have hle : liftLen k (m-1) ≤ liftLen k m - 1 := by omega
  have hshift : liftLen k m - 1 - liftLen k (m-1) = k-1 := by omega
  have hdrop := fact_drop k (liftLen k m - 1) (liftLen k (m-1))
    (fun s => if h : s.val < k-1 then 0 else sigmaVal k (m-1) (fun j => β ⟨j.val+1, by have := j.isLt; omega⟩) (s.val-(k-1)))
    hle hf
  have heq : (fun t : Fin (liftLen k (m-1)) =>
      (fun s : Fin (liftLen k m - 1) =>
        if h : s.val < k-1 then 0 else sigmaVal k (m-1) (fun j => β ⟨j.val+1, by have := j.isLt; omega⟩) (s.val-(k-1)))
      ⟨t.val + (liftLen k m - 1 - liftLen k (m-1)), by omega⟩)
      = sigmaWord k (m-1) (fun j => β ⟨j.val+1, by have := j.isLt; omega⟩) := by
    funext t
    have hge : ¬ (t.val + (liftLen k m - 1 - liftLen k (m-1)) < k-1) := by omega
    show (if h : t.val + (liftLen k m - 1 - liftLen k (m-1)) < k-1 then 0 else
      sigmaVal k (m-1) (fun j => β ⟨j.val+1, by have := j.isLt; omega⟩) (t.val + (liftLen k m - 1 - liftLen k (m-1)) - (k-1))) = sigmaVal k (m-1) (fun j => β ⟨j.val+1, by have := j.isLt; omega⟩) t.val
    rw [dif_neg hge, hshift]
    congr 1
    omega
  rw [heq] at hdrop
  exact fact_sigma_rev k (m-1) hk (by omega)
    (fun j => β ⟨j.val+1, by have := j.isLt; omega⟩) (fun j => hβ1 _) hzero hdrop

theorem sigma_fact_of (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) (β : Fin m → ℕ)
    (h : Fact k m β) : Fact k (liftLen k m) (sigmaWord k m β) := by
  obtain ⟨a, ha⟩ := h
  exact sigma_fact k m a hk hm β ha


theorem isMAW_sigma_bwd (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (β : Fin m → ℕ)
    (hβ1 : ∀ j, β j ≤ 1) (hzero : ∃ j, β j = 0)
    (hmaw : IsMAW k (liftLen k m) (sigmaWord k m β) (by unfold liftLen; omega)) :
    IsMAW k m β (by omega) := by
  unfold IsMAW at hmaw ⊢
  obtain ⟨habs, hdf, hdl⟩ := hmaw
  refine ⟨?_, ?_, ?_⟩
  · 
    intro hbf
    exact habs (sigma_fact_of k m hk (by omega) β hbf)
  · 
    by_cases hz : ∃ j : Fin (m-1), (fun t : Fin (m-1) => β ⟨t.val+1, by have := t.isLt; omega⟩) j = 0
    · exact fact_dropFirst_sigma_rev k m hk hm β hβ1 hz hdf
    · 
      push Not at hz
      have hz1 : ∀ t : Fin (m-1), (fun s : Fin (m-1) => β ⟨s.val+1, by have := s.isLt; omega⟩) t = 1 := by
        intro t
        have h1 := hβ1 ⟨t.val+1, by have := t.isLt; omega⟩
        have h2 := hz t
        show β ⟨t.val+1, by have := t.isLt; omega⟩ = 1
        omega
      have hm2 : m = 2 := m_eq_two_of_dropFirst_fact k m hk hm β hz1 hdf
      subst hm2
      exact fact_len_one k hk _ (hβ1 _)
  · by_cases hz : ∃ j : Fin (m-1), (fun t : Fin (m-1) => β ⟨t.val, by have := t.isLt; omega⟩) j = 0
    · exact fact_dropLast_sigma_rev k m hk hm β hβ1 hz hdl
    · push Not at hz
      have hz1 : ∀ t : Fin (m-1), (fun s : Fin (m-1) => β ⟨s.val, by have := s.isLt; omega⟩) t = 1 := by
        intro t
        have h1 := hβ1 ⟨t.val, by have := t.isLt; omega⟩
        have h2 := hz t
        show β ⟨t.val, by have := t.isLt; omega⟩ = 1
        omega
      have hm2 : m = 2 := m_eq_two_of_dropLast_fact k m hk hm β hz1 hdl
      subst hm2
      exact fact_len_one k hk _ (hβ1 _)



theorem isMAW_sigma_iff (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (β : Fin m → ℕ)
    (hβ1 : ∀ j, β j ≤ 1) (hzero : ∃ j, β j = 0) :
    IsMAW k m β (by omega) ↔ IsMAW k (liftLen k m) (sigmaWord k m β) (by unfold liftLen; omega) :=
  ⟨isMAW_sigma_fwd k m hk hm β hβ1 hzero,
   isMAW_sigma_bwd k m hk hm β hβ1 hzero⟩

end P93

namespace P93

def core (k t : ℕ) : ℕ :=
  if _h : 2 ≤ k ∧ 0 < t ∧ k ∣ t then core k (t / k) else t
termination_by t
decreasing_by
  obtain ⟨_, ht, _⟩ := _h
  exact Nat.div_lt_self ht (by omega)

theorem core_unfold (k t : ℕ) (h : 2 ≤ k ∧ 0 < t ∧ k ∣ t) :
    core k t = core k (t / k) := by
  conv => lhs; rw [core]; rw [dite_eq_left h]

theorem core_stop (k t : ℕ) (h : ¬(2 ≤ k ∧ 0 < t ∧ k ∣ t)) :
    core k t = t := by
  conv => lhs; rw [core]; rw [dite_eq_right h]


theorem core_not_dvd (k t : ℕ) (hk : 2 ≤ k) (ht : 0 < t) : ¬ k ∣ core k t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases h : 2 ≤ k ∧ 0 < t ∧ k ∣ t
    · rw [core_unfold k t h]
      exact ih (t / k) (Nat.div_lt_self h.2.1 (by omega))
        (Nat.div_pos (Nat.le_of_dvd ht h.2.2) (by omega))
    · rw [core_stop k t h]
      exact fun hd => h ⟨hk, ht, hd⟩


theorem core_mul (k t : ℕ) (hk : 2 ≤ k) (ht : 0 < t) : core k (k*t) = core k t := by
  have hpos : 0 < k*t := by positivity
  have hdvd : k ∣ k*t := ⟨t, rfl⟩
  rw [core_unfold k (k*t) ⟨hk, hpos, hdvd⟩, Nat.mul_div_cancel_left t (by omega)]


theorem core_pos (k t : ℕ) (hk : 2 ≤ k) (ht : 0 < t) : 0 < core k t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases h : 2 ≤ k ∧ 0 < t ∧ k ∣ t
    · rw [core_unfold k t h]
      exact ih (t / k) (Nat.div_lt_self h.2.1 (by omega)) (Nat.div_pos (Nat.le_of_dvd ht h.2.2) (by omega))
    · rw [core_stop k t h]; exact ht

end P93

namespace P93


def phi (k j : ℕ) : ℕ :=
  if j = 2*k - 1 then 2 else if 2 ≤ j ∧ j ≤ 2*k - 2 then 1 else 0


theorem core_decomp (k t : ℕ) (hk : 2 ≤ k) (ht : 0 < t) :
    ∃ e, t = core k t * k^e := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases h : 2 ≤ k ∧ 0 < t ∧ k ∣ t
    · obtain ⟨e, he⟩ := ih (t / k) (Nat.div_lt_self h.2.1 (by omega))
        (Nat.div_pos (Nat.le_of_dvd ht h.2.2) (by omega))
      have hct : core k t = core k (t/k) := core_unfold k t h
      have hdiv : t = k * (t/k) := (Nat.mul_div_cancel' h.2.2).symm
      refine ⟨e+1, ?_⟩
      calc t = k * (t/k) := hdiv
        _ = k * (core k (t/k) * k^e) := congrArg (fun x => k * x) he
        _ = core k (t/k) * k^(e+1) := by ring
        _ = core k t * k^(e+1) := by rw [hct]
    · exact ⟨0, by rw [core_stop k t h, pow_zero, mul_one]⟩

end P93

namespace P93


theorem core_two_odd (t : ℕ) (ht : 0 < t) : ¬ 2 ∣ core 2 t := core_not_dvd 2 t (by norm_num) ht


theorem core_two_pow (e : ℕ) : core 2 (3 * 2^e) = 3 := by
  induction e with
  | zero => rw [pow_zero, Nat.mul_one, core_stop 2 3 (by decide)]
  | succ e ih =>
    have hpos : 0 < 3 * 2^e := by positivity
    have hdvd : 2 ∣ 2 * (3 * 2^e) := ⟨3*2^e, rfl⟩
    have hstep : 3 * 2^(e+1) = 2 * (3 * 2^e) := by rw [pow_succ]; ring
    rw [hstep]
    rw [core_unfold 2 (2*(3*2^e)) ⟨by norm_num, by positivity, hdvd⟩,
        Nat.mul_div_cancel_left (3*2^e) (by norm_num), ih]


theorem core_two_eq_three_iff (t : ℕ) (ht : 0 < t) :
    core 2 t = 3 ↔ ∃ e, t = 3 * 2^e := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := core_decomp 2 t (by norm_num) ht
    refine ⟨e, ?_⟩
    rw [he, ← h]
  · rintro ⟨e, rfl⟩
    exact core_two_pow e

end P93

namespace P93


theorem phi_two_ne_zero (j : ℕ) (hj : 0 < j) (hodd : ¬ 2 ∣ j) :
    phi 2 j ≠ 0 ↔ j = 3 := by
  unfold phi
  have h31 : 2 * 2 - 1 = 3 := by norm_num
  have h32 : 2 * 2 - 2 = 2 := by norm_num
  rw [h31, h32]
  by_cases h3 : j = 3
  · subst h3; simp
  · have hzero : phi 2 j = 0 := by
      unfold phi
      rw [if_neg h3, if_neg]
      rintro ⟨h2a, h2b⟩
      have : j = 2 := by omega
      subst this
      exact hodd ⟨1, rfl⟩
    constructor
    · intro hne; exact absurd hzero hne
    · intro h; exact absurd h h3


theorem closed_form_two (L : ℕ) (hL : 3 ≤ L) :
    phi 2 (core 2 (L-1)) ≠ 0 ↔ ∃ e, L = 3 * 2^e + 1 := by
  have ht : 0 < L - 1 := by omega
  have hpos : 0 < core 2 (L-1) := core_pos 2 (L-1) (by norm_num) ht
  have hodd : ¬ 2 ∣ core 2 (L-1) := core_two_odd (L-1) ht
  rw [phi_two_ne_zero _ hpos hodd, core_two_eq_three_iff (L-1) ht]
  constructor
  · rintro ⟨e, he⟩; exact ⟨e, by omega⟩
  · rintro ⟨e, he⟩; exact ⟨e, by omega⟩

end P93

namespace P93


theorem phi_top (k : ℕ) (hk : 1 ≤ k) : phi k (2*k - 1) = 2 := by
  unfold phi; rw [if_pos rfl]



theorem phi_two_core_val (L : ℕ) (hL : 3 ≤ L) :
    phi 2 (core 2 (L-1)) = 2 ↔ ∃ e, L = 3 * 2^e + 1 := by
  have ht : 0 < L - 1 := by omega
  have hpos : 0 < core 2 (L-1) := core_pos 2 (L-1) (by norm_num) ht
  have hodd : ¬ 2 ∣ core 2 (L-1) := core_two_odd (L-1) ht
  constructor
  · intro h
    have hne : phi 2 (core 2 (L-1)) ≠ 0 := by omega
    exact (closed_form_two L hL).1 hne
  · rintro ⟨e, he⟩
    have hc : core 2 (L-1) = 3 := (core_two_eq_three_iff (L-1) ht).2 ⟨e, by omega⟩
    rw [hc]; exact phi_top 2 (by norm_num)

end P93

namespace P93



theorem closed_form_two_lengthset (L : ℕ) (hL : 2 ≤ L) :
    (L = 2 ∨ phi 2 (core 2 (L-1)) ≠ 0) ↔ (L = 2 ∨ ∃ e, L = 3 * 2^e + 1) := by
  rcases Nat.lt_or_ge L 3 with h | h
  · have h2 : L = 2 := by omega
    subst h2; simp
  · have hcf := closed_form_two L h
    constructor
    · rintro (h2 | hne)
      · exact Or.inl h2
      · exact Or.inr (hcf.1 hne)
    · rintro (h2 | ⟨e, he⟩)
      · exact Or.inl h2
      · exact Or.inr (hcf.2 ⟨e, he⟩)

end P93

namespace P93


theorem core_dvd (k t : ℕ) (hk : 2 ≤ k) (ht : 0 < t) : core k t ∣ t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases h : 2 ≤ k ∧ 0 < t ∧ k ∣ t
    · obtain ⟨c, hc⟩ := ih (t / k) (Nat.div_lt_self h.2.1 (by omega))
        (Nat.div_pos (Nat.le_of_dvd ht h.2.2) (by omega))
      have hct : core k t = core k (t/k) := core_unfold k t h
      have hdiv : t = k * (t/k) := (Nat.mul_div_cancel' h.2.2).symm
      refine ⟨k * c, ?_⟩
      calc t = k * (t/k) := hdiv
        _ = k * (core k (t/k) * c) := congrArg (fun x => k * x) hc
        _ = core k (t/k) * (k * c) := by ring
        _ = core k t * (k * c) := by rw [hct]
    · rw [core_stop k t h]


theorem core_le (k t : ℕ) (hk : 2 ≤ k) (ht : 0 < t) : core k t ≤ t :=
  Nat.le_of_dvd ht (core_dvd k t hk ht)


theorem phi_le_two (k j : ℕ) : phi k j ≤ 2 := by
  unfold phi
  split_ifs <;> omega

end P93

namespace P93


theorem phi_ne_zero_iff (k j : ℕ) (hk : 2 ≤ k) :
    phi k j ≠ 0 ↔ 2 ≤ j ∧ j ≤ 2*k - 1 := by
  unfold phi
  by_cases h1 : j = 2*k - 1
  · rw [if_pos h1]
    constructor
    · intro _; omega
    · intro _; norm_num
  · rw [if_neg h1]
    by_cases h2 : 2 ≤ j ∧ j ≤ 2*k - 2
    · rw [if_pos h2]
      constructor
      · intro _; omega
      · intro _; norm_num
    · rw [if_neg h2]
      constructor
      · intro h; exact absurd rfl h
      · rintro ⟨ha, hb⟩
        exact absurd ⟨ha, by omega⟩ h2


theorem phi_eq_zero_iff (k j : ℕ) (hk : 2 ≤ k) :
    phi k j = 0 ↔ (j < 2 ∨ 2*k - 1 < j) := by
  have h := phi_ne_zero_iff k j hk
  constructor
  · intro h0
    by_contra hc; push_neg at hc
    exact (h.2 hc) h0
  · intro hc
    by_contra hne
    have h2 := h.1 hne
    omega
end P93

namespace P93












def zeroWord (L : ℕ) : Fin L → ℕ := fun _ => 0

@[simp] theorem zeroWord_apply (L : ℕ) (t : Fin L) : zeroWord L t = 0 := rfl


def MAWset (k L : ℕ) (h : 1 ≤ L) : Set (Fin L → ℕ) := {u | IsMAW k L u h}


theorem fact_zero_max (k : ℕ) (hk : 2 ≤ k) : Fact k (2*k-1) (fun _ => (0:ℕ)) := by
  refine ⟨k*k - k, ?_⟩
  intro t
  show w k (k*k - k + t.val) = 0
  exact zero_block k t.val hk (by have := t.isLt; exact this)


theorem fact_zero_of_le (k L : ℕ) (hk : 2 ≤ k) (hL : L ≤ 2*k-1) :
    Fact k L (fun _ => (0:ℕ)) := by
  have hmax := fact_zero_max k hk
  exact fact_take k (2*k-1) L (fun _ => 0) hL hmax


theorem not_fact_zero_of_ge (k L : ℕ) (hk : 2 ≤ k) (hL : 2*k ≤ L) :
    ¬ Fact k L (fun _ => (0:ℕ)) := by
  intro h
  have := fact_zero_len k L hk h
  omega

theorem dropFirst_zero (L : ℕ) (h : 1 ≤ L) :
    dropFirst (zeroWord L) h = (fun _ => 0) := rfl
theorem dropLast_zero (L : ℕ) (h : 1 ≤ L) :
    dropLast (zeroWord L) h = (fun _ => 0) := rfl


theorem family1_maw (k L : ℕ) (hk : 2 ≤ k) (h : 1 ≤ L) :
    IsMAW k L (zeroWord L) h ↔ L = 2*k := by
  constructor
  · intro hm
    obtain ⟨hnf, hdf, _hdl⟩ := hm
    have hdf' : Fact k (L-1) (fun _ => (0:ℕ)) := by rw [dropFirst_zero] at hdf; exact hdf
    have hge : 2*k ≤ L := by
      by_contra hlt; push Not at hlt
      exact hnf (fact_zero_of_le k L hk (by omega))
    have hle : L ≤ 2*k := by
      have := fact_zero_len k (L-1) hk hdf'
      omega
    omega
  · intro hL
    subst hL
    refine ⟨?_, ?_, ?_⟩
    · exact not_fact_zero_of_ge k (2*k) hk (by omega)
    · rw [dropFirst_zero]; exact fact_zero_of_le k (2*k-1) hk (by omega)
    · rw [dropLast_zero]; exact fact_zero_of_le k (2*k-1) hk (by omega)


theorem family1_mem (k L : ℕ) (hk : 2 ≤ k) (h : 1 ≤ L) :
    zeroWord L ∈ MAWset k L h ↔ L = 2*k := family1_maw k L hk h

end P93

namespace P93










theorem family2_mem (k L : ℕ) (hk : 2 ≤ k) (hL : 2 ≤ L) (h : 1 ≤ L) :
    twoEndsWord L ∈ MAWset k L h ↔ (L ≤ 2*k ∧ L ≠ k+1) := by
  unfold MAWset
  rw [Set.mem_ofPred_eq]
  exact family2_maw k L hk hL


theorem zeroWord_ne_twoEnds (L : ℕ) (hL : 2 ≤ L) : zeroWord L ≠ twoEndsWord L := by
  intro h
  have h0 : zeroWord L ⟨0, by omega⟩ = twoEndsWord L ⟨0, by omega⟩ := by rw [h]
  simp only [zeroWord_apply] at h0
  unfold twoEndsWord at h0
  rw [ite_eq_left (Or.inl rfl)] at h0
  omega



theorem family1_family2_share_length_distinct (k : ℕ) (hk : 2 ≤ k) :
    zeroWord (2*k) ∈ MAWset k (2*k) (by omega) ∧
    twoEndsWord (2*k) ∈ MAWset k (2*k) (by omega) ∧
    zeroWord (2*k) ≠ twoEndsWord (2*k) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (family1_mem k (2*k) hk (by omega)).2 rfl
  · exact (family2_mem k (2*k) hk (by omega) (by omega)).2 ⟨by omega, by omega⟩
  · exact zeroWord_ne_twoEnds (2*k) (by omega)

end P93

namespace P93










theorem family3_mem (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (β : Fin m → ℕ)
    (hβ1 : ∀ j, β j ≤ 1) (hzero : ∃ j, β j = 0) :
    sigmaWord k m β ∈ MAWset k (liftLen k m) (by unfold liftLen; omega) ↔
    β ∈ MAWset k m (by omega) := by
  unfold MAWset
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  exact (isMAW_sigma_iff k m hk hm β hβ1 hzero).symm


theorem liftLen_mod (k m : ℕ) : liftLen k m % k = 1 % k := by
  unfold liftLen
  rw [Nat.add_mul_mod_self_left]

end P93

namespace P93












theorem fact_values_le_one (k L : ℕ) (u : Fin L → ℕ) (hu : Fact k L u) : ∀ t, u t ≤ 1 := by
  obtain ⟨p, hp⟩ := hu
  intro t
  rw [← hp t]
  exact w_le_one k (p + t.val)


theorem maw_values_le_one (k L : ℕ) (hL : 2 ≤ L) (u : Fin L → ℕ) (h : 1 ≤ L)
    (hu : IsMAW k L u h) : ∀ t, u t ≤ 1 := by
  obtain ⟨_, hdf, hdl⟩ := hu
  have hf1 := fact_values_le_one k (L-1) (dropFirst u h) hdf
  have hf2 := fact_values_le_one k (L-1) (dropLast u h) hdl
  intro t
  rcases Nat.eq_zero_or_pos t.val with h0 | hpos
  · have e : (dropLast u h) ⟨0, by omega⟩ = u t := by
      unfold dropLast; congr 1; apply Fin.ext; show (0:ℕ) = t.val; omega
    rw [← e]; exact hf2 ⟨0, by omega⟩
  · have ht1 : t.val - 1 < L - 1 := by have := t.isLt; omega
    have e : (dropFirst u h) ⟨t.val - 1, ht1⟩ = u t := by
      unfold dropFirst; congr 1; apply Fin.ext; show t.val - 1 + 1 = t.val; omega
    rw [← e]; exact hf1 ⟨t.val - 1, ht1⟩


theorem mawset_values_le_one (k L : ℕ) (hL : 2 ≤ L) (h : 1 ≤ L)
    (u : Fin L → ℕ) (hu : u ∈ MAWset k L h) : ∀ t, u t ≤ 1 := by
  rw [show u ∈ MAWset k L h ↔ IsMAW k L u h from by
        unfold MAWset; rw [Set.mem_ofPred_eq]] at hu
  exact maw_values_le_one k L hL u h hu


def encodeBinary {L : ℕ} (u : Fin L → ℕ) (hu : ∀ t, u t ≤ 1) : Fin L → Fin 2 :=
  fun t => ⟨u t, by have := hu t; omega⟩


theorem mawset_subset_range (k L : ℕ) (hL : 2 ≤ L) (h : 1 ≤ L) :
    MAWset k L h ⊆ Set.range (fun (v : Fin L → Fin 2) (t : Fin L) => (v t : ℕ)) := by
  intro u hu
  refine ⟨encodeBinary u (mawset_values_le_one k L hL h u hu), ?_⟩
  funext t
  show (encodeBinary u (mawset_values_le_one k L hL h u hu) t : ℕ) = u t
  rfl


theorem mawset_finite (k L : ℕ) (hL : 2 ≤ L) (h : 1 ≤ L) : (MAWset k L h).Finite :=
  Set.Finite.subset (Set.finite_range _) (mawset_subset_range k L hL h)



theorem mawset_ncard_le (k L : ℕ) (hL : 2 ≤ L) (h : 1 ≤ L) :
    (MAWset k L h).ncard ≤ 2 ^ L := by
  have h1 : (MAWset k L h).ncard
      ≤ (Set.range (fun (v : Fin L → Fin 2) (t : Fin L) => (v t : ℕ))).ncard :=
    Set.ncard_le_ncard (mawset_subset_range k L hL h) (Set.finite_range _)
  have h2 : (Set.range (fun (v : Fin L → Fin 2) (t : Fin L) => (v t : ℕ))).ncard ≤ 2 ^ L := by
    have hr : Set.range (fun (v : Fin L → Fin 2) (t : Fin L) => (v t : ℕ))
        = (fun (v : Fin L → Fin 2) (t : Fin L) => (v t : ℕ)) '' Set.univ := by rw [Set.image_univ]
    rw [hr]
    calc ((fun (v : Fin L → Fin 2) (t : Fin L) => (v t : ℕ)) '' Set.univ).ncard
          ≤ Set.univ.ncard := Set.ncard_image_le (Set.toFinite _)
      _ = Nat.card (Fin L → Fin 2) := Set.ncard_univ _
      _ = 2 ^ L := by rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  calc (MAWset k L h).ncard
        ≤ (Set.range (fun (v : Fin L → Fin 2) (t : Fin L) => (v t : ℕ))).ncard := h1
    _ ≤ 2 ^ L := h2

end P93

namespace P93












theorem dropFirst_firstOne (L : ℕ) (h : 1 ≤ L) :
    dropFirst (firstOne L) h = (fun _ => 0) := by
  funext t
  unfold dropFirst firstOne
  show (if (⟨t.val + 1, _⟩ : Fin L).val = 0 then (1:ℕ) else 0) = 0
  rw [ite_eq_right (by simp)]

theorem dropLast_lastOne (L : ℕ) (h : 1 ≤ L) :
    dropLast (lastOne L) h = (fun _ => 0) := by
  funext t
  unfold dropLast lastOne
  show (if (⟨t.val, _⟩ : Fin L).val = L - 1 then (1:ℕ) else 0) = 0
  rw [ite_eq_right (by simp; have := t.isLt; omega)]


theorem firstOne_not_mem (k L : ℕ) (hk : 2 ≤ k) (h : 1 ≤ L) :
    firstOne L ∉ MAWset k L h := by
  rw [show firstOne L ∈ MAWset k L h ↔ IsMAW k L (firstOne L) h from by
        unfold MAWset; rw [Set.mem_ofPred_eq]]
  intro hm
  obtain ⟨hnf, hdf, _⟩ := hm
  by_cases hL2k : L ≤ 2*k
  · exact hnf ((firstOne_fact k L hk h).2 hL2k)
  · push Not at hL2k
    have hz : Fact k (L-1) (fun _ => 0) := by rw [← dropFirst_firstOne L h]; exact hdf
    have := fact_zero_len k (L-1) hk hz
    omega


theorem lastOne_not_mem (k L : ℕ) (hk : 2 ≤ k) (h : 1 ≤ L) :
    lastOne L ∉ MAWset k L h := by
  rw [show lastOne L ∈ MAWset k L h ↔ IsMAW k L (lastOne L) h from by
        unfold MAWset; rw [Set.mem_ofPred_eq]]
  intro hm
  obtain ⟨hnf, _, hdl⟩ := hm
  by_cases hL2k : L ≤ 2*k
  · exact hnf ((lastOne_fact k L hk h).2 hL2k)
  · push Not at hL2k
    have hz : Fact k (L-1) (fun _ => 0) := by rw [← dropLast_lastOne L h]; exact hdl
    have := fact_zero_len k (L-1) hk hz
    omega





theorem ends_only_both_ends_one (k L : ℕ) (hk : 2 ≤ k) (hL : 2 ≤ L) (h : 1 ≤ L)
    (u : Fin L → ℕ) (hu : u ∈ MAWset k L h)
    (hsup : ∀ t, u t = 1 → (t.val = 0 ∨ t.val = L - 1)) (hne : ∃ t, u t = 1) :
    u ⟨0, by omega⟩ = 1 ∧ u ⟨L-1, by omega⟩ = 1 := by
  have hu1 : ∀ t, u t ≤ 1 := mawset_values_le_one k L hL h u hu
  constructor
  · by_contra hc
    have hc0 : u ⟨0, by omega⟩ = 0 := by have := hu1 ⟨0, by omega⟩; omega
    have heq : u = lastOne L := by
      funext t
      unfold lastOne
      rcases Nat.eq_zero_or_pos t.val with ht0 | htpos
      · rw [ite_eq_right (by omega)]
        have ht : t = ⟨0, by omega⟩ := Fin.ext (by simp [ht0])
        rw [ht]; exact hc0
      · by_cases hlast : t.val = L - 1
        · rw [ite_eq_left hlast]
          obtain ⟨s, hs⟩ := hne
          rcases hsup s hs with h1 | h1
          · exfalso
            have hs0 : s = ⟨0, by omega⟩ := Fin.ext h1
            rw [hs0] at hs; exact hc hs
          · have hst : s = t := Fin.ext (by rw [h1, hlast])
            rw [← hst]; exact hs
        · rw [ite_eq_right hlast]
          by_contra hne0
          have h1t : u t = 1 := by have := hu1 t; omega
          rcases hsup t h1t with h1a | h1a
          · have ht : t = ⟨0, by omega⟩ := Fin.ext h1a
            exact hne0 (ht ▸ hc0)
          · exact hlast h1a
    rw [heq] at hu
    exact lastOne_not_mem k L hk h hu
  · by_contra hc
    have hc0 : u ⟨L-1, by omega⟩ = 0 := by have := hu1 ⟨L-1, by omega⟩; omega
    have heq : u = firstOne L := by
      funext t
      unfold firstOne
      rcases Nat.eq_zero_or_pos t.val with ht0 | htpos
      · rw [ite_eq_left ht0]
        obtain ⟨s, hs⟩ := hne
        rcases hsup s hs with h1 | h1
        · have hst : s = t := Fin.ext (by rw [h1, ht0])
          rw [← hst]; exact hs
        · exfalso
          have hsL : s = ⟨L-1, by omega⟩ := Fin.ext h1
          rw [hsL] at hs; exact hc hs
      · rw [ite_eq_right (by omega)]
        by_contra hne0
        have h1t : u t = 1 := by have := hu1 t; omega
        rcases hsup t h1t with h1a | h1a
        · omega
        · have ht : t = ⟨L-1, by omega⟩ := Fin.ext h1a
          exact hne0 (ht ▸ hc0)
    rw [heq] at hu
    exact firstOne_not_mem k L hk h hu




theorem ends_only_eq_twoEnds (k L : ℕ) (hk : 2 ≤ k) (hL : 2 ≤ L) (h : 1 ≤ L)
    (u : Fin L → ℕ) (hu : u ∈ MAWset k L h)
    (hsup : ∀ t, u t = 1 → (t.val = 0 ∨ t.val = L - 1)) (hne : ∃ t, u t = 1) :
    u = twoEndsWord L := by
  have hends := ends_only_both_ends_one k L hk hL h u hu hsup hne
  have hu1 : ∀ t, u t ≤ 1 := mawset_values_le_one k L hL h u hu
  funext t
  unfold twoEndsWord
  rcases Nat.eq_zero_or_pos t.val with ht0 | htpos
  · rw [ite_eq_left (Or.inl ht0)]
    have ht : t = ⟨0, by omega⟩ := Fin.ext (by simp [ht0])
    rw [ht]; exact hends.1
  · by_cases hlast : t.val = L - 1
    · rw [ite_eq_left (Or.inr hlast)]
      have ht : t = ⟨L-1, by omega⟩ := Fin.ext (by simp [hlast])
      rw [ht]; exact hends.2
    · rw [ite_eq_right (by omega)]
      by_contra hne0
      have h1t : u t = 1 := by have := hu1 t; omega
      rcases hsup t h1t with h1a | h1a
      · omega
      · exact hlast h1a





theorem caseB_maw_iff (k L : ℕ) (hk : 2 ≤ k) (hL : 2 ≤ L) (h : 1 ≤ L)
    (u : Fin L → ℕ)
    (hsup : ∀ t, u t = 1 → (t.val = 0 ∨ t.val = L - 1)) (hne : ∃ t, u t = 1) :
    u ∈ MAWset k L h ↔ u = twoEndsWord L ∧ (L ≤ 2*k ∧ L ≠ k+1) := by
  constructor
  · intro hu
    have heq := ends_only_eq_twoEnds k L hk hL h u hu hsup hne
    refine ⟨heq, ?_⟩
    rw [heq] at hu
    exact (family2_mem k L hk hL h).1 hu
  · rintro ⟨heq, hcond⟩
    rw [heq]
    exact (family2_mem k L hk hL h).2 hcond


















theorem next_one_gap (k i j : ℕ) (hk : 2 ≤ k) (hij : i < j)
    (hi : w k i = 1) (hj : w k j = 1)
    (hbetween : ∀ t, i < t → t < j → w k t = 0) :
    j - i = k ∨ j - i = 2*k := by
  have hik : i % k = k - 1 := w_one_mod k i hk hi
  have hjk : j % k = k - 1 := w_one_mod k j hk hj
  have hdi : i = k*(i/k) + (k-1) := by conv_lhs => rw [← Nat.div_add_mod i k, hik]
  have hdj : j = k*(j/k) + (k-1) := by conv_lhs => rw [← Nat.div_add_mod j k, hjk]
  have hsub : j - i = k*(j/k) - k*(i/k) := by omega
  have hfac : k*(j/k) - k*(i/k) = k*(j/k - i/k) := (Nat.mul_sub_left_distrib k (j/k) (i/k)).symm
  have hji : j - i = k*(j/k - i/k) := by rw [hsub, hfac]
  have hs1 : 1 ≤ j/k - i/k := by
    rcases Nat.eq_zero_or_pos (j/k - i/k) with h0 | hpos
    · rw [h0, Nat.mul_zero] at hji; omega
    · exact hpos
  have hs2 : j/k - i/k ≤ 2 := by
    by_contra hc
    push Not at hc
    have hbig : 2*k < j - i := by rw [hji]; nlinarith [hk]
    have hz : ∀ t, t < 2*k → w k ((i+1) + t) = 0 := by
      intro t ht
      apply hbetween <;> omega
    exact no_two_k_zeros k hk (i+1) hz
  have hq : j/k - i/k = 1 ∨ j/k - i/k = 2 := by omega
  rcases hq with hq | hq
  · left; rw [hji, hq, Nat.mul_one]
  · right; rw [hji, hq]; ring



theorem maw_consec_ones_gap (k L : ℕ) (hk : 2 ≤ k) (hL : 2 ≤ L) (h : 1 ≤ L)
    (u : Fin L → ℕ) (hu : u ∈ MAWset k L h)
    (a b : ℕ) (haL : a < L) (hbL : b < L) (hab : a < b)
    (hua : u ⟨a, haL⟩ = 1) (hub : u ⟨b, hbL⟩ = 1)
    (hbetween : ∀ (t : ℕ) (htL : t < L), a < t → t < b → u ⟨t, htL⟩ = 0)
    (hnotends : ¬ (a = 0 ∧ b = L - 1)) :
    b - a = k ∨ b - a = 2*k := by
  have hu_maw : IsMAW k L u h := by
    rw [show u ∈ MAWset k L h ↔ IsMAW k L u h from by
        unfold MAWset; rw [Set.mem_ofPred_eq]] at hu; exact hu
  obtain ⟨_, hdf, hdl⟩ := hu_maw
  rcases Nat.eq_zero_or_pos a with ha0 | hapos
  · obtain ⟨p, hp⟩ := hdl
    have keyL : ∀ (t : ℕ) (ht : t < L-1), w k (p + t) = u ⟨t, by omega⟩ := by
      intro t ht
      have h1 := hp ⟨t, ht⟩
      simpa [dropLast] using h1
    have hbL2 : b < L - 1 := by omega
    have hi : w k p = 1 := by
      have h := keyL 0 (by omega)
      rw [Nat.add_zero] at h
      rw [h]
      have e : (⟨0, by omega⟩ : Fin L) = ⟨a, haL⟩ := Fin.ext (by show (0:ℕ) = a; omega)
      rw [e, hua]
    have hj : w k (p + b) = 1 := by
      have h := keyL b hbL2
      rw [h]
      have e : (⟨b, by omega⟩ : Fin L) = ⟨b, hbL⟩ := Fin.ext rfl
      rw [e, hub]
    have hbtw : ∀ t, p < t → t < p + b → w k t = 0 := by
      intro t hit htj
      have htp : t - p < L - 1 := by omega
      have h := keyL (t - p) htp
      rw [show p + (t - p) = t from by omega] at h
      rw [h]
      rw [hbetween (t - p) (by omega) (by omega) (by omega)]
    have g := next_one_gap k p (p + b) hk (by omega) hi hj hbtw
    have e : p + b - p = b := by omega
    rw [e] at g
    simpa [ha0] using g
  · obtain ⟨p, hp⟩ := hdf
    have keyF : ∀ (t : ℕ) (ht : t < L-1), w k (p + t) = u ⟨t+1, by omega⟩ := by
      intro t ht
      have h1 := hp ⟨t, ht⟩
      simpa [dropFirst] using h1
    have haL2 : a - 1 < L - 1 := by omega
    have hbL2 : b - 1 < L - 1 := by omega
    have hi : w k (p + (a - 1)) = 1 := by
      have h := keyF (a - 1) haL2
      rw [h]
      have e : (⟨a - 1 + 1, by omega⟩ : Fin L) = ⟨a, haL⟩ := Fin.ext (by show a - 1 + 1 = a; omega)
      rw [e, hua]
    have hj : w k (p + (b - 1)) = 1 := by
      have h := keyF (b - 1) hbL2
      rw [h]
      have e : (⟨b - 1 + 1, by omega⟩ : Fin L) = ⟨b, hbL⟩ := Fin.ext (by show b - 1 + 1 = b; omega)
      rw [e, hub]
    have hbtw : ∀ t, p + (a - 1) < t → t < p + (b - 1) → w k t = 0 := by
      intro t hit htj
      have htp : t - p < L - 1 := by omega
      have h := keyF (t - p) htp
      rw [show p + (t - p) = t from by omega] at h
      rw [h]
      rw [hbetween (t - p + 1) (by omega) (by omega) (by omega)]
    have g := next_one_gap k (p + (a - 1)) (p + (b - 1)) hk (by omega) hi hj hbtw
    have e : p + (b - 1) - (p + (a - 1)) = b - a := by omega
    rw [e] at g
    simpa using g





theorem maw_ones_same_residue (k L : ℕ) (hk : 2 ≤ k) (hL : 2 ≤ L) (h : 1 ≤ L)
    (u : Fin L → ℕ) (hu : u ∈ MAWset k L h)
    (hint : ∃ (s : ℕ) (hs : s < L), 1 ≤ s ∧ s ≤ L - 2 ∧ u ⟨s, hs⟩ = 1) :
    ∀ (a b : ℕ) (haL : a < L) (hbL : b < L),
      u ⟨a, haL⟩ = 1 → u ⟨b, hbL⟩ = 1 → a % k = b % k := by
  obtain ⟨s, hsL, hs1, hsL2, hus⟩ := hint
  have hu1 : ∀ t, u t ≤ 1 := mawset_values_le_one k L hL h u hu
  have gapmod : ∀ (a b : ℕ) (haL : a < L) (hbL : b < L),
      u ⟨a, haL⟩ = 1 → u ⟨b, hbL⟩ = 1 → a < b →
      (∀ (c : ℕ) (hcL : c < L), a < c → c < b → u ⟨c, hcL⟩ = 0) →
      b % k = a % k := by
    intro a b haL hbL hua hub hab hbtw
    have hnotends : ¬ (a = 0 ∧ b = L - 1) := by
      rintro ⟨rfl, rfl⟩
      have hz := hbtw s hsL (by omega) (by omega)
      rw [hus] at hz; omega
    have g := maw_consec_ones_gap k L hk hL h u hu a b haL hbL hab hua hub hbtw hnotends
    have hz : (b - a) % k = 0 := by rcases g with g | g <;> rw [g] <;> simp
    have hb : b = a + (b - a) := by omega
    conv_lhs => rw [hb]
    rw [Nat.add_mod, hz, Nat.add_zero, Nat.mod_mod]
  have main : ∀ d (a b : ℕ) (haL : a < L) (hbL : b < L), b - a = d →
      u ⟨a, haL⟩ = 1 → u ⟨b, hbL⟩ = 1 → a < b → a % k = b % k := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro a b haL hbL hd hua hub hab
      by_cases hmid : ∃ (c : ℕ) (hcL : c < L), a < c ∧ c < b ∧ u ⟨c, hcL⟩ = 1
      · obtain ⟨c, hcL, hac, hcb, huc⟩ := hmid
        have h1 : c % k = a % k := by
          exact (ih (c - a) (by omega) a c haL hcL (by omega) hua huc hac).symm
        have h2 : b % k = c % k := by
          exact (ih (b - c) (by omega) c b hcL hbL (by omega) huc hub hcb).symm
        rw [h2, h1]
      · push Not at hmid
        have hbtw : ∀ (c : ℕ) (hcL : c < L), a < c → c < b → u ⟨c, hcL⟩ = 0 := by
          intro c hcL hac hcb
          have := hmid c hcL hac hcb
          have := hu1 ⟨c, hcL⟩; omega
        exact (gapmod a b haL hbL hua hub hab hbtw).symm
  intro a b haL hbL hua hub
  rcases lt_trichotomy a b with hab | hab | hab
  · exact main (b - a) a b haL hbL rfl hua hub hab
  · subst hab; rfl
  · exact (main (a - b) b a hbL haL rfl hub hua hab).symm












theorem mod_succ_eq_zero_of_pred_mod (k a : ℕ) (hk : 2 ≤ k) (h : a % k = k - 1) :
    (a + 1) % k = 0 := by
  rw [Nat.add_mod, h, Nat.mod_eq_of_lt (by omega : 1 < k)]
  have e : k - 1 + 1 = k := by omega
  rw [e, Nat.mod_self]


theorem mod_add_shift_ne_k (k n r : ℕ) (hk : 2 ≤ k) (hn : n % k = k - 1)
    (hr1 : 1 ≤ r) (hr : r < k) : (n + r) % k ≠ k - 1 := by
  intro hcontra
  have h1 : (k - 1 + r) % k = k - 1 := by
    have h := hcontra
    rw [Nat.add_mod, hn, Nat.mod_eq_of_lt hr] at h
    exact h
  have e : k - 1 + r = k + (r - 1) := by omega
  rw [e, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod] at h1
  have hlt : r - 1 < k := by omega
  rw [Nat.mod_eq_of_lt hlt] at h1
  omega



theorem maw_interior_one_col0 (k L : ℕ) (hk : 2 ≤ k) (hL : 2 ≤ L) (h : 1 ≤ L)
    (u : Fin L → ℕ) (hu : u ∈ MAWset k L h)
    (s : ℕ) (hsL : s < L) (hs1 : 1 ≤ s) (hsL2 : s ≤ L - 2) (hus : u ⟨s, hsL⟩ = 1) :
    s % k = 0 := by
  have hu1 : ∀ t, u t ≤ 1 := mawset_values_le_one k L hL h u hu
  have hmaw : IsMAW k L u h := hu
  obtain ⟨habs, hdf, _⟩ := hmaw
  have hres := maw_ones_same_residue k L hk hL h u hu ⟨s, hsL, hs1, hsL2, hus⟩
  have hcls : ∀ (t : ℕ) (ht : t < L), u ⟨t, ht⟩ = 1 → t % k = s % k :=
    fun t ht h1 => hres t s ht hsL h1 hus
  by_contra hne
  have hu0 : u ⟨0, by omega⟩ = 0 := by
    have hle := hu1 ⟨0, by omega⟩
    have hne1 : u ⟨0, by omega⟩ ≠ 1 := by
      intro h1
      have h0 := hcls 0 (by omega) h1
      rw [Nat.zero_mod] at h0
      exact hne h0.symm
    omega
  obtain ⟨p, hp⟩ := hdf
  have keyF : ∀ (t : ℕ) (ht : t < L - 1), w k (p + t) = u ⟨t + 1, by omega⟩ := by
    intro t ht
    have h1 := hp ⟨t, ht⟩
    simpa [dropFirst] using h1
  have hws : w k (p + (s - 1)) = 1 := by
    rw [keyF (s - 1) (by omega)]
    have e : (⟨s - 1 + 1, by omega⟩ : Fin L) = ⟨s, hsL⟩ := Fin.ext (by show s - 1 + 1 = s; omega)
    rw [e, hus]
  have hwmods : (p + (s - 1)) % k = k - 1 := w_one_mod k _ hk hws
  rcases Nat.eq_zero_or_pos p with hp0 | hpos
  · rw [hp0, Nat.zero_add] at hwmods
    exact hne (by have es : s = (s - 1) + 1 := by omega
                  rw [es]; exact mod_succ_eq_zero_of_pred_mod k (s - 1) hk hwmods)
  · have hpk0_ne : (p - 1) % k ≠ k - 1 := by
      intro hc
      have hpk0 : p % k = 0 := by
        have e : p = (p - 1) + 1 := by omega
        rw [e]; exact mod_succ_eq_zero_of_pred_mod k (p - 1) hk hc
      have heq : (p + (s - 1)) % k = (s - 1) % k := by
        rw [Nat.add_mod, hpk0, Nat.zero_add, Nat.mod_mod]
      rw [heq] at hwmods
      exact hne (by have es : s = (s - 1) + 1 := by omega
                    rw [es]; exact mod_succ_eq_zero_of_pred_mod k (s - 1) hk hwmods)
    apply habs
    refine ⟨p - 1, ?_⟩
    intro t
    rcases Nat.eq_zero_or_pos t.val with ht0 | htpos
    · have e0 : t = ⟨0, by omega⟩ := Fin.ext (by show t.val = 0; omega)
      rw [e0, Nat.add_zero, w_eq_zero_of_ne k (p - 1) hk hpk0_ne, hu0]
    · have hlt : t.val - 1 < L - 1 := by have := t.isLt; omega
      have h1 := keyF (t.val - 1) hlt
      have e : p - 1 + t.val = p + (t.val - 1) := by omega
      rw [e, h1]
      have ef : (⟨t.val - 1 + 1, by have := t.isLt; omega⟩ : Fin L) = t :=
        Fin.ext (by show t.val - 1 + 1 = t.val; omega)
      rw [ef]



theorem maw_interior_one_mod (k L : ℕ) (hk : 2 ≤ k) (hL : 2 ≤ L) (h : 1 ≤ L)
    (u : Fin L → ℕ) (hu : u ∈ MAWset k L h)
    (hint : ∃ (s : ℕ) (hs : s < L), 1 ≤ s ∧ s ≤ L - 2 ∧ u ⟨s, hs⟩ = 1) :
    L % k = 1 := by
  obtain ⟨s, hsL, hs1, hsL2, hus⟩ := hint
  have hu1 : ∀ t, u t ≤ 1 := mawset_values_le_one k L hL h u hu
  have hmaw : IsMAW k L u h := hu
  obtain ⟨habs, _, hdl⟩ := hmaw
  have hres := maw_ones_same_residue k L hk hL h u hu ⟨s, hsL, hs1, hsL2, hus⟩
  have hcls : ∀ (t : ℕ) (ht : t < L), u ⟨t, ht⟩ = 1 → t % k = s % k :=
    fun t ht h1 => hres t s ht hsL h1 hus
  have hs0 : s % k = 0 := maw_interior_one_col0 k L hk hL h u hu s hsL hs1 hsL2 hus
  by_contra hmod
  have hLm1 : (L - 1) % k ≠ 0 := by
    intro h0
    apply hmod
    have e : L = (L - 1) + 1 := by omega
    rw [e, Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod]
    exact Nat.mod_eq_of_lt (by omega : 1 < k)
  obtain ⟨q, hq⟩ := hdl
  have keyL : ∀ (t : ℕ) (ht : t < L - 1), w k (q + t) = u ⟨t, by omega⟩ := by
    intro t ht
    have h1 := hq ⟨t, ht⟩
    simpa [dropLast] using h1
  have hqs : w k (q + s) = 1 := by
    rw [keyL s (by omega)]
    have ef : (⟨s, by omega⟩ : Fin L) = ⟨s, hsL⟩ := Fin.ext rfl
    rw [ef, hus]
  have hqm : q % k = k - 1 := by
    have h1 := w_one_mod k (q + s) hk hqs
    have e : (q + s) % k = q % k := by
      rw [Nat.add_mod, hs0, Nat.add_zero, Nat.mod_mod]
    rw [e] at h1; exact h1
  apply habs
  refine ⟨q, ?_⟩
  intro t
  by_cases hd : k ∣ t.val
  · have htne : t.val ≠ L - 1 := by
      intro he
      apply hLm1
      rw [← he]
      exact Nat.mod_eq_zero_of_dvd hd
    have hlt : t.val < L - 1 := by have := t.isLt; omega
    have h1 := keyL t.val hlt
    rw [h1]
  · have hu0 : u t = 0 := by
      have hle := hu1 t
      have hne1 : u t ≠ 1 := by
        intro h1
        have ht := t.isLt
        have := hcls t.val ht h1
        rw [hs0] at this
        exact hd (Nat.dvd_of_mod_eq_zero this)
      omega
    have hmodne : (q + t.val) % k ≠ k - 1 := by
      have hrk : t.val % k < k := Nat.mod_lt _ (by omega)
      have hr1 : 1 ≤ t.val % k := by
        rcases Nat.eq_zero_or_pos (t.val % k) with h0 | hpos
        · exact absurd (Nat.dvd_of_mod_eq_zero h0) hd
        · exact hpos
      have := mod_add_shift_ne_k k q (t.val % k) hk hqm hr1 hrk
      have e : (q + t.val) % k = (q + t.val % k) % k := by
        rw [Nat.add_mod q t.val k, Nat.add_mod q (t.val % k) k, Nat.mod_mod]
      rw [e]; exact this
    rw [w_eq_zero_of_ne k _ hk hmodne, hu0]



theorem maw_ones_only_ends_of_mod_ne (k L : ℕ) (hk : 2 ≤ k) (hL : 2 ≤ L) (h : 1 ≤ L)
    (u : Fin L → ℕ) (hu : u ∈ MAWset k L h) (hmod : L % k ≠ 1) :
    ∀ t, u t = 1 → (t.val = 0 ∨ t.val = L - 1) := by
  intro t ht
  by_contra hne
  push Not at hne
  obtain ⟨ht0, htL1⟩ := hne
  have hlt : t.val < L - 1 := by have := t.isLt; omega
  have h0 : 1 ≤ t.val := by omega
  have hint : ∃ (s : ℕ) (hs : s < L), 1 ≤ s ∧ s ≤ L - 2 ∧ u ⟨s, hs⟩ = 1 :=
    ⟨t.val, t.isLt, h0, by omega, ht⟩
  exact hmod (maw_interior_one_mod k L hk hL h u hu hint)


theorem maw_ones_div_k (k L : ℕ) (hk : 2 ≤ k) (hL : 2 ≤ L) (h : 1 ≤ L)
    (u : Fin L → ℕ) (hu : u ∈ MAWset k L h)
    (hint : ∃ (s : ℕ) (hs : s < L), 1 ≤ s ∧ s ≤ L - 2 ∧ u ⟨s, hs⟩ = 1) :
    ∀ t : Fin L, u t = 1 → k ∣ t.val := by
  obtain ⟨s, hsL, hs1, hsL2, hus⟩ := hint
  have hres := maw_ones_same_residue k L hk hL h u hu ⟨s, hsL, hs1, hsL2, hus⟩
  have hs0 : s % k = 0 := maw_interior_one_col0 k L hk hL h u hu s hsL hs1 hsL2 hus
  intro t ht
  have hmod := hres t.val s t.isLt hsL ht hus
  rw [hs0] at hmod
  exact Nat.dvd_of_mod_eq_zero hmod




theorem maw_eq_sigmaVal (k L : ℕ) (hk : 2 ≤ k) (hL : 2 ≤ L) (h : 1 ≤ L)
    (u : Fin L → ℕ) (hu : u ∈ MAWset k L h)
    (hint : ∃ (s : ℕ) (hs : s < L), 1 ≤ s ∧ s ≤ L - 2 ∧ u ⟨s, hs⟩ = 1) :
    ∃ (m : ℕ), 1 ≤ m ∧ ∃ (β : Fin m → ℕ),
      liftLen k m = L ∧ ∀ (t : ℕ) (ht : t < L), u ⟨t, ht⟩ = sigmaVal k m β t := by
  have hu1 : ∀ t, u t ≤ 1 := mawset_values_le_one k L hL h u hu
  have hdiv := maw_ones_div_k k L hk hL h u hu hint
  have hLmod : L % k = 1 := maw_interior_one_mod k L hk hL h u hu hint
  have hkpos : 0 < k := by omega
  have hdq : k * (L / k) + L % k = L := Nat.div_add_mod L k
  have hkq : k * (L / k) = L - 1 := by omega
  have hm1 : 1 ≤ L / k + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hLift : liftLen k (L / k + 1) = L := by
    unfold liftLen
    have hsub : L / k + 1 - 1 = L / k := by omega
    rw [hsub]; omega
  have hjm_lt : ∀ j : Fin (L / k + 1), k * j.val < L := by
    intro j
    have := j.isLt
    have h2 : k * j.val ≤ k * (L / k) := Nat.mul_le_mul_left k (by omega)
    omega
  let β : Fin (L / k + 1) → ℕ := fun j => 1 - u ⟨k * j.val, hjm_lt j⟩
  refine ⟨L / k + 1, hm1, β, hLift, ?_⟩
  intro t ht
  by_cases hd : k ∣ t
  · obtain ⟨j, hj⟩ := hd
    have hjm' : j < L / k + 1 := by
      have h2 : k * j ≤ k * (L / k) := by omega
      have h3 := Nat.le_of_mul_le_mul_left h2 hkpos
      omega
    have hcol := sigmaVal_col k (L / k + 1) hk hm1 β j hjm'
    have hβ : β ⟨j, hjm'⟩ = 1 - u ⟨k * j, hjm_lt ⟨j, hjm'⟩⟩ := rfl
    have hle : u ⟨k * j, hjm_lt ⟨j, hjm'⟩⟩ ≤ 1 := hu1 ⟨k * j, hjm_lt ⟨j, hjm'⟩⟩
    have hte : u ⟨t, ht⟩ = u ⟨k * j, hjm_lt ⟨j, hjm'⟩⟩ := by
      congr 1
      apply Fin.ext
      show t = k * j
      exact hj
    have hdt : sigmaVal k (L / k + 1) β t = 1 - β ⟨j, hjm'⟩ := by
      have e1 : t = k * j := hj
      rw [e1]; exact hcol
    rw [hte, hdt, hβ]
    omega
  · have h0 : u ⟨t, ht⟩ = 0 := by
      have hle := hu1 ⟨t, ht⟩
      have hne : u ⟨t, ht⟩ ≠ 1 := by
        intro h1
        exact hd (hdiv ⟨t, ht⟩ h1)
      omega
    rw [h0, sigmaVal_off k (L / k + 1) β t hd]










theorem isMAW_of_sigmaVal_pointwise (k m L : ℕ) (hL : 2 ≤ L) (h : 1 ≤ L)
    (u : Fin L → ℕ) (β : Fin m → ℕ) (hLift : liftLen k m = L)
    (hval : ∀ (t : ℕ) (ht : t < L), u ⟨t, ht⟩ = sigmaVal k m β t)
    (hu : IsMAW k L u h) :
    IsMAW k (liftLen k m) (sigmaWord k m β) (by unfold liftLen; omega) := by
  subst hLift
  obtain ⟨habs, hdf, hdl⟩ := hu
  refine ⟨?_, ?_, ?_⟩
  · intro hf
    obtain ⟨p, hp⟩ := hf
    apply habs
    refine ⟨p, ?_⟩
    intro t
    have h1 := hp t
    have h2 : sigmaWord k m β t = sigmaVal k m β t.val := rfl
    rw [h2] at h1
    have h3 : u t = sigmaVal k m β t.val := hval t.val t.isLt
    rw [h3]
    exact h1
  · obtain ⟨p, hp⟩ := hdf
    refine ⟨p, ?_⟩
    intro t
    have h1 := hp t
    show w k (p + t.val) = dropFirst (sigmaWord k m β) (by unfold liftLen; omega) t
    rw [h1]
    show dropFirst u h t = sigmaWord k m β ⟨t.val + 1, by have := t.isLt; unfold liftLen at *; omega⟩
    show u ⟨t.val + 1, by omega⟩ = sigmaVal k m β (t.val + 1)
    rw [hval (t.val + 1) (by have := t.isLt; omega)]
  · obtain ⟨p, hp⟩ := hdl
    refine ⟨p, ?_⟩
    intro t
    have h1 := hp t
    show w k (p + t.val) = dropLast (sigmaWord k m β) (by unfold liftLen; omega) t
    rw [h1]
    show dropLast u h t = sigmaWord k m β ⟨t.val, by have := t.isLt; unfold liftLen at *; omega⟩
    show u ⟨t.val, by omega⟩ = sigmaVal k m β t.val
    rw [hval t.val (by have := t.isLt; omega)]



theorem maw_sigmaVal_beta_props (k L : ℕ) (hk : 2 ≤ k) (hL : 2 ≤ L) (h : 1 ≤ L)
    (u : Fin L → ℕ) (hu : u ∈ MAWset k L h)
    (hint : ∃ (s : ℕ) (hs : s < L), 1 ≤ s ∧ s ≤ L - 2 ∧ u ⟨s, hs⟩ = 1) :
    (∀ j : Fin (L / k + 1), k * j.val < L) ∧
    (∀ (t : ℕ) (ht : t < L), u ⟨t, ht⟩ =
      sigmaVal k (L / k + 1) (fun j : Fin (L / k + 1) =>
        if hj : k * j.val < L then 1 - u ⟨k * j.val, hj⟩ else 0) t) := by
  have hu1 : ∀ t, u t ≤ 1 := mawset_values_le_one k L hL h u hu
  have hdiv := maw_ones_div_k k L hk hL h u hu hint
  have hLmod : L % k = 1 := maw_interior_one_mod k L hk hL h u hu hint
  have hkpos : 0 < k := by omega
  have hdq : k * (L / k) + L % k = L := Nat.div_add_mod L k
  have hkq : k * (L / k) = L - 1 := by omega
  have hjm_lt : ∀ j : Fin (L / k + 1), k * j.val < L := by
    intro j
    have hj := j.isLt
    have h2 : k * j.val ≤ k * (L / k) := Nat.mul_le_mul_left k (by omega)
    omega
  refine ⟨hjm_lt, ?_⟩
  intro t ht
  by_cases hd : k ∣ t
  · obtain ⟨j, hj⟩ := hd
    have hjm' : j < L / k + 1 := by
      have h2 : k * j ≤ k * (L / k) := by omega
      have h3 := Nat.le_of_mul_le_mul_left h2 hkpos
      omega
    have hcol := sigmaVal_col k (L / k + 1) hk (Nat.succ_le_succ (Nat.zero_le _))
      (fun j : Fin (L / k + 1) => if hj : k * j.val < L then 1 - u ⟨k * j.val, hj⟩ else 0) j hjm'
    have hβ : (if hj : k * j < L then 1 - u ⟨k * j, hj⟩ else 0)
        = 1 - u ⟨k * j, hjm_lt ⟨j, hjm'⟩⟩ := by
      rw [dite_eq_left (hjm_lt ⟨j, hjm'⟩)]
    have hle : u ⟨k * j, hjm_lt ⟨j, hjm'⟩⟩ ≤ 1 := hu1 ⟨k * j, hjm_lt ⟨j, hjm'⟩⟩
    have hte : u ⟨t, ht⟩ = u ⟨k * j, hjm_lt ⟨j, hjm'⟩⟩ := by
      congr 1; apply Fin.ext; show t = k * j; exact hj
    have hdt : sigmaVal k (L / k + 1)
        (fun j : Fin (L / k + 1) => if hj : k * j.val < L then 1 - u ⟨k * j.val, hj⟩ else 0) t
        = 1 - (if hj : k * j < L then 1 - u ⟨k * j, hj⟩ else 0) := by
      have e1 : t = k * j := hj
      rw [e1]; exact hcol
    rw [hte, hdt, hβ]
    omega
  · have h0 : u ⟨t, ht⟩ = 0 := by
      have hle := hu1 ⟨t, ht⟩
      have hne : u ⟨t, ht⟩ ≠ 1 := by
        intro h1
        exact hd (hdiv ⟨t, ht⟩ h1)
      omega
    rw [h0, sigmaVal_off k (L / k + 1) _ t hd]

theorem maw_interior_lift_mem (k L : ℕ) (hk : 2 ≤ k) (hL : 2 ≤ L) (h : 1 ≤ L)
    (u : Fin L → ℕ) (hu : u ∈ MAWset k L h)
    (hint : ∃ (s : ℕ) (hs : s < L), 1 ≤ s ∧ s ≤ L - 2 ∧ u ⟨s, hs⟩ = 1) :
    ∃ (m : ℕ) (hm2 : 2 ≤ m) (β : Fin m → ℕ), liftLen k m = L ∧
      β ∈ MAWset k m (by omega) ∧
      (∀ (t : ℕ) (ht : t < L), u ⟨t, ht⟩ = sigmaVal k m β t) := by
  have hu1 : ∀ t, u t ≤ 1 := mawset_values_le_one k L hL h u hu
  have hmaw : IsMAW k L u h := hu
  have hdiv := maw_ones_div_k k L hk hL h u hu hint
  have hLmod : L % k = 1 := maw_interior_one_mod k L hk hL h u hu hint
  have hkpos : 0 < k := by omega
  have hdq : k * (L / k) + L % k = L := Nat.div_add_mod L k
  have hkq : k * (L / k) = L - 1 := by omega
  have hm1 : 1 ≤ L / k + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hm2 : 2 ≤ L / k + 1 := by
    have hpos : L / k ≠ 0 := by
      intro h0
      rw [h0] at hdq
      have := hint.choose_spec
      omega
    omega
  have hLift : liftLen k (L / k + 1) = L := by
    unfold liftLen
    have hsub : L / k + 1 - 1 = L / k := by omega
    rw [hsub]; omega
  have hjm_lt : ∀ j : Fin (L / k + 1), k * j.val < L := by
    intro j
    have hj := j.isLt
    have h2 : k * j.val ≤ k * (L / k) := Nat.mul_le_mul_left k (by omega)
    omega
  let β : Fin (L / k + 1) → ℕ := fun j => 1 - u ⟨k * j.val, hjm_lt j⟩
  
  have hval : ∀ (t : ℕ) (ht : t < L), u ⟨t, ht⟩ = sigmaVal k (L / k + 1) β t := by
    intro t ht
    by_cases hd : k ∣ t
    · obtain ⟨j, hj⟩ := hd
      have hjm' : j < L / k + 1 := by
        have h2 : k * j ≤ k * (L / k) := by omega
        have h3 := Nat.le_of_mul_le_mul_left h2 hkpos
        omega
      have hcol := sigmaVal_col k (L / k + 1) hk (Nat.succ_le_succ (Nat.zero_le _)) β j hjm'
      have hβ : β ⟨j, hjm'⟩ = 1 - u ⟨k * j, hjm_lt ⟨j, hjm'⟩⟩ := rfl
      have hle : u ⟨k * j, hjm_lt ⟨j, hjm'⟩⟩ ≤ 1 := hu1 ⟨k * j, hjm_lt ⟨j, hjm'⟩⟩
      have hte : u ⟨t, ht⟩ = u ⟨k * j, hjm_lt ⟨j, hjm'⟩⟩ := by
        congr 1; apply Fin.ext; show t = k * j; exact hj
      have hdt : sigmaVal k (L / k + 1) β t = 1 - β ⟨j, hjm'⟩ := by
        have e1 : t = k * j := hj
        rw [e1]; exact hcol
      rw [hte, hdt, hβ]; omega
    · have h0 : u ⟨t, ht⟩ = 0 := by
        have hle := hu1 ⟨t, ht⟩
        have hne : u ⟨t, ht⟩ ≠ 1 := by
          intro h1
          exact hd (hdiv ⟨t, ht⟩ h1)
        omega
      rw [h0, sigmaVal_off k (L / k + 1) β t hd]
  
  have hsw : IsMAW k (liftLen k (L / k + 1)) (sigmaWord k (L / k + 1) β)
      (by unfold liftLen; omega) :=
    isMAW_of_sigmaVal_pointwise k (L / k + 1) L hL h u β hLift hval hmaw
  
  have hβ1 : ∀ j, β j ≤ 1 := by intro j; show 1 - _ ≤ 1; omega
  have hzero : ∃ j, β j = 0 := by
    obtain ⟨s, hsL, hs1, hsL2, hus⟩ := hint
    have hsd : k ∣ s := hdiv ⟨s, hsL⟩ hus
    obtain ⟨j, hj⟩ := hsd
    have hjm : j < L / k + 1 := by
      have h2 : k * j ≤ k * (L / k) := by omega
      have h3 := Nat.le_of_mul_le_mul_left h2 hkpos
      omega
    refine ⟨⟨j, hjm⟩, ?_⟩
    have hβ : β ⟨j, hjm⟩ = 1 - u ⟨k * j, hjm_lt ⟨j, hjm⟩⟩ := rfl
    have hus2 : u ⟨k * j, hjm_lt ⟨j, hjm⟩⟩ = 1 := by
      have e : (⟨k * j, hjm_lt ⟨j, hjm⟩⟩ : Fin L) = ⟨s, hsL⟩ := Fin.ext hj.symm
      rw [e, hus]
    show β ⟨j, hjm⟩ = 0
    rw [hβ, hus2]
  have hb : IsMAW k (L / k + 1) β hm1 :=
    isMAW_sigma_bwd k (L / k + 1) hk hm2 β hβ1 hzero hsw
  refine ⟨L / k + 1, hm2, β, hLift, ?_, hval⟩
  
  exact hb

theorem maw_interior_lift_mem_sigmaWord (k L : ℕ) (hk : 2 ≤ k) (hL : 2 ≤ L) (h : 1 ≤ L)
    (u : Fin L → ℕ) (hu : u ∈ MAWset k L h)
    (hint : ∃ (s : ℕ) (hs : s < L), 1 ≤ s ∧ s ≤ L - 2 ∧ u ⟨s, hs⟩ = 1) :
    ∃ (m : ℕ) (hm2 : 2 ≤ m) (β : Fin m → ℕ) (hLift : liftLen k m = L),
      β ∈ MAWset k m (by omega) ∧
      ∀ t : Fin L, u t = sigmaWord k m β (Fin.cast hLift.symm t) := by
  obtain ⟨m, hm2, β, hLift, hmem, hval⟩ := maw_interior_lift_mem k L hk hL h u hu hint
  refine ⟨m, hm2, β, hLift, hmem, ?_⟩
  intro t
  show u t = sigmaVal k m β (Fin.cast hLift.symm t).val
  have hv : (Fin.cast hLift.symm t).val = t.val := rfl
  rw [hv]
  exact hval t.val t.isLt














def onesWord (m : ℕ) : Fin m → ℕ := fun _ => 1

theorem ones_two_not_fact (k : ℕ) (hk : 2 ≤ k) : ¬ Fact k 2 (onesWord 2) := by
  rintro ⟨p, hp⟩
  have h0 : w k (p + 0) = 1 := by
    have := hp ⟨0, by omega⟩
    simpa [onesWord] using this
  have h1 : w k (p + 1) = 1 := by
    have := hp ⟨1, by omega⟩
    simpa [onesWord] using this
  exact no_adjacent_ones k p hk ⟨h0, by simpa [Nat.add_assoc] using h1⟩

theorem ones_not_fact_of_ge (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) :
    ¬ Fact k m (onesWord m) := by
  intro hf
  have h2 := fact_take k m 2 (onesWord m) (by omega) hf
  have heq : (fun t : Fin 2 => onesWord m ⟨t.val, by have := t.isLt; omega⟩) = onesWord 2 := by
    funext t; rfl
  rw [heq] at h2
  exact ones_two_not_fact k hk h2

theorem ones_one_fact (k : ℕ) (hk : 2 ≤ k) : Fact k 1 (onesWord 1) :=
  fact_len_one k hk (onesWord 1) (by simp [onesWord])


theorem ones_maw_iff (k m : ℕ) (hk : 2 ≤ k) (hm1 : 1 ≤ m) :
    IsMAW k m (onesWord m) hm1 ↔ m = 2 := by
  constructor
  · intro hmaw
    obtain ⟨habs, hdf, _⟩ := hmaw
    have hne1 : m ≠ 1 := by
      intro h; subst h
      exact habs (by have := ones_one_fact k hk; convert this using 2)
    have hle2 : m ≤ 2 := by
      by_contra hgt
      have hm2 : 2 ≤ m - 1 := by omega
      have hdf' : Fact k (m-1) (onesWord (m-1)) := by
        convert hdf using 2
        funext t; rfl
      exact ones_not_fact_of_ge k (m-1) hk hm2 hdf'
    omega
  · intro hm
    subst hm
    refine ⟨ones_not_fact_of_ge k 2 hk (by omega), ?_, ?_⟩
    · have hdf : dropFirst (onesWord 2) (by omega) = onesWord 1 := by funext t; rfl
      rw [hdf]; exact ones_one_fact k hk
    · have hdl : dropLast (onesWord 2) (by omega) = onesWord 1 := by funext t; rfl
      rw [hdl]; exact ones_one_fact k hk


theorem ones_mem_iff (k m : ℕ) (hk : 2 ≤ k) (hm1 : 1 ≤ m) :
    onesWord m ∈ MAWset k m hm1 ↔ m = 2 := by
  unfold MAWset
  rw [Set.mem_ofPred_eq]
  exact ones_maw_iff k m hk hm1


theorem exists_zero_of_ne_ones (m : ℕ) (β : Fin m → ℕ) (hβ1 : ∀ j, β j ≤ 1)
    (hne : β ≠ onesWord m) : ∃ j, β j = 0 := by
  by_contra hno
  push Not at hno
  apply hne
  funext j
  have h1 := hβ1 j
  have h2 := hno j
  show β j = 1
  omega


theorem sigmaWord_ones_eq_zero (k m : ℕ) :
    sigmaWord k m (onesWord m) = (fun _ : Fin (liftLen k m) => (0 : ℕ)) := by
  funext t
  show sigmaVal k m (onesWord m) t.val = 0
  exact sigmaVal_ones_zero k m t.val



theorem family3_mem_of_ne_ones (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (β : Fin m → ℕ)
    (hβ1 : ∀ j, β j ≤ 1) (hne : β ≠ onesWord m) :
    sigmaWord k m β ∈ MAWset k (liftLen k m) (by unfold liftLen; omega) ↔
      β ∈ MAWset k m (by omega) := by
  have hzero : ∃ j, β j = 0 := exists_zero_of_ne_ones m β hβ1 hne
  exact family3_mem k m hk hm β hβ1 hzero


theorem sigmaWord_inj (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) (β γ : Fin m → ℕ)
    (hβ : ∀ j, β j ≤ 1) (hγ : ∀ j, γ j ≤ 1)
    (h : sigmaWord k m β = sigmaWord k m γ) : β = γ := by
  funext j
  have hj := j.isLt
  have hklt : k * j.val < liftLen k m := by
    have h1 : k * j.val ≤ k * (m-1) := Nat.mul_le_mul_left k (by omega)
    unfold liftLen; omega
  have hL := congrFun h ⟨k * j.val, hklt⟩
  have h1 : sigmaWord k m β ⟨k * j.val, hklt⟩ = 1 - β j :=
    sigmaVal_col k m hk hm β j.val hj
  have h2 : sigmaWord k m γ ⟨k * j.val, hklt⟩ = 1 - γ j :=
    sigmaVal_col k m hk hm γ j.val hj
  rw [h1, h2] at hL
  have hb := hβ j
  have hc := hγ j
  omega




theorem maw_three_families (k L : ℕ) (hk : 2 ≤ k) (hL : 2 ≤ L) (h : 1 ≤ L)
    (u : Fin L → ℕ) :
    u ∈ MAWset k L h ↔
      (u = zeroWord L ∧ L = 2*k) ∨
      (u = twoEndsWord L ∧ L ≤ 2*k ∧ L ≠ k+1) ∨
      (∃ (m : ℕ) (hm2 : 2 ≤ m) (β : Fin m → ℕ) (hLift : liftLen k m = L),
        β ∈ MAWset k m (by omega) ∧ β ≠ onesWord m ∧
        ∀ t : Fin L, u t = sigmaWord k m β (Fin.cast hLift.symm t)) := by
  constructor
  · intro hu
    have hu1 : ∀ t, u t ≤ 1 := mawset_values_le_one k L hL h u hu
    by_cases hz : u = zeroWord L
    · left
      refine ⟨hz, ?_⟩
      rw [hz] at hu
      exact (family1_mem k L hk h).1 hu
    · right
      have hne : ∃ t, u t = 1 := by
        by_contra hno
        push Not at hno
        apply hz
        funext t
        have h1 := hu1 t
        have h2 := hno t
        show u t = 0
        omega
      by_cases hends : ∀ t, u t = 1 → (t.val = 0 ∨ t.val = L - 1)
      · left
        have heq := ends_only_eq_twoEnds k L hk hL h u hu hends hne
        refine ⟨heq, ?_⟩
        rw [heq] at hu
        exact (family2_mem k L hk hL h).1 hu
      · right
        push Not at hends
        obtain ⟨t, htu, ht0, htL⟩ := hends
        have htint : ∃ (s : ℕ) (hs : s < L), 1 ≤ s ∧ s ≤ L - 2 ∧ u ⟨s, hs⟩ = 1 :=
          ⟨t.val, t.isLt, by omega, by have := t.isLt; omega, htu⟩
        obtain ⟨m, hm2, β, hLift, hmem, hval⟩ :=
          maw_interior_lift_mem k L hk hL h u hu htint
        refine ⟨m, hm2, β, hLift, hmem, ?_, ?_⟩
        · intro hβ
          apply hz
          funext t
          have h1 := hval t.val t.isLt
          rw [hβ] at h1
          have h2 : sigmaVal k m (onesWord m) t.val = 0 := sigmaVal_ones_zero k m t.val
          rw [h1, h2]
          rfl
        · intro t
          show u t = sigmaVal k m β (Fin.cast hLift.symm t).val
          have hv : (Fin.cast hLift.symm t).val = t.val := rfl
          rw [hv]
          exact hval t.val t.isLt
  · rintro (⟨hu, hL2k⟩ | ⟨hu, hle, hne2⟩ | ⟨m, hm2, β, hLift, hmem, hne, hval⟩)
    · rw [hu]
      exact (family1_mem k L hk h).2 hL2k
    · rw [hu]
      exact (family2_mem k L hk hL h).2 ⟨hle, hne2⟩
    · have hβ1 : ∀ j, β j ≤ 1 := mawset_values_le_one k m hm2 (by omega) β hmem
      have hzero : ∃ j, β j = 0 := exists_zero_of_ne_ones m β hβ1 hne
      have hσ : sigmaWord k m β ∈ MAWset k (liftLen k m) (by unfold liftLen; omega) :=
        (family3_mem k m hk hm2 β hβ1 hzero).2 hmem
      subst hLift
      have hfun : u = sigmaWord k m β := funext hval
      rw [hfun]
      exact hσ





theorem family3_mem_iff_ne_ones (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (β : Fin m → ℕ)
    (hβ1 : ∀ j, β j ≤ 1) :
    sigmaWord k m β ∈ MAWset k (liftLen k m) (by unfold liftLen; omega) ↔
      β ∈ MAWset k m (by omega) ∧ β ≠ onesWord m := by
  constructor
  · intro hmem
    have h0 := sigmaWord_ones_eq_zero k m
    have hne : β ≠ onesWord m := by
      intro hβ
      rw [hβ] at hmem
      rw [h0] at hmem
      have h2k := (family1_mem k (liftLen k m) hk (by unfold liftLen; omega)).1 hmem
      unfold liftLen at h2k
      have hmul : k * (m - 1) = 2 * k - 1 := by omega
      have hmod : (k * (m - 1)) % k = (2 * k - 1) % k := by rw [hmul]
      rw [Nat.mul_mod_right] at hmod
      have h2 : (2 * k - 1) % k = k - 1 := by
        have e : 2 * k - 1 = k + (k - 1) := by omega
        rw [e, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h2] at hmod
      omega
    exact ⟨(family3_mem k m hk hm β hβ1 (exists_zero_of_ne_ones m β hβ1 hne)).1 hmem, hne⟩
  · rintro ⟨hmem, hne⟩
    exact (family3_mem k m hk hm β hβ1 (exists_zero_of_ne_ones m β hβ1 hne)).2 hmem


theorem liftLen_ne_two_k (k m : ℕ) (hk : 2 ≤ k) : liftLen k m ≠ 2*k := by
  intro h
  unfold liftLen at h
  have hmul : k * (m - 1) = 2 * k - 1 := by omega
  obtain ⟨q, hq⟩ : k ∣ 2 * k - 1 := ⟨m - 1, hmul.symm⟩
  have hqle : q ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have : k * 2 ≤ k * q := Nat.mul_le_mul_left k hgt
    omega
  interval_cases q <;> omega


theorem liftLen_not_two_end_len (k m : ℕ) (hm : 2 ≤ m) :
    ¬ (liftLen k m ≤ 2*k ∧ liftLen k m ≠ k+1) := by
  intro ⟨hle, hne⟩
  by_cases hm2 : m = 2
  · apply hne
    rw [hm2]
    show 1 + k * (2 - 1) = k + 1
    omega
  · have hm3 : 3 ≤ m := by omega
    have h1 : k * 2 ≤ k * (m - 1) := Nat.mul_le_mul_left k (by omega)
    unfold liftLen at hle
    omega



theorem mawset_lift_iff (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m)
    (u : Fin (liftLen k m) → ℕ) :
    u ∈ MAWset k (liftLen k m) (by unfold liftLen; omega) ↔
      ∃ (β : Fin m → ℕ), β ∈ MAWset k m (by omega) ∧ β ≠ onesWord m ∧
        u = sigmaWord k m β := by
  have hm2lift : 2 ≤ liftLen k m := by
    unfold liftLen
    have h1 : 1 ≤ m - 1 := by omega
    have h2 : 2 * 1 ≤ k * (m - 1) := Nat.mul_le_mul hk h1
    omega
  have hm1lift : 1 ≤ liftLen k m := by omega
  have h := maw_three_families k (liftLen k m) hk hm2lift hm1lift u
  rw [h]
  constructor
  · rintro (⟨_, h2k⟩ | ⟨_, hle, hne⟩ | ⟨l', hl2', β, hLift, hmem, hne, hval⟩)
    · exact absurd h2k (liftLen_ne_two_k k m hk)
    · exact absurd ⟨hle, hne⟩ (liftLen_not_two_end_len k m hm)
    · have hl'm : l' = m := by
        unfold liftLen at hLift
        have hl1 : 1 ≤ l' := by omega
        have h1 : k * (l' - 1) = k * (m - 1) := by omega
        have h2 : l' - 1 = m - 1 := Nat.mul_left_cancel (by omega : 0 < k) h1
        omega
      subst l' 
      refine ⟨β, hmem, hne, ?_⟩
      funext t
      have h := hval t
      show u t = sigmaWord k m β t
      exact h
  · rintro ⟨β, hmem, hne, rfl⟩
    right; right
    refine ⟨m, hm, β, rfl, hmem, hne, ?_⟩
    intro t
    rfl



theorem mawset_ncard_lift (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) :
    (MAWset k (liftLen k m) (by unfold liftLen; omega)).ncard =
      (MAWset k m (by omega)).ncard - (if m = 2 then 1 else 0) := by
  set A : Set (Fin m → ℕ) := MAWset k m (by omega) with hA
  set B : Set (Fin m → ℕ) := {β | β ∈ A ∧ β ≠ onesWord m} with hB
  have hbij : B.ncard = (MAWset k (liftLen k m) (by unfold liftLen; omega)).ncard := by
    refine Set.ncard_congr (s := B) (t := MAWset k (liftLen k m) (by unfold liftLen; omega))
      (fun β _ => sigmaWord k m β) ?_ ?_ ?_
    · rintro β ⟨hmem, hne⟩
      exact (mawset_lift_iff k m hk hm (sigmaWord k m β)).2 ⟨β, hmem, hne, rfl⟩
    · rintro β γ ⟨hβ, _⟩ ⟨hγ, _⟩ hσ
      have hβ1 : ∀ j, β j ≤ 1 := mawset_values_le_one k m hm (by omega) β hβ
      have hγ1 : ∀ j, γ j ≤ 1 := mawset_values_le_one k m hm (by omega) γ hγ
      exact sigmaWord_inj k m hk (by omega) β γ hβ1 hγ1 hσ
    · rintro u hu
      obtain ⟨β, hmem, hne, rfl⟩ := (mawset_lift_iff k m hk hm u).1 hu
      exact ⟨β, ⟨hmem, hne⟩, rfl⟩
  rw [← hbij]
  have hB_eq : B = A \ {onesWord m} := by
    ext β
    simp only [hB, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2⟩
  rw [hB_eq]
  by_cases hmem1 : onesWord m ∈ A
  · rw [Set.ncard_sdiff_singleton_of_mem hmem1]
    have h2 : m = 2 := (ones_mem_iff k m hk (by omega)).1 hmem1
    rw [ite_eq_left h2]
  · have hne2 : m ≠ 2 := by
      intro h2
      exact hmem1 ((ones_mem_iff k m hk (by omega)).2 h2)
    have hsdiff : A \ {onesWord m} = A := by
      ext β
      simp only [Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · intro h; exact h.1
      · intro hβ
        exact ⟨hβ, by intro hEq; exact hmem1 (hEq ▸ hβ)⟩
    rw [hsdiff, ite_eq_right hne2, Nat.sub_zero]


theorem liftLen_mod_eq_iff (k m L : ℕ) (h : liftLen k m = L) : L % k = 1 % k := by
  rw [← h]
  exact liftLen_mod k m


theorem mawset_eq_empty_of_gt_two_k_of_mod_ne (k L : ℕ) (hk : 2 ≤ k) (hL : 2 ≤ L)
    (hgt : 2*k < L) (hmod : L % k ≠ 1 % k) :
    MAWset k L (by omega) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro u hu
  have h := (maw_three_families k L hk hL (by omega) u).1 hu
  rcases h with ⟨_, h2k⟩ | ⟨_, hle, _⟩ | ⟨m, hm2, β, hLift, _, _, _⟩
  · omega
  · omega
  · have := liftLen_mod_eq_iff k m L hLift
    exact hmod this


theorem mawset_eq_twoEnds_of_le (k L : ℕ) (hk : 2 ≤ k) (hL : 2 ≤ L)
    (hle : L ≤ 2*k) (hne : L ≠ k+1) (hne2 : L ≠ 2*k) :
    MAWset k L (by omega) = {twoEndsWord L} := by
  ext u
  constructor
  · intro hu
    have h := (maw_three_families k L hk hL (by omega) u).1 hu
    rcases h with ⟨_, h2k⟩ | ⟨heq, _⟩ | ⟨m, hm2, β, hLift, _, _, _⟩
    · exact absurd h2k hne2
    · rw [Set.mem_singleton_iff]; exact heq
    · 
      have hm1 : 1 ≤ m - 1 := by omega
      by_cases hm : m = 2
      · subst hm
        unfold liftLen at hLift
        omega
      · have hm3 : 3 ≤ m := by omega
        have h2 : k * 2 ≤ k * (m - 1) := Nat.mul_le_mul_left k (by omega)
        unfold liftLen at hLift
        omega
  · intro hu
    rw [Set.mem_singleton_iff] at hu
    subst hu
    exact (family2_mem k L hk hL (by omega)).2 ⟨hle, hne⟩


theorem mawset_two_k_eq (k : ℕ) (hk : 2 ≤ k) :
    MAWset k (2*k) (by omega) = {zeroWord (2*k), twoEndsWord (2*k)} := by
  ext u
  constructor
  · intro hu
    have h := (maw_three_families k (2*k) hk (by omega) (by omega) u).1 hu
    rcases h with ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨m, hm2, β, hLift, _, _, _⟩
    · rw [Set.mem_insert_iff]; left; exact heq
    · rw [Set.mem_insert_iff]; right; rw [Set.mem_singleton_iff]; exact heq
    · 
      have h2 := liftLen_mod_eq_iff k m (2*k) hLift
      have h1 : (2*k) % k = 0 := by
        rw [Nat.mul_comm]; exact Nat.mul_mod_right k 2
      rw [h1] at h2
      have hk1 : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
      rw [hk1] at h2
      omega
  · intro hu
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl
    · exact (family1_mem k (2*k) hk (by omega)).2 rfl
    · exact (family2_mem k (2*k) hk (by omega) (by omega)).2 ⟨by omega, by omega⟩


theorem core_one (k : ℕ) (hk : 2 ≤ k) : core k 1 = 1 := by
  apply core_stop
  rintro ⟨_, _, hd⟩
  have hle := Nat.le_of_dvd (by norm_num : 0 < 1) hd
  omega

theorem core_two_k_minus_one (k : ℕ) (hk : 2 ≤ k) : core k (2*k - 1) = 2*k - 1 := by
  apply core_stop
  rintro ⟨_, _, hd⟩
  have hmod := Nat.mod_eq_zero_of_dvd hd
  have e : 2*k - 1 = k + (k - 1) := by omega
  rw [e, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod] at hmod
  have := Nat.mod_eq_of_lt (by omega : k - 1 < k)
  omega


theorem twoEndsWord_two : twoEndsWord 2 = onesWord 2 := by
  funext t
  unfold twoEndsWord onesWord
  have ht : t.val = 0 ∨ t.val = 1 := by have := t.isLt; omega
  rcases ht with h | h
  · rw [ite_eq_left (Or.inl h)]
  · have : t.val = 2 - 1 := by omega
    rw [ite_eq_left (Or.inr this)]


theorem liftLen_ne_two (k m : ℕ) (hk : 2 ≤ k) : liftLen k m ≠ 2 := by
  intro h
  unfold liftLen at h
  by_cases hm : m = 0
  · subst hm; simp at h
  · by_cases hm1 : m = 1
    · subst hm1; simp at h
    · have h1 : 1 ≤ m - 1 := by omega
      have h2 : 2 * 1 ≤ k * (m - 1) := Nat.mul_le_mul hk h1
      rw [mul_one] at h2
      omega


theorem mawset_two_eq (k : ℕ) (hk : 2 ≤ k) :
    MAWset k 2 (by omega) = {onesWord 2} := by
  ext u
  constructor
  · intro hu
    have h := (maw_three_families k 2 hk (by omega) (by omega) u).1 hu
    rcases h with ⟨_, h2k⟩ | ⟨heq, _⟩ | ⟨m, hm2, β, hLift, _, _, _⟩
    · have hk1 : 1 ≤ k := by omega
      have : 2 * 1 ≤ 2 * k := by omega
      omega
    · rw [heq, twoEndsWord_two]
      simp
    · exact absurd hLift (liftLen_ne_two k m hk)
  · intro hu
    rw [Set.mem_singleton_iff] at hu
    subst hu
    have h2 := (maw_three_families k 2 hk (by omega) (by omega) (onesWord 2)).2
    apply h2
    right; left
    have : onesWord 2 = twoEndsWord 2 := twoEndsWord_two.symm
    refine ⟨by rw [this], ?_, ?_⟩
    · omega
    · omega


noncomputable def mawCard (k L : ℕ) : ℕ :=
  if h : 1 ≤ L then (MAWset k L h).ncard else 0

theorem mawCard_eq (k L : ℕ) (h : 1 ≤ L) : mawCard k L = (MAWset k L h).ncard := by
  unfold mawCard
  rw [dite_eq_left h]

theorem mawCard_lift (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) :
    mawCard k (liftLen k m) = mawCard k m - (if m = 2 then 1 else 0) := by
  have h1 : 1 ≤ liftLen k m := by unfold liftLen; omega
  have h2 : 1 ≤ m := by omega
  rw [mawCard_eq k (liftLen k m) h1, mawCard_eq k m h2]
  exact mawset_ncard_lift k m hk hm

theorem mawCard_lift_of_mod_one (k L : ℕ) (hk : 2 ≤ k) (h : L % k = 1) (hbig : 2*k < L) :
    mawCard k L = mawCard k (L / k + 1) := by
  set q := L / k with hq
  have he : L = k * q + 1 := by
    have := Nat.div_add_mod L k
    rw [← hq] at this
    omega
  have hq2 : 2 ≤ q := by
    by_contra hlt
    push Not at hlt
    have hle : q ≤ 1 := by omega
    have h2 : k * q ≤ k * 1 := Nat.mul_le_mul_left k hle
    omega
  have hm2 : 2 ≤ q + 1 := by omega
  have hnot2 : (if q + 1 = 2 then 1 else 0) = 0 := ite_eq_right (by omega : ¬ q + 1 = 2)
  have hLift : liftLen k (q + 1) = L := by
    unfold liftLen
    rw [Nat.add_sub_cancel]
    calc 1 + k * q = k * q + 1 := Nat.add_comm _ _
      _ = L := he.symm
  rw [← hLift, mawCard_lift k (q + 1) hk hm2, hnot2, Nat.sub_zero]



theorem closed_form_general (k : ℕ) (hk : 2 ≤ k) :
    ∀ L, 3 ≤ L → mawCard k L = phi k (core k (L - 1)) := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro hL
    have h1L : 1 ≤ L := by omega
    have h2L : 2 ≤ L := by omega
    by_cases hbig : 2*k < L
    · by_cases hmod : L % k = 1
      · set q := L / k with hq
        have he : L = k * q + 1 := by
          have := Nat.div_add_mod L k
          rw [← hq] at this
          omega
        have hq2 : 2 ≤ q := by
          by_contra hlt
          push Not at hlt
          have hle : q ≤ 1 := by omega
          have h2 : k * q ≤ k * 1 := Nat.mul_le_mul_left k hle
          omega
        have hm3 : 3 ≤ q + 1 := by omega
        have hmL : q + 1 < L := by
          have h2 : k * q ≥ 2 * q := Nat.mul_le_mul_right q hk
          omega
        have hstep : mawCard k L = mawCard k (q + 1) :=
          mawCard_lift_of_mod_one k L hk hmod hbig
        rw [hstep, ih (q + 1) hmL hm3]
        have hcore : core k (L - 1) = core k (q + 1 - 1) := by
          have e : L - 1 = k * (q + 1 - 1) := by
            have h1 : q + 1 - 1 = q := by omega
            rw [h1]
            omega
          rw [e]
          exact core_mul k (q + 1 - 1) hk (by omega)
        rw [hcore]
      · have hmodne : L % k ≠ 1 % k := by
          have hk1 : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
          rw [hk1]; exact hmod
        have hemp := mawset_eq_empty_of_gt_two_k_of_mod_ne k L hk h2L hbig hmodne
        rw [mawCard_eq k L h1L, hemp, Set.ncard_empty]
        have hnd : ¬ k ∣ (L - 1) := by
          intro hd
          have hmod0 : (L - 1) % k = 0 := Nat.mod_eq_zero_of_dvd hd
          apply hmod
          have hL1 : L = (L - 1) + 1 := by omega
          rw [hL1, Nat.add_mod, hmod0]
          have hk1 : k ≠ 0 := by omega
          rw [Nat.zero_add, Nat.mod_mod]
          exact Nat.mod_eq_of_lt (by omega : (1:ℕ) < k) |>.symm |> fun h => h ▸ by omega
        have hcore : core k (L - 1) = L - 1 := core_stop k (L - 1) (by omega)
        rw [hcore]
        symm
        rw [phi_eq_zero_iff k (L - 1) hk]
        omega
    · push Not at hbig
      by_cases hk1 : L = k + 1
      · have hemp : MAWset k L h1L = ∅ := by
          apply Set.eq_empty_of_forall_notMem
          intro u hu
          have h := (maw_three_families k L hk h2L h1L u).1 hu
          rcases h with ⟨_, h2k⟩ | ⟨_, _, hne⟩ | ⟨m, hm2, β, hLift, hmem, hne, _⟩
          · omega
          · exact hne hk1
          · have hm : m = 2 := by
              unfold liftLen at hLift
              subst hk1
              have h1 : 1 ≤ m - 1 := by omega
              have h2 : k * (m - 1) = k * 1 := by omega
              have h3 := Nat.mul_left_cancel (by omega : 0 < k) h2
              omega
            subst hm
            have hmn := mawset_two_eq k hk
            rw [hmn] at hmem
            rw [Set.mem_singleton_iff] at hmem
            exact hne hmem
        rw [mawCard_eq k L h1L, hemp, Set.ncard_empty]
        have hcore : core k (L - 1) = 1 := by
          subst hk1
          have e : k + 1 - 1 = k * 1 := by omega
          rw [e, core_mul k 1 hk (by omega)]
          exact core_one k hk
        rw [hcore]
        unfold phi
        rw [ite_eq_right (by omega : ¬ (1:ℕ) = 2*k - 1),
            ite_eq_right (by omega : ¬ (2 ≤ (1:ℕ) ∧ (1:ℕ) ≤ 2*k - 2))]
      · by_cases hk2 : L = 2*k
        · subst hk2
          rw [mawCard_eq k (2*k) (by omega), mawset_two_k_eq k hk]
          have hcard : ({zeroWord (2*k), twoEndsWord (2*k)} : Set (Fin (2*k) → ℕ)).ncard = 2 := by
            rw [Set.ncard_pair (zeroWord_ne_twoEnds (2*k) (by omega))]
          rw [hcard]
          have hcore : core k (2*k - 1) = 2*k - 1 := core_two_k_minus_one k hk
          rw [hcore]
          unfold phi
          rw [ite_eq_left (by omega : (2*k - 1:ℕ) = 2*k - 1)]
        · have hle : L ≤ 2*k := by omega
          rw [mawCard_eq k L h1L, mawset_eq_twoEnds_of_le k L hk h2L hle hk1 hk2]
          rw [Set.ncard_singleton]
          have hcore : core k (L - 1) = L - 1 := by
            apply core_stop
            rintro ⟨_, _, hd⟩
            obtain ⟨c, hc⟩ := hd
            have hc1 : c ≤ 1 := by
              by_contra hgt
              push Not at hgt
              have : k * 2 ≤ k * c := Nat.mul_le_mul_left k hgt
              omega
            interval_cases c <;> omega
          rw [hcore]
          unfold phi
          rw [ite_eq_right (by omega : ¬ (L - 1:ℕ) = 2*k - 1)]
          rw [ite_eq_left (by omega : (2:ℕ) ≤ L - 1 ∧ L - 1 ≤ 2*k - 2)]

















def colLen (k L c : ℕ) : ℕ := if c < L then (L - 1 - c) / k + 1 else 0

theorem colLen_eq (k L c : ℕ) (h : c < L) : colLen k L c = (L - 1 - c) / k + 1 := by
  unfold colLen; simp only [h, ↓reduceIte]

theorem colIndex_lt (k L c j : ℕ) (h : c < L) (hj : j < colLen k L c) :
    c + j * k < L := by
  rw [colLen_eq k L c h] at hj
  have h1 : j ≤ (L - 1 - c) / k := by omega
  have h2 : j * k ≤ ((L - 1 - c) / k) * k := Nat.mul_le_mul_right k h1
  have h3 : ((L - 1 - c) / k) * k ≤ L - 1 - c := Nat.div_mul_le_self _ _
  omega


def colWord (k L : ℕ) (u : Fin L → ℕ) (c : ℕ) : Fin (colLen k L c) → ℕ :=
  fun j => if h : c < L then u ⟨c + j.val * k, colIndex_lt k L c j.val h j.isLt⟩ else 0

theorem colWord_val (k L : ℕ) (u : Fin L → ℕ) (c : ℕ) (h : c < L)
    (j : Fin (colLen k L c)) :
    colWord k L u c j = u ⟨c + j.val * k, colIndex_lt k L c j.val h j.isLt⟩ := by
  unfold colWord; simp only [h, reduceDIte]


theorem fact_of_len_one (k m : ℕ) (hk : 2 ≤ k) (hm : m = 1) (f : Fin m → ℕ)
    (hf : ∀ j, f j ≤ 1) : Fact k m f := by
  cases hm
  exact fact_len_one k hk f (hf 0)


theorem add_mod_eq_pred_iff (k a b : ℕ) (hk : 2 ≤ k) (ha : a < k) (hb : b < k) :
    (a + b) % k = k - 1 ↔ a + b = k - 1 := by
  have hlt : a + b < 2 * k := by omega
  constructor
  · intro h
    have hdm := Nat.div_add_mod (a + b) k
    have hq : (a + b) / k < 2 := by
      have h1 : 2 * k = k * 2 := by ring
      rw [h1] at hlt
      exact Nat.div_lt_of_lt_mul hlt
    rcases Nat.eq_zero_or_pos ((a + b) / k) with h0 | hpos
    · rw [h0, Nat.mul_zero, Nat.zero_add] at hdm; omega
    · have h1 : (a + b) / k = 1 := by omega
      rw [h1, Nat.mul_one] at hdm; omega
  · intro h
    rw [h, Nat.mod_eq_of_lt (by omega)]




theorem col_criterion_iff (k L : ℕ) (hk : 2 ≤ k) (hL : 1 ≤ L) (u : Fin L → ℕ)
    (hu1 : ∀ t : Fin L, u t ≤ 1) :
    Fact k L u ↔ ∃ c, c < k ∧ c < L ∧
      (∀ t : Fin L, t.val % k ≠ c → u t = 0) ∧
      Fact k (colLen k L c) (fun j => 1 - colWord k L u c j) := by
  constructor
  · rintro ⟨p, hp⟩
    by_cases hz : ∀ t : Fin L, u t = 0
    · have hf0 : Fact k L (fun _ : Fin L => (0:ℕ)) := by
        refine ⟨p, ?_⟩
        intro t
        have := hp t
        rw [hz t] at this
        exact this
      have hLt : L < 2 * k := fact_zero_len k L hk hf0
      by_cases hLk : L ≤ k
      · refine ⟨0, by omega, by omega, ?_, ?_⟩
        · intro t _; exact hz t
        · have hcol : colLen k L 0 = 1 := by
            rw [colLen_eq k L 0 (by omega)]
            have h0 : (L - 1 - 0) / k = 0 := Nat.div_eq_of_lt (by omega)
            rw [h0]
          exact fact_of_len_one k (colLen k L 0) hk hcol _ (fun j => by omega)
      · refine ⟨L - k, by omega, by omega, ?_, ?_⟩
        · intro t _; exact hz t
        · have hcol : colLen k L (L - k) = 1 := by
            rw [colLen_eq k L (L - k) (by omega)]
            have he : L - 1 - (L - k) = k - 1 := by omega
            rw [he]
            have h0 : (k - 1) / k = 0 := Nat.div_eq_of_lt (by omega)
            rw [h0]
          exact fact_of_len_one k (colLen k L (L - k)) hk hcol _ (fun j => by omega)
    · push Not at hz
      obtain ⟨t0, ht0⟩ := hz
      have ht01 : u t0 = 1 := by
        have := hu1 t0; omega
      have hpt : w k (p + t0.val) = 1 := by rw [hp t0]; exact ht01
      have hmod0 : (p + t0.val) % k = k - 1 := w_one_mod k (p + t0.val) hk hpt
      have h1 : (p % k + t0.val % k) % k = k - 1 := by
        have := hmod0; rw [Nat.add_mod] at this; exact this
      have hc0 := Nat.mod_lt p (by omega : 0 < k)
      have hr0 := Nat.mod_lt t0.val (by omega : 0 < k)
      have hsum := (add_mod_eq_pred_iff k (p % k) (t0.val % k) hk hc0 hr0).mp h1
      have htmod : t0.val % k = k - 1 - p % k := by omega
      refine ⟨k - 1 - p % k, by omega, ?_, ?_, ?_⟩
      · have htd := Nat.div_add_mod t0.val k
        omega
      · intro t htne
        have hne : (p + t.val) % k ≠ k - 1 := by
          intro hcon
          have h2 : (p % k + t.val % k) % k = k - 1 := by
            rw [Nat.add_mod] at hcon; exact hcon
          have hc := Nat.mod_lt t (by omega : 0 < k)
          have hs := (add_mod_eq_pred_iff k (p % k) (t.val % k) hk hc0 hc).mp h2
          omega
        have h0 : w k (p + t.val) = 0 := w_eq_zero_of_ne k (p + t.val) hk hne
        rw [← hp t]; exact h0
      · refine ⟨p / k, ?_⟩
        intro j
        have hj := j.isLt
        have hcL : k - 1 - p % k < L := by
          have htd := Nat.div_add_mod t0.val k
          omega
        have hcj : (k - 1 - p % k) + j.val * k < L :=
          colIndex_lt k L (k - 1 - p % k) j.val hcL hj
        have hcolw : colWord k L u (k - 1 - p % k) j
            = w k (p + ((k - 1 - p % k) + j.val * k)) := by
          rw [colWord_val k L u (k - 1 - p % k) hcL j]
          exact (hp ⟨(k - 1 - p % k) + j.val * k, hcj⟩).symm
        have hpdec := Nat.div_add_mod p k
        have hpk := Nat.mod_lt p (by omega : 0 < k)
        have he : p + ((k - 1 - p % k) + j.val * k) = k * (p / k + j.val) + (k - 1) := by
          have e1 : p = k * (p / k) + p % k := hpdec.symm
          have hr : p % k ≤ k - 1 := by omega
          have step1 : p + (k - 1 - p % k) = k * (p / k) + (k - 1) := by omega
          calc p + ((k - 1 - p % k) + j.val * k)
              = (p + (k - 1 - p % k)) + j.val * k := by ring
            _ = (k * (p / k) + (k - 1)) + j.val * k := by rw [step1]
            _ = k * (p / k + j.val) + (k - 1) := by ring
        have hcv : colWord k L u (k - 1 - p % k) j = 1 - w k (p / k + j.val) := by
          rw [hcolw, he, block_last k (p / k + j.val) hk]
        change w k (p / k + j.val) = 1 - colWord k L u (k - 1 - p % k) j
        rw [hcv]
        have hwl := w_le_one k (p / k + j.val)
        omega
  · rintro ⟨c, hck, hcL, ha, hb⟩
    obtain ⟨n, hn⟩ := hb
    refine ⟨k * n + (k - 1 - c), ?_⟩
    intro t
    by_cases htc : t.val % k = c
    · have htd := Nat.div_add_mod t.val k
      rw [htc] at htd
      have htj : t.val = c + k * (t.val / k) := by omega
      have htL : t.val < L := t.isLt
      have hkey : k * (t.val / k) ≤ L - 1 - c := by omega
      have hdiv := Nat.div_le_div_right (c := k) hkey
      rw [Nat.mul_div_cancel_left _ (by omega : 0 < k)] at hdiv
      have hjlt : t.val / k < colLen k L c := by
        rw [colLen_eq k L c hcL]
        omega
      have hcolw : colWord k L u c ⟨t.val / k, hjlt⟩ = u t := by
        rw [colWord_val k L u c hcL ⟨t.val / k, hjlt⟩]
        congr 1
        apply Fin.ext
        show c + (t.val / k) * k = t.val
        rw [Nat.mul_comm]; omega
      have he : (k * n + (k - 1 - c)) + t.val = k * (n + t.val / k) + (k - 1) := by
        have h2 : k * (n + t.val / k) = k * n + k * (t.val / k) := by ring
        omega
      rw [he, block_last k (n + t.val / k) hk]
      have hhn := hn ⟨t.val / k, hjlt⟩
      have hcol' : (fun j : Fin (colLen k L c) => 1 - colWord k L u c j) ⟨t.val / k, hjlt⟩
          = 1 - u t := by
        show 1 - colWord k L u c ⟨t.val / k, hjlt⟩ = 1 - u t
        rw [hcolw]
      rw [hhn, hcol']
      have hle := hu1 t
      omega
    · have hne : (k * n + (k - 1 - c) + t.val) % k ≠ k - 1 := by
        intro hcon
        have h2 : ((k - 1 - c) + t.val % k) % k = k - 1 := by
          have e : k * n + (k - 1 - c) + t.val = k * n + ((k - 1 - c) + t.val) := by omega
          rw [e, Nat.mul_add_mod] at hcon
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : k - 1 - c < k)] at hcon
          exact hcon
        have hc := Nat.mod_lt t (by omega : 0 < k)
        have hs := (add_mod_eq_pred_iff k (k - 1 - c) (t.val % k) hk (by omega) hc).mp h2
        omega
      have h0 : w k (k * n + (k - 1 - c) + t.val) = 0 :=
        w_eq_zero_of_ne k _ hk hne
      rw [h0]
      exact (ha t htc).symm



theorem maw_column_compl_not_fact (k L : ℕ) (hk : 2 ≤ k) (hL : 1 ≤ L)
    (u : Fin L → ℕ) (hu : ¬ Fact k L u) (hu1 : ∀ t : Fin L, u t ≤ 1)
    (c : ℕ) (hc : c < k ∧ c < L)
    (ha : ∀ t : Fin L, t.val % k ≠ c → u t = 0) :
    ¬ Fact k (colLen k L c) (fun j => 1 - colWord k L u c j) := by
  intro hb
  exact hu ((col_criterion_iff k L hk hL u hu1).mpr ⟨c, hc.1, hc.2, ha, hb⟩)


theorem col_criterion_iff_min (k L : ℕ) (hk : 2 ≤ k) (hL : 1 ≤ L) (u : Fin L → ℕ)
    (hu1 : ∀ t : Fin L, u t ≤ 1) :
    Fact k L u ↔ ∃ c, c < min k L ∧
      (∀ t : Fin L, t.val % k ≠ c → u t = 0) ∧
      Fact k (colLen k L c) (fun j => 1 - colWord k L u c j) := by
  rw [col_criterion_iff k L hk hL u hu1]
  constructor
  · rintro ⟨c, h1, h2, h3, h4⟩; exact ⟨c, by omega, h3, h4⟩
  · rintro ⟨c, hmin, h3, h4⟩
    have h1 : c < k := lt_of_lt_of_le hmin (min_le_left _ _)
    have h2 : c < L := lt_of_lt_of_le hmin (min_le_right _ _)
    exact ⟨c, h1, h2, h3, h4⟩


theorem fact_ones_same_residue (k L : ℕ) (hk : 2 ≤ k) (hL : 1 ≤ L) (u : Fin L → ℕ)
    (hu : Fact k L u) (hu1 : ∀ t : Fin L, u t ≤ 1) :
    ∃ c, c < k ∧ ∀ t : Fin L, u t = 1 → t.val % k = c := by
  obtain ⟨c, hck, hcL, ha, _⟩ := (col_criterion_iff k L hk hL u hu1).mp hu
  refine ⟨c, hck, ?_⟩
  intro t ht
  by_contra hne
  have h0 := ha t hne
  omega


theorem fact_ones_witness_unique (k L : ℕ) (u : Fin L → ℕ) (t0 : Fin L) (ht0 : u t0 = 1)
    (c c' : ℕ)
    (ha : ∀ t : Fin L, t.val % k ≠ c → u t = 0)
    (ha' : ∀ t : Fin L, t.val % k ≠ c' → u t = 0) : c = c' := by
  have h1 : t0.val % k = c := by
    by_contra h
    have := ha t0 h
    omega
  have h2 : t0.val % k = c' := by
    by_contra h
    have := ha' t0 h
    omega
  omega

end P93
