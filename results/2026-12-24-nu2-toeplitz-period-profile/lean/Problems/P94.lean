module

@[expose] public section

namespace P94



def nu2 (n : Nat) : Nat :=
  if n = 0 then 0
  else if n % 2 = 0 then 1 + nu2 (n / 2) else 0
termination_by n

theorem nu2_zero : nu2 0 = 0 := by simp [nu2]

theorem nu2_odd (n : Nat) (h : n % 2 = 1) : nu2 n = 0 := by
  by_cases hn : n = 0
  · subst n; exact nu2_zero
  · rw [nu2, if_neg hn, if_neg (by omega)]

theorem nu2_two_mul (n : Nat) (h : n ≠ 0) : nu2 (2*n) = nu2 n + 1 := by
  rw [nu2]
  have hne : 2*n ≠ 0 := by omega
  rw [if_neg hne]
  rw [if_pos (show (2*n) % 2 = 0 by omega)]
  have hdiv : (2*n)/2 = n := by omega
  rw [hdiv]
  omega

theorem nu2_pow_two (k : Nat) : nu2 (2^k) = k := by
  induction k with
  | zero => simp [nu2]
  | succ k ih =>
    rw [show 2^(k+1) = 2*(2^k) by rw [Nat.pow_succ]; omega]
    rw [nu2_two_mul _ (by have h : 0 < 2^k := Nat.pow_pos (by decide); omega), ih]

theorem nu2_add_trichotomy (j p : Nat) (hj : j ≠ 0) (hp : p ≠ 0) :
    (nu2 j < nu2 p ∧ nu2 (j+p) = nu2 j) ∨
    (nu2 p < nu2 j ∧ nu2 (j+p) = nu2 p) ∨
    (nu2 j = nu2 p ∧ nu2 j + 1 ≤ nu2 (j+p)) := by
  by_cases hj2 : j % 2 = 0
  · by_cases hp2 : p % 2 = 0
    · have hj2ne : j/2 ≠ 0 := by omega
      have hp2ne : p/2 ≠ 0 := by omega
      have hjc : nu2 j = nu2 (j/2) + 1 := by
        rw [nu2, if_neg hj, if_pos hj2]; omega
      have hpc : nu2 p = nu2 (p/2) + 1 := by
        rw [nu2, if_neg hp, if_pos hp2]; omega
      have hsum : nu2 (j+p) = nu2 (j/2 + p/2) + 1 := by
        rw [show j+p = 2*(j/2 + p/2) by omega]
        exact nu2_two_mul _ (by omega)
      rcases nu2_add_trichotomy (j/2) (p/2) hj2ne hp2ne with h|h|h
      · left; constructor <;> omega
      · right; left; constructor <;> omega
      · right; right; constructor <;> omega
    · have hp0 : nu2 p = 0 := nu2_odd p (by omega)
      have hjpos : 0 < nu2 j := by
        rw [nu2, if_neg hj, if_pos hj2]; omega
      have hs : nu2 (j+p) = 0 := nu2_odd (j+p) (by omega)
      right; left; constructor <;> omega
  · have hj0 : nu2 j = 0 := nu2_odd j (by omega)
    by_cases hp2 : p % 2 = 0
    · have hppos : 0 < nu2 p := by
        rw [nu2, if_neg hp, if_pos hp2]; omega
      have hs : nu2 (j+p) = 0 := nu2_odd (j+p) (by omega)
      left; constructor <;> omega
    · have hp0 : nu2 p = 0 := nu2_odd p (by omega)
      have hs0 : nu2 (j+p) = 1 + nu2 ((j+p)/2) := by
        rw [nu2, if_neg (by omega), if_pos (by omega)]
      right; right; constructor <;> omega
termination_by j + p


def c (f : Nat → Nat) (j : Nat) : Nat := f (nu2 j)

def Bset (f : Nat → Nat) (t u : Nat) : Prop := f (t + u) ≠ f t

def Mset (f : Nat → Nat) (t m y : Nat) : Prop :=
  c f (2^t * y) ≠ c f (2^t * y + 2^t * m)

theorem nu2_scale (t y : Nat) (hy : y ≠ 0) : nu2 (2^t * y) = t + nu2 y := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h2 : 2^t * y ≠ 0 := by
      intro h0
      rcases Nat.mul_eq_zero.mp h0 with hz | hz
      · have hp : 0 < 2^t := Nat.pow_pos (by decide)
        omega
      · exact hy hz
    have heq : 2^(t+1) * y = 2 * (2^t * y) := by
      rw [Nat.pow_succ, Nat.mul_comm (2^t) 2, Nat.mul_assoc]
    rw [heq, nu2_two_mul _ h2, ih]
    omega


theorem Mset_iff (f : Nat → Nat) (t m y : Nat) (hy : y ≠ 0) (hm : m % 2 = 1) :
    Mset f t m y ↔
      ((y % 2 = 0 ∧ Bset f t (nu2 y)) ∨
       (y % 2 = 1 ∧ Bset f t (nu2 (y+m)))) := by
  have hyne : y + m ≠ 0 := by omega
  have hleft : nu2 (2^t * y) = t + nu2 y := nu2_scale t y hy
  have hright : 2^t * y + 2^t * m = 2^t * (y + m) := by rw [Nat.mul_add]
  have hrightnu : nu2 (2^t * (y + m)) = t + nu2 (y + m) := nu2_scale t (y+m) hyne
  have hB : (f (nu2 (2^t * y)) ≠ f (nu2 (2^t * y + 2^t * m)))
      ↔ (f (t + nu2 y) ≠ f (t + nu2 (y + m))) := by
    rw [hleft, hright, hrightnu]
  unfold Mset c Bset
  rw [hB]
  by_cases hy2 : y % 2 = 0
  · have hsum : nu2 (y+m) = 0 := nu2_odd _ (by omega)
    constructor
    · intro h; exact Or.inl ⟨hy2, by simpa [hsum] using h⟩
    · intro h; rcases h with ⟨_, h0⟩ | ⟨h1, _⟩
      · simpa [hsum] using h0
      · omega
  · have hyodd : y % 2 = 1 := by omega
    have hny : nu2 y = 0 := nu2_odd _ hyodd
    constructor
    · intro h; exact Or.inr ⟨hyodd, by simpa [hny] using h.symm⟩
    · intro h; rcases h with ⟨h0, _⟩ | ⟨_, h1⟩
      · omega
      · simpa [hny] using h1.symm


theorem nu2_dvd_iff (t n : Nat) (hn : n ≠ 0) : t ≤ nu2 n ↔ 2^t ∣ n := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
    constructor
    · intro h
      have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hmod with heven | hodd
      · have hn2 : n = 2 * (n / 2) := by omega
        have hhalf : n / 2 ≠ 0 := by omega
        have hnu : nu2 n = nu2 (n / 2) + 1 := by
          calc nu2 n = nu2 (2 * (n / 2)) := congrArg nu2 hn2
            _ = nu2 (n / 2) + 1 := nu2_two_mul _ hhalf
        have hdvd2 : 2^t ∣ n / 2 := (ih (n / 2) hhalf).mp (by omega)
        rw [hn2, Nat.pow_succ]
        rw [Nat.mul_comm]
        exact Nat.mul_dvd_mul_left 2 hdvd2
      · have h0 : nu2 n = 0 := nu2_odd n hodd
        omega
    · intro hd
      rcases hd with ⟨q, hq⟩
      have hq0 : q ≠ 0 := by
        intro hz; subst q; simp at hq; omega
      have heq : n = 2 * (2^t * q) := by
        rw [hq, Nat.pow_succ]
        simp [Nat.mul_comm, Nat.mul_left_comm]
      have hhalf : 2^t * q ≠ 0 := by
        have hp : 0 < 2^t := Nat.pow_pos (by decide)
        omega
      have hnu : nu2 n = nu2 (2^t * q) + 1 := by
        rw [heq]
        rw [nu2_two_mul _ hhalf]
      rw [hnu, nu2_scale t q hq0]
      omega

theorem scale_decomp (p : Nat) (hp : p ≠ 0) : p = 2^nu2 p * (p / 2^nu2 p) := by
  have hdvd : 2^nu2 p ∣ p := (nu2_dvd_iff (nu2 p) p hp).mp (Nat.le_refl _)
  exact (Nat.mul_div_cancel' hdvd).symm

theorem odd_part (p : Nat) (hp : p ≠ 0) : (p / 2^nu2 p) % 2 = 1 := by
  let m := p / 2^nu2 p
  have hmul : p = 2^nu2 p * m := scale_decomp p hp
  have hm0 : m ≠ 0 := by
    intro hz
    have : p = 0 := by rw [hmul, hz]; simp
    exact hp this
  have hnu : nu2 p = nu2 p + nu2 m := by
    calc nu2 p = nu2 (2^nu2 p * m) := congrArg nu2 hmul
      _ = nu2 p + nu2 m := nu2_scale (nu2 p) m hm0
  have hnz : nu2 m = 0 := by omega
  have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · exfalso
    have hm2 : m = 2 * (m/2) := by omega
    have hstep : nu2 m = nu2 (m/2) + 1 := by
      calc nu2 m = nu2 (2 * (m/2)) := congrArg nu2 hm2
        _ = nu2 (m/2) + 1 := nu2_two_mul _ (by omega)
    omega
  · exact h1


theorem p_decomp_mul (p : Nat) (hp : p ≠ 0) :
    2^nu2 p * (p / 2^nu2 p) = p := (scale_decomp p hp).symm

theorem mismatch_iff (f : Nat → Nat) (p j : Nat) (hj : j ≠ 0) (hp : p ≠ 0)
    (t m : Nat) (ht : t = nu2 p) (hm0 : m = p / 2^t) (hm : m % 2 = 1) :
    (c f j ≠ c f (j + p)) ↔ ∃ y, j = 2^t * y ∧ Mset f t m y := by
  subst ht
  subst hm0
  have hpm : 2^nu2 p * (p / 2^nu2 p) = p := p_decomp_mul p hp
  have hmpos : p / 2^nu2 p ≠ 0 := by
    intro h0
    have : p = 0 := by rw [← hpm, h0]; simp
    exact hp this
  have hmuladd : ∀ y, 2^nu2 p * y + 2^nu2 p * (p / 2^nu2 p) =
      2^nu2 p * (y + p / 2^nu2 p) := fun y => (Nat.mul_add _ _ _).symm
  constructor
  · intro hne
    have hge : nu2 p ≤ nu2 j := by
      rcases nu2_add_trichotomy j p hj hp with h | h | h
      · exfalso; unfold c at hne; exact hne (by rw [h.2])
      · omega
      · omega
    have hdvd : 2^nu2 p ∣ j := (nu2_dvd_iff (nu2 p) j hj).mp hge
    rcases hdvd with ⟨y, hy⟩
    refine ⟨y, hy, ?_⟩
    have hy0 : y ≠ 0 := by
      intro h0; subst y; rw [Nat.mul_zero] at hy; exact hj hy
    have hsum0 : y + p / 2^nu2 p ≠ 0 := by
      have hb : 0 < p / 2^nu2 p := Nat.pos_of_ne_zero hmpos
      omega
    have hleft : nu2 (2^nu2 p * y) = nu2 p + nu2 y := nu2_scale (nu2 p) y hy0
    have hright : nu2 (2^nu2 p * y + 2^nu2 p * (p / 2^nu2 p)) =
        nu2 p + nu2 (y + p / 2^nu2 p) := by
      rw [hmuladd y]
      exact nu2_scale (nu2 p) (y + p / 2^nu2 p) hsum0
    unfold Mset c
    unfold c at hne
    rw [hy] at hne
    have hjp : 2^nu2 p * y + p = 2^nu2 p * y + 2^nu2 p * (p / 2^nu2 p) := by rw [hpm]
    rw [hjp] at hne
    rw [hmuladd y] at hne
    rw [nu2_scale (nu2 p) (y + p / 2^nu2 p) hsum0] at hne
    rw [hright]
    exact hne
  · rintro ⟨y, hy, hM⟩
    have hy0 : y ≠ 0 := by
      intro h0; subst y; rw [Nat.mul_zero] at hy; exact hj hy
    have hsum0 : y + p / 2^nu2 p ≠ 0 := by
      have hb : 0 < p / 2^nu2 p := Nat.pos_of_ne_zero hmpos
      omega
    have hleft : nu2 (2^nu2 p * y) = nu2 p + nu2 y := nu2_scale (nu2 p) y hy0
    have hright : nu2 (2^nu2 p * y + 2^nu2 p * (p / 2^nu2 p)) =
        nu2 p + nu2 (y + p / 2^nu2 p) := by
      rw [hmuladd y]
      exact nu2_scale (nu2 p) (y + p / 2^nu2 p) hsum0
    unfold Mset c at hM
    rw [hleft, hright] at hM
    have hjp : 2^nu2 p * y + p = 2^nu2 p * y + 2^nu2 p * (p / 2^nu2 p) := by rw [hpm]
    unfold c
    rw [hy, hjp]
    rw [hleft, hright]
    exact hM


def PeriodAt (f : Nat → Nat) (p i l : Nat) : Prop :=
  ∀ k, k + p < l → c f (i + k) = c f (i + k + p)

def HasPeriodLen (f : Nat → Nat) (p l : Nat) : Prop :=
  ∃ i, 1 ≤ i ∧ PeriodAt f p i l

theorem mismatch_iff_dvd (f : Nat → Nat) (p j : Nat) (hj : j ≠ 0) (hp : p ≠ 0)
    (hB : ∀ u, 1 ≤ u → Bset f (nu2 p) u) :
    (c f j ≠ c f (j + p)) ↔ 2^nu2 p ∣ j := by
  let m := p / 2^nu2 p
  have hm : m % 2 = 1 := odd_part p hp
  have hiff := mismatch_iff f p j hj hp (nu2 p) m rfl rfl hm
  constructor
  · intro hne; rcases hiff.mp hne with ⟨y, hy, _⟩; exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩
    apply hiff.mpr; refine ⟨y, hy, ?_⟩
    have hy0 : y ≠ 0 := by intro h; subst y; rw [Nat.mul_zero] at hy; exact hj hy
    rw [Mset_iff f (nu2 p) m y hy0 hm]
    by_cases hye : y % 2 = 0
    · left; refine ⟨hye, hB (nu2 y) (by
        have hp2 : 0 < y := Nat.pos_of_ne_zero hy0
        have heven : y = 2 * (y/2) := by omega
        have hs : nu2 y = nu2 (y/2) + 1 := by
          calc nu2 y = nu2 (2 * (y/2)) := congrArg nu2 heven
            _ = nu2 (y/2) + 1 := nu2_two_mul _ (by omega)
        omega)⟩
    · have hyo : y % 2 = 1 := by omega
      right; refine ⟨hyo, hB (nu2 (y + m)) (by
        have hm0 : m ≠ 0 := by intro h; rw [h] at hm; simp at hm
        have hposm : 0 < m := Nat.pos_of_ne_zero hm0
        have hsum2 : y + m = 2 * ((y + m)/2) := by
          have hmod : (y + m) % 2 = 0 := by rw [Nat.add_mod, hyo, hm]
          omega
        have hs : nu2 (y + m) = nu2 ((y + m)/2) + 1 := by
          calc nu2 (y + m) = nu2 (2 * ((y + m)/2)) := congrArg nu2 hsum2
            _ = nu2 ((y + m)/2) + 1 := nu2_two_mul _ (by omega)
        omega)⟩


theorem multiple_in_interior (i D : Nat) (hi : 1 ≤ i) (hD : 1 ≤ D) :
    ∃ q r, D * q + r = i + D - 1 ∧ r < D ∧ i ≤ D * q ∧ D * q < i + D := by
  let q := (i + D - 1) / D
  let r := (i + D - 1) % D
  have hq : D * q + r = i + D - 1 := Nat.div_add_mod (i + D - 1) D
  have hr : r < D := Nat.mod_lt _ hD
  refine ⟨q, r, hq, hr, ?_, ?_⟩ <;> omega

theorem not_dvd_of_pos_of_lt (D j : Nat) (hD : 0 < D) (hj0 : 0 < j) (hjlt : j < D) :
    ¬ D ∣ j := by
  intro h
  rcases h with ⟨q, hq⟩
  cases q with
  | zero => rw [Nat.mul_zero] at hq; omega
  | succ q =>
    have hge : D ≤ D * (q+1) := by
      have : D * 1 ≤ D * (q+1) := Nat.mul_le_mul_left D (by omega)
      simpa using this
    omega

theorem hasPeriod_iff_bound_of_fullB (f : Nat → Nat) (p l : Nat)
    (hp : p ≠ 0) (hB : ∀ u, 1 ≤ u → Bset f (nu2 p) u) :
    (∃ i, 1 ≤ i ∧ PeriodAt f p i l) ↔ l ≤ p + 2^nu2 p - 1 := by
  constructor
  · rintro ⟨i, hi, hP⟩
    by_cases hle : l ≤ p + 2^nu2 p - 1
    · exact hle
    · exfalso
      have hD : 1 ≤ 2^nu2 p := Nat.pow_pos (by decide)
      have hrD : 2^nu2 p ≤ l - p := by omega
      rcases multiple_in_interior i (2^nu2 p) hi hD with ⟨q, r, hq, hr, hlo, hhi⟩
      let j := 2^nu2 p * q
      have hj0 : 0 < j := by omega
      have hk : j - i + p < l := by omega
      have hPj := hP (j - i) hk
      have heq : c f j = c f (j + p) := by
        simpa [show i + (j - i) = j by omega] using hPj
      have hne := (mismatch_iff_dvd f p j (by omega) hp hB).mpr ⟨q, rfl⟩
      exact hne heq
  · intro hle
    refine ⟨1, by decide, ?_⟩
    intro k hkp
    let j := 1 + k
    have hj0 : 0 < j := by omega
    have hjlt : j < 2^nu2 p := by omega
    have hnd : ¬ (2^nu2 p ∣ j) := not_dvd_of_pos_of_lt _ _ (Nat.pow_pos (by decide)) hj0 hjlt
    have hmat : ¬ (c f j ≠ c f (j + p)) := by
      intro hne
      exact hnd ((mismatch_iff_dvd f p j (by omega) hp hB).mp hne)
    have heq : c f j = c f (j + p) := by
      by_cases h : c f j = c f (j + p)
      · exact h
      · exact (hmat h).elim
    simpa [j, Nat.add_assoc] using heq


theorem nu2_16 : nu2 16 = 4 := by
  have : (16:Nat) = 2^4 := by decide
  rw [this, nu2_pow_two]

theorem nu2_eq_one_of_mod4 (n : Nat) (h : n % 4 = 2) : nu2 n = 1 := by
  have hn0 : n ≠ 0 := by omega
  have heven : n % 2 = 0 := by omega
  have hodd : (n/2) % 2 = 1 := by omega
  have hn2 : n = 2 * (n/2) := by omega
  calc nu2 n = nu2 (2 * (n/2)) := congrArg nu2 hn2
    _ = nu2 (n/2) + 1 := nu2_two_mul _ (by omega)
    _ = 0 + 1 := by rw [nu2_odd _ hodd]

theorem nu2_eq_two_of_mod8 (n : Nat) (h : n % 8 = 4) : nu2 n = 2 := by
  have hn0 : n ≠ 0 := by omega
  have hn2 : n = 2 * (n/2) := by omega
  have hhalf : (n/2) % 4 = 2 := by omega
  calc nu2 n = nu2 (2 * (n/2)) := congrArg nu2 hn2
    _ = nu2 (n/2) + 1 := nu2_two_mul _ (by omega)
    _ = 1 + 1 := by rw [nu2_eq_one_of_mod4 _ hhalf]

theorem nu2_eq_one_of_mod16_2 (n : Nat) (h : n % 16 = 2) : nu2 n = 1 := by
  apply nu2_eq_one_of_mod4
  have : n % 16 % 4 = n % 4 := by omega
  omega

theorem nu2_eq_one_of_mod16_6 (n : Nat) (h : n % 16 = 6) : nu2 n = 1 := by
  apply nu2_eq_one_of_mod4
  omega

theorem nu2_eq_one_of_mod16_10 (n : Nat) (h : n % 16 = 10) : nu2 n = 1 := by
  apply nu2_eq_one_of_mod4
  omega

theorem nu2_eq_one_of_mod16_14 (n : Nat) (h : n % 16 = 14) : nu2 n = 1 := by
  apply nu2_eq_one_of_mod4
  omega

theorem nu2_eq_two_of_mod16_4 (n : Nat) (h : n % 16 = 4) : nu2 n = 2 := by
  apply nu2_eq_two_of_mod8
  omega

theorem nu2_eq_two_of_mod16_12 (n : Nat) (h : n % 16 = 12) : nu2 n = 2 := by
  apply nu2_eq_two_of_mod8
  omega


theorem gap_le_three_of_oddB (f : Nat → Nat) (t m : Nat) (hm : m % 2 = 1)
    (hB : ∀ u, Bset f t u ↔ u % 2 = 1)
    (y : Nat) (hy : 1 ≤ y) :
    Mset f t m y ∨ Mset f t m (y+1) ∨ Mset f t m (y+2) := by
  have M_even : ∀ z, 1 ≤ z → z % 2 = 0 → (Mset f t m z ↔ nu2 z % 2 = 1) := by
    intro z hpos hz
    have hz0 : z ≠ 0 := by omega
    rw [Mset_iff f t m z hz0 hm]
    constructor
    · rintro (⟨_, h⟩ | ⟨h1, _⟩)
      · exact (hB (nu2 z)).mp h
      · omega
    · intro h
      left
      exact ⟨hz, (hB _).mpr h⟩
  have M_odd : ∀ z, 1 ≤ z → z % 2 = 1 → (Mset f t m z ↔ nu2 (z+m) % 2 = 1) := by
    intro z hpos hz
    have hz0 : z ≠ 0 := by omega
    rw [Mset_iff f t m z hz0 hm]
    constructor
    · rintro (⟨h0, _⟩ | ⟨_, h⟩)
      · omega
      · exact (hB _).mp h
    · intro h
      right
      exact ⟨hz, (hB _).mpr h⟩
  by_cases hy2 : y % 2 = 0
  · have hpair : (y % 4 = 0 ∧ (y+2) % 4 = 2) ∨ (y % 4 = 2 ∧ (y+2) % 4 = 0) := by omega
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; right
      have hnu : nu2 (y+2) = 1 := nu2_eq_one_of_mod4 _ h2
      exact (M_even (y+2) (by omega) (by omega)).mpr (by rw [hnu])
    · left
      have hnu : nu2 y = 1 := nu2_eq_one_of_mod4 _ h1
      exact (M_even y (by omega) hy2).mpr (by rw [hnu])
  · have hyo : y % 2 = 1 := by omega
    have hsum_even : (y + m) % 2 = 0 := by rw [Nat.add_mod, hyo, hm]
    have hsum2_even : (y + 2 + m) % 2 = 0 := by omega
    have hpair : ((y+m) % 4 = 0 ∧ (y+2+m) % 4 = 2) ∨
        ((y+m) % 4 = 2 ∧ (y+2+m) % 4 = 0) := by omega
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; right
      have hnu : nu2 (y + 2 + m) = 1 := nu2_eq_one_of_mod4 _ h2
      exact (M_odd (y+2) (by omega) (by omega)).mpr (by rw [hnu])
    · left
      have hnu : nu2 (y + m) = 1 := nu2_eq_one_of_mod4 _ h1
      exact (M_odd y (by omega) hyo).mpr (by rw [hnu])


theorem mismatch_scale (f : Nat → Nat) (p j : Nat) (hj : j ≠ 0) (hp : p ≠ 0) :
    (c f j ≠ c f (j + p)) ↔
      ∃ y, 1 ≤ y ∧ j = 2^nu2 p * y ∧ Mset f (nu2 p) (p / 2^nu2 p) y := by
  have hm := odd_part p hp
  have hiff := mismatch_iff f p j hj hp (nu2 p) (p / 2^nu2 p) rfl rfl hm
  constructor
  · intro h
    rcases hiff.mp h with ⟨y, hy, hM⟩
    have hy0 : y ≠ 0 := by intro h0; subst y; rw [Nat.mul_zero] at hy; exact hj hy
    exact ⟨y, Nat.pos_of_ne_zero hy0, hy, hM⟩
  · rintro ⟨y, hy1, hy, hM⟩
    exact hiff.mpr ⟨y, hy, hM⟩



theorem nu2_period_two_pow (f : Nat → Nat) (t j : Nat) (hj : 1 ≤ j)
    (hB : ∀ u, ¬ Bset f t u) : c f (j + 2^t) = c f j := by
  have hfun : ∀ u, f (t+u) = f t := by
    intro u
    by_cases hu : u = 0
    · rw [hu, Nat.add_zero]
    · have hu1 : 1 ≤ u := Nat.pos_of_ne_zero hu
      have := hB u
      unfold Bset at this
      by_cases h : f (t+u) = f t
      · exact h
      · exact (this h).elim
  have hjt : j ≠ 0 := by omega
  have hpt : 2^t > 0 := Nat.pow_pos (by decide)
  rcases nu2_add_trichotomy j (2^t) hjt (by omega) with h | h | h
  · rw [show nu2 (2^t) = t by exact nu2_pow_two t] at h
    have hlt : nu2 j < t := h.1
    unfold c
    rw [h.2]
  · rw [show nu2 (2^t) = t by exact nu2_pow_two t] at h
    have hgt : t < nu2 j := h.1
    unfold c
    rw [h.2]
    have h1 : f (nu2 j) = f t := by
      have hed : nu2 j = t + (nu2 j - t) := by omega
      rw [hed]; exact hfun (nu2 j - t)
    rw [h1]
  · rw [show nu2 (2^t) = t by exact nu2_pow_two t] at h
    unfold c
    have hjeq : nu2 j = t := h.1
    have hle : t + 1 ≤ nu2 (j + 2^t) := by omega
    have h1 : f t = f (nu2 (j + 2^t)) := by
      have hed : nu2 (j + 2^t) = t + (nu2 (j + 2^t) - t) := by omega
      rw [hed]; exact (hfun (nu2 (j + 2^t) - t)).symm
    rw [hjeq]
    exact h1.symm


theorem Mset_even_iff (f : Nat → Nat) (t m y : Nat) (hm : m % 2 = 1)
    (hy0 : y ≠ 0) (hye : y % 2 = 0) (hB : ∀ u, Bset f t u ↔ u % 2 = 1) :
    Mset f t m y ↔ nu2 y % 2 = 1 := by
  rw [Mset_iff f t m y hy0 hm]
  constructor
  · rintro (⟨_, h⟩ | ⟨h1, _⟩)
    · exact (hB _).mp h
    · omega
  · intro h
    exact Or.inl ⟨hye, (hB _).mpr h⟩

theorem Mset_odd_iff (f : Nat → Nat) (t m y : Nat) (hm : m % 2 = 1)
    (hy0 : y ≠ 0) (hyo : y % 2 = 1) (hB : ∀ u, Bset f t u ↔ u % 2 = 1) :
    Mset f t m y ↔ nu2 (y + m) % 2 = 1 := by
  rw [Mset_iff f t m y hy0 hm]
  constructor
  · rintro (⟨h0, _⟩ | ⟨_, h⟩)
    · omega
    · exact (hB _).mp h
  · intro h
    exact Or.inr ⟨hyo, (hB _).mpr h⟩

theorem mod16_add_eq (m z r : Nat) (hr : r = m % 16) :
    (z + m) % 16 = (z + r) % 16 := by
  have h : m = 16 * (m / 16) + r := by
    rw [hr]
    exact (Nat.div_add_mod m 16).symm.trans (by rw [Nat.mul_comm])
  rw [h]
  omega


theorem nu2_two : nu2 2 = 1 := by
  have : (2:Nat) = 2 * 1 := by decide
  rw [this]
  rw [nu2_two_mul 1 (by decide)]
  simp [nu2]

theorem nu2_three : nu2 3 = 0 := nu2_odd 3 (by decide)
theorem nu2_four : nu2 4 = 2 := by
  have : (4:Nat) = 2 ^ 2 := by decide
  rw [this, nu2_pow_two]
theorem nu2_five : nu2 5 = 0 := nu2_odd 5 (by decide)
theorem nu2_six : nu2 6 = 1 := by
  have : (6:Nat) % 4 = 2 := by decide
  exact nu2_eq_one_of_mod4 6 this

theorem witness_case1 (f : Nat → Nat) (t m : Nat) (hm : m % 2 = 1)
    (hB : ∀ u, Bset f t u ↔ u % 2 = 1) (h : m % 16 = 1) :
    Mset f t m 2 ∧ Mset f t m 5 ∧ ¬ Mset f t m 3 ∧ ¬ Mset f t m 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Mset_even_iff f t m 2 hm (by decide) (by decide) hB).mpr (by rw [nu2_two])
  · have hm5 : (5 + m) % 16 = 6 := by omega
    have hnu : nu2 (5 + m) = 1 := nu2_eq_one_of_mod16_6 _ hm5
    exact (Mset_odd_iff f t m 5 hm (by decide) (by decide) hB).mpr (by rw [hnu])
  · intro hM
    have := (Mset_odd_iff f t m 3 hm (by decide) (by decide) hB).mp hM
    have hm3 : (3 + m) % 16 = 4 := by omega
    have hnu3 : nu2 (3 + m) = 2 := nu2_eq_two_of_mod16_4 _ hm3
    rw [hnu3] at this; exact absurd this (by decide)
  · intro hM
    have := (Mset_even_iff f t m 4 hm (by decide) (by decide) hB).mp hM
    rw [nu2_four] at this; exact absurd this (by decide)


theorem witness_case3 (f : Nat → Nat) (t m : Nat) (hm : m % 2 = 1)
    (hB : ∀ u, Bset f t u ↔ u % 2 = 1) (h : m % 16 = 3) :
    Mset f t m 15 ∧ Mset f t m 18 ∧ ¬ Mset f t m 16 ∧ ¬ Mset f t m 17 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hm15 : (15 + m) % 16 = 2 := by omega
    have hnu : nu2 (15 + m) = 1 := nu2_eq_one_of_mod16_2 _ hm15
    exact (Mset_odd_iff f t m 15 hm (by decide) (by decide) hB).mpr (by rw [hnu])
  · have hm18 : (18 + m) % 16 = 5 := by omega
    have h18e : (18:Nat) % 2 = 0 := by decide
    exact (Mset_even_iff f t m 18 hm (by decide) h18e hB).mpr (by
      have h18 : (18:Nat) = 2 * 9 := by decide
      have hnu : nu2 18 = nu2 9 + 1 := by
        calc nu2 18 = nu2 (2 * 9) := congrArg nu2 h18
          _ = nu2 9 + 1 := nu2_two_mul 9 (by decide)
      rw [hnu, nu2_odd 9 (by decide)])
  · intro hM
    have hM16 := (Mset_even_iff f t m 16 hm (by decide) (by decide) hB).mp hM
    rw [nu2_16] at hM16
    exact absurd hM16 (by decide)
  · intro hM
    have := (Mset_odd_iff f t m 17 hm (by decide) (by decide) hB).mp hM
    have hm17 : (17 + m) % 16 = 4 := by omega
    have hnu : nu2 (17 + m) = 2 := nu2_eq_two_of_mod16_4 _ hm17
    rw [hnu] at this; exact absurd this (by decide)


theorem mismatch_scaled (f : Nat → Nat) (p j : Nat) (hj : j ≠ 0) (hp : p ≠ 0) :
    (c f j ≠ c f (j + p)) ↔
      ∃ y, 1 ≤ y ∧ j = 2^nu2 p * y ∧ Mset f (nu2 p) (p / 2^nu2 p) y := by
  have hm := odd_part p hp
  have hiff := mismatch_iff f p j hj hp (nu2 p) (p / 2^nu2 p) rfl rfl hm
  constructor
  · intro h
    rcases hiff.mp h with ⟨y, hy, hM⟩
    have hy0 : y ≠ 0 := by intro h0; subst y; rw [Nat.mul_zero] at hy; exact hj hy
    exact ⟨y, Nat.pos_of_ne_zero hy0, hy, hM⟩
  · rintro ⟨y, hy1, hy, hM⟩
    exact hiff.mpr ⟨y, hy, hM⟩

theorem period_bound_of_gap (f : Nat → Nat) (p i l t m G : Nat)
    (hp : p ≠ 0) (hm : m % 2 = 1) (ht : t = nu2 p) (hm0 : m = p / 2^t)
    (hi : 1 ≤ i) (hP : PeriodAt f p i l)
    (hgap : ∀ y, 1 ≤ y → ∃ z, y ≤ z ∧ z < y + G ∧ Mset f t m z) :
    l ≤ p + 2^t * G - 1 := by
  subst ht; subst hm0
  let D := 2^nu2 p
  have hDpos : 0 < D := Nat.pow_pos (by decide)
  by_cases hle : l ≤ p + D * G - 1
  · exact hle
  · exfalso
    have hlen : D * G ≤ l - p := by omega
    rcases multiple_in_interior i D hi (by omega) with ⟨y0, r0, hyq, hr0, hlo0, hhi0⟩
    have hlo : i ≤ D * y0 := hlo0
    have hhi : D * y0 < i + D := hhi0
    have hy0pos : 1 ≤ y0 := by
      have hpos : 0 < i + D - 1 := by omega
      by_cases hz : y0 = 0
      · rw [hz] at hlo; omega
      · omega
    rcases hgap y0 hy0pos with ⟨z, hz1, hz2, hMz⟩
    let j := D * z
    have hjlo : i ≤ j := Nat.le_trans hlo (Nat.mul_le_mul_left D hz1)
    have hjhi : j < i + (l - p) := by
      have h1 : D * z ≤ D * (y0 + (G - 1)) := Nat.mul_le_mul_left D (by omega)
      have h2 : D * (y0 + (G - 1)) = D * y0 + D * (G - 1) := Nat.mul_add D y0 (G - 1)
      have h3 : D * (G - 1) + D = D * G := by
        rw [← Nat.mul_succ]
        congr 1
        omega
      omega
    have hjne : j ≠ 0 := by omega
    have hk : j - i + p < l := by omega
    have hper := hP (j - i) hk
    have heq : c f j = c f (j + p) := by
      have hid : i + (j - i) = j := by omega
      rw [hid] at hper
      exact hper
    have hzpos : 1 ≤ z := Nat.le_trans hy0pos hz1
    have hne := (mismatch_scaled f p j hjne hp).mpr ⟨z, hzpos, show j = 2^nu2 p * z from rfl, hMz⟩
    exact hne heq

theorem period_exists_of_witness (f : Nat → Nat) (p t m G y : Nat)
    (hp : p ≠ 0) (hm : m % 2 = 1) (ht : t = nu2 p) (hm0 : m = p / 2^t) (hG : 1 ≤ G)
    (hy : 1 ≤ y) (hMy : Mset f t m y) (hMyG : Mset f t m (y + G))
    (hnone : ∀ z, y < z → z < y + G → ¬ Mset f t m z) :
    HasPeriodLen f p (p + 2^t * G - 1) := by
  subst ht; subst hm0
  let D := 2^nu2 p
  have hDpos : 0 < D := Nat.pow_pos (by decide)
  refine ⟨D * y + 1, (by omega : 1 ≤ D * y + 1), ?_⟩
  intro k hkp
  have hkp' : k + p < p + D * G - 1 := hkp
  let j := D * y + 1 + k
  have hj0 : 0 < j := by omega
  have hjne : j ≠ 0 := by omega
  have hklt : k < D * G := by omega
  have hjlt : j < D * y + D * G := by dsimp [j]; omega
  by_cases hne : c f j ≠ c f (j + p)
  · rcases (mismatch_scaled f p j hjne hp).mp hne with ⟨z, hz1, hz_eq, hMz⟩
    have hzlo : y < z := by
      by_cases hzle : z ≤ y
      · have h1 : D * z ≤ D * y := Nat.mul_le_mul_left D hzle
        have h2 : j = D * z := hz_eq
        have h3 : D * y + 1 ≤ j := by omega
        omega
      · omega
    have hzhi : z < y + G := by
      by_cases hge : z < y + G
      · exact hge
      · have h1 : y + G ≤ z := by omega
        have h2 : D * (y + G) ≤ D * z := Nat.mul_le_mul_left D h1
        have h3 : D * (y + G) = D * y + D * G := Nat.mul_add _ _ _
        have h4 : j = D * z := hz_eq
        omega
    exact (hnone z hzlo hzhi hMz).elim
  · have h : c f j = c f (j + p) := by
      by_cases hh : c f j = c f (j + p)
      · exact hh
      · exact (hne hh).elim
    change c f j = c f (j + p)
    exact h




theorem witness_case5 (f : Nat → Nat) (t m : Nat) (hm : m % 2 = 1)
    (hB : ∀ u, Bset f t u ↔ u % 2 = 1) (h : m % 16 = 5) :
    Mset f t m 14 ∧ Mset f t m 17 ∧ ¬ Mset f t m 15 ∧ ¬ Mset f t m 16 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Mset_even_iff f t m 14 hm (by decide) (by decide) hB).mpr (by
      have h14 : (14:Nat) % 4 = 2 := by decide
      rw [nu2_eq_one_of_mod4 14 h14])
  · have hm17 : (17 + m) % 16 = 6 := by omega
    have hnu : nu2 (17 + m) = 1 := nu2_eq_one_of_mod16_6 _ hm17
    exact (Mset_odd_iff f t m 17 hm (by decide) (by decide) hB).mpr (by rw [hnu])
  · intro hM
    have h := (Mset_odd_iff f t m 15 hm (by decide) (by decide) hB).mp hM
    have hm15 : (15 + m) % 16 = 4 := by omega
    have hnu : nu2 (15 + m) = 2 := nu2_eq_two_of_mod16_4 _ hm15
    rw [hnu] at h; exact absurd h (by decide)
  · intro hM
    have h := (Mset_even_iff f t m 16 hm (by decide) (by decide) hB).mp hM
    rw [nu2_16] at h; exact absurd h (by decide)

theorem witness_case7 (f : Nat → Nat) (t m : Nat) (hm : m % 2 = 1)
    (hB : ∀ u, Bset f t u ↔ u % 2 = 1) (h : m % 16 = 7) :
    Mset f t m 3 ∧ Mset f t m 6 ∧ ¬ Mset f t m 4 ∧ ¬ Mset f t m 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hm3 : (3 + m) % 16 = 10 := by omega
    have hnu : nu2 (3 + m) = 1 := nu2_eq_one_of_mod16_10 _ hm3
    exact (Mset_odd_iff f t m 3 hm (by decide) (by decide) hB).mpr (by rw [hnu])
  · exact (Mset_even_iff f t m 6 hm (by decide) (by decide) hB).mpr (by
      have h6 : (6:Nat) % 4 = 2 := by decide
      rw [nu2_eq_one_of_mod4 6 h6])
  · intro hM
    have h := (Mset_even_iff f t m 4 hm (by decide) (by decide) hB).mp hM
    rw [nu2_four] at h; exact absurd h (by decide)
  · intro hM
    have h := (Mset_odd_iff f t m 5 hm (by decide) (by decide) hB).mp hM
    have hm5 : (5 + m) % 16 = 12 := by omega
    have hnu : nu2 (5 + m) = 2 := nu2_eq_two_of_mod16_12 _ hm5
    rw [hnu] at h; exact absurd h (by decide)

theorem witness_case9 (f : Nat → Nat) (t m : Nat) (hm : m % 2 = 1)
    (hB : ∀ u, Bset f t u ↔ u % 2 = 1) (h : m % 16 = 9) :
    Mset f t m 2 ∧ Mset f t m 5 ∧ ¬ Mset f t m 3 ∧ ¬ Mset f t m 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Mset_even_iff f t m 2 hm (by decide) (by decide) hB).mpr (by rw [nu2_two])
  · have hm5 : (5 + m) % 16 = 14 := by omega
    have hnu : nu2 (5 + m) = 1 := nu2_eq_one_of_mod16_14 _ hm5
    exact (Mset_odd_iff f t m 5 hm (by decide) (by decide) hB).mpr (by rw [hnu])
  · intro hM
    have h := (Mset_odd_iff f t m 3 hm (by decide) (by decide) hB).mp hM
    have hm3 : (3 + m) % 16 = 12 := by omega
    have hnu : nu2 (3 + m) = 2 := nu2_eq_two_of_mod16_12 _ hm3
    rw [hnu] at h; exact absurd h (by decide)
  · intro hM
    have h := (Mset_even_iff f t m 4 hm (by decide) (by decide) hB).mp hM
    rw [nu2_four] at h; exact absurd h (by decide)


theorem witness_case11 (f : Nat → Nat) (t m : Nat) (hm : m % 2 = 1)
    (hB : ∀ u, Bset f t u ↔ u % 2 = 1) (h : m % 16 = 11) :
    Mset f t m 15 ∧ Mset f t m 18 ∧ ¬ Mset f t m 16 ∧ ¬ Mset f t m 17 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hm15 : (15 + m) % 16 = 10 := by omega
    have hnu : nu2 (15 + m) = 1 := nu2_eq_one_of_mod16_10 _ hm15
    exact (Mset_odd_iff f t m 15 hm (by decide) (by decide) hB).mpr (by rw [hnu])
  · exact (Mset_even_iff f t m 18 hm (by decide) (by decide) hB).mpr (by
      have h18 : (18:Nat) = 2 * 9 := by decide
      have hnu : nu2 18 = nu2 9 + 1 := by
        calc nu2 18 = nu2 (2 * 9) := congrArg nu2 h18
          _ = nu2 9 + 1 := nu2_two_mul 9 (by decide)
      rw [hnu, nu2_odd 9 (by decide)])
  · intro hM
    have h := (Mset_even_iff f t m 16 hm (by decide) (by decide) hB).mp hM
    rw [nu2_16] at h; exact absurd h (by decide)
  · intro hM
    have h := (Mset_odd_iff f t m 17 hm (by decide) (by decide) hB).mp hM
    have hm17 : (17 + m) % 16 = 12 := by omega
    have hnu : nu2 (17 + m) = 2 := nu2_eq_two_of_mod16_12 _ hm17
    rw [hnu] at h; exact absurd h (by decide)

theorem witness_case13 (f : Nat → Nat) (t m : Nat) (hm : m % 2 = 1)
    (hB : ∀ u, Bset f t u ↔ u % 2 = 1) (h : m % 16 = 13) :
    Mset f t m 14 ∧ Mset f t m 17 ∧ ¬ Mset f t m 15 ∧ ¬ Mset f t m 16 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Mset_even_iff f t m 14 hm (by decide) (by decide) hB).mpr (by
      have h14 : (14:Nat) % 4 = 2 := by decide
      rw [nu2_eq_one_of_mod4 14 h14])
  · have hm17 : (17 + m) % 16 = 14 := by omega
    have hnu : nu2 (17 + m) = 1 := nu2_eq_one_of_mod16_14 _ hm17
    exact (Mset_odd_iff f t m 17 hm (by decide) (by decide) hB).mpr (by rw [hnu])
  · intro hM
    have h := (Mset_odd_iff f t m 15 hm (by decide) (by decide) hB).mp hM
    have hm15 : (15 + m) % 16 = 12 := by omega
    have hnu : nu2 (15 + m) = 2 := nu2_eq_two_of_mod16_12 _ hm15
    rw [hnu] at h; exact absurd h (by decide)
  · intro hM
    have h := (Mset_even_iff f t m 16 hm (by decide) (by decide) hB).mp hM
    rw [nu2_16] at h; exact absurd h (by decide)

theorem witness_case15 (f : Nat → Nat) (t m : Nat) (hm : m % 2 = 1)
    (hB : ∀ u, Bset f t u ↔ u % 2 = 1) (h : m % 16 = 15) :
    Mset f t m 3 ∧ Mset f t m 6 ∧ ¬ Mset f t m 4 ∧ ¬ Mset f t m 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hm3 : (3 + m) % 16 = 2 := by omega
    have hnu : nu2 (3 + m) = 1 := nu2_eq_one_of_mod16_2 _ hm3
    exact (Mset_odd_iff f t m 3 hm (by decide) (by decide) hB).mpr (by rw [hnu])
  · exact (Mset_even_iff f t m 6 hm (by decide) (by decide) hB).mpr (by
      have h6 : (6:Nat) % 4 = 2 := by decide
      rw [nu2_eq_one_of_mod4 6 h6])
  · intro hM
    have h := (Mset_even_iff f t m 4 hm (by decide) (by decide) hB).mp hM
    rw [nu2_four] at h; exact absurd h (by decide)
  · intro hM
    have h := (Mset_odd_iff f t m 5 hm (by decide) (by decide) hB).mp hM
    have hm5 : (5 + m) % 16 = 4 := by omega
    have hnu : nu2 (5 + m) = 2 := nu2_eq_two_of_mod16_4 _ hm5
    rw [hnu] at h; exact absurd h (by decide)


theorem gap_three_witness (f : Nat → Nat) (t m : Nat) (hm : m % 2 = 1)
    (hB : ∀ u, Bset f t u ↔ u % 2 = 1) :
    ∃ y, 1 ≤ y ∧ Mset f t m y ∧ Mset f t m (y+3) ∧
      ¬ Mset f t m (y+1) ∧ ¬ Mset f t m (y+2) := by
  have hmod : m % 16 < 16 := Nat.mod_lt m (by decide)
  have hodd : (m % 16) % 2 = 1 := by omega
  have hlt : m % 16 = 1 ∨ m % 16 = 3 ∨ m % 16 = 5 ∨ m % 16 = 7 ∨
      m % 16 = 9 ∨ m % 16 = 11 ∨ m % 16 = 13 ∨ m % 16 = 15 := by omega
  rcases hlt with h1 | h3 | h5 | h7 | h9 | h11 | h13 | h15
  · exact ⟨2, by decide, witness_case1 f t m hm hB h1⟩
  · exact ⟨15, by decide, witness_case3 f t m hm hB h3⟩
  · exact ⟨14, by decide, witness_case5 f t m hm hB h5⟩
  · exact ⟨3, by decide, witness_case7 f t m hm hB h7⟩
  · exact ⟨2, by decide, witness_case9 f t m hm hB h9⟩
  · exact ⟨15, by decide, witness_case11 f t m hm hB h11⟩
  · exact ⟨14, by decide, witness_case13 f t m hm hB h13⟩
  · exact ⟨3, by decide, witness_case15 f t m hm hB h15⟩


theorem period_bound_of_oddB_upper (f : Nat → Nat) (p i l : Nat)
    (hp : p ≠ 0) (hi : 1 ≤ i) (hB : ∀ u, Bset f (nu2 p) u ↔ u % 2 = 1)
    (hP : PeriodAt f p i l) :
    l ≤ p + 3 * 2^nu2 p - 1 := by
  let m := p / 2^nu2 p
  have hm : m % 2 = 1 := odd_part p hp
  have hgap : ∀ y, 1 ≤ y → ∃ z, y ≤ z ∧ z < y + 3 ∧ Mset f (nu2 p) m z := by
    intro y hy
    rcases gap_le_three_of_oddB f (nu2 p) m hm hB y hy with h | h | h
    · exact ⟨y, by omega, by omega, h⟩
    · exact ⟨y+1, by omega, by omega, h⟩
    · exact ⟨y+2, by omega, by omega, h⟩
  have h := period_bound_of_gap f p i l (nu2 p) m 3 hp hm rfl rfl hi hP hgap
  rwa [Nat.mul_comm] at h

theorem period_exists_of_oddB_lower (f : Nat → Nat) (p : Nat)
    (hp : p ≠ 0) (hB : ∀ u, Bset f (nu2 p) u ↔ u % 2 = 1) :
    HasPeriodLen f p (p + 3 * 2^nu2 p - 1) := by
  let m := p / 2^nu2 p
  have hm : m % 2 = 1 := odd_part p hp
  rcases gap_three_witness f (nu2 p) m hm hB with ⟨y, hy1, hMy, hMy3, hno1, hno2⟩
  have hnone : ∀ z, y < z → z < y + 3 → ¬ Mset f (nu2 p) m z := by
    intro z hylo hyhi
    have hcases : z = y + 1 ∨ z = y + 2 := by omega
    rcases hcases with rfl | rfl
    · exact hno1
    · exact hno2
  have h := period_exists_of_witness f p (nu2 p) m 3 y hp hm rfl rfl (by decide)
    hy1 hMy hMy3 hnone
  rwa [Nat.mul_comm] at h

theorem theorem2 (f : Nat → Nat) (p : Nat)
    (hp : p ≠ 0) (hB : ∀ u, Bset f (nu2 p) u ↔ u % 2 = 1) :
    HasPeriodLen f p (p + 3 * 2^nu2 p - 1) ∧
      ∀ l, HasPeriodLen f p l → l ≤ p + 3 * 2^nu2 p - 1 := by
  refine ⟨period_exists_of_oddB_lower f p hp hB, ?_⟩
  intro l hl
  rcases hl with ⟨i, hi, hP⟩
  exact period_bound_of_oddB_upper f p i l hp hi hB hP


theorem theorem3_period (f : Nat → Nat) (p : Nat) (hp : p ≠ 0)
    (hB : ∀ u, ¬ Bset f (nu2 p) u) :
    ∀ j, 1 ≤ j → c f (j + 2^nu2 p) = c f j := by
  intro j hj
  exact nu2_period_two_pow f (nu2 p) j hj hB


theorem theorem1 (f : Nat → Nat) (p : Nat)
    (hp : p ≠ 0) (hB : ∀ u, 1 ≤ u → Bset f (nu2 p) u) :
    HasPeriodLen f p (p + 2^nu2 p - 1) ∧
      ∀ l, HasPeriodLen f p l → l ≤ p + 2^nu2 p - 1 := by
  constructor
  · rcases (hasPeriod_iff_bound_of_fullB f p (p + 2^nu2 p - 1) hp hB).mpr (Nat.le_refl _) with
      ⟨i, hi, hP⟩
    exact ⟨i, hi, hP⟩
  · intro l hl
    exact (hasPeriod_iff_bound_of_fullB f p l hp hB).mp hl


def f3 (s : Nat) : Nat := s % 3

theorem Bset_f3 (t u : Nat) : Bset f3 t u ↔ u % 3 ≠ 0 := by
  unfold Bset f3
  omega

theorem M3_even (t m y : Nat) (hm : m % 2 = 1) (hy0 : y ≠ 0) (hye : y % 2 = 0) :
    Mset f3 t m y ↔ nu2 y % 3 ≠ 0 := by
  rw [Mset_iff f3 t m y hy0 hm]
  constructor
  · rintro (⟨_, h⟩ | ⟨h1, _⟩)
    · exact (Bset_f3 t (nu2 y)).mp h
    · omega
  · intro h
    exact Or.inl ⟨hye, (Bset_f3 t (nu2 y)).mpr h⟩

theorem M3_odd (t m y : Nat) (hm : m % 2 = 1) (hy0 : y ≠ 0) (hyo : y % 2 = 1) :
    Mset f3 t m y ↔ nu2 (y + m) % 3 ≠ 0 := by
  rw [Mset_iff f3 t m y hy0 hm]
  constructor
  · rintro (⟨h0, _⟩ | ⟨_, h⟩)
    · omega
    · exact (Bset_f3 t (nu2 (y+m))).mp h
  · intro h
    exact Or.inr ⟨hyo, (Bset_f3 t (nu2 (y+m))).mpr h⟩


theorem nu2_ge_one_of_even (n : Nat) (hn : n ≠ 0) (h : n % 2 = 0) : 1 ≤ nu2 n := by
  have hn2 : n = 2 * (n / 2) := by omega
  have hhalf : n / 2 ≠ 0 := by omega
  have hnu : nu2 n = nu2 (n / 2) + 1 := by
    calc nu2 n = nu2 (2 * (n / 2)) := congrArg nu2 hn2
      _ = nu2 (n / 2) + 1 := nu2_two_mul _ hhalf
  omega

theorem eight_dvd_of_nu2_mod3_zero (y : Nat) (hy0 : y ≠ 0) (hy2 : y % 2 = 0)
    (h3 : nu2 y % 3 = 0) : 8 ∣ y := by
  have hge1 := nu2_ge_one_of_even y hy0 hy2
  have hge3 : 3 ≤ nu2 y := by omega
  have hdvd : 2^3 ∣ y := (nu2_dvd_iff 3 y hy0).mp hge3
  simpa using hdvd

theorem mod_of_eight_dvd (y : Nat) (h : 8 ∣ y) : y % 8 = 0 := Nat.dvd_iff_mod_eq_zero.mp h


theorem nu2_twelve : nu2 12 = 2 := by
  have h6 : (6:Nat) % 4 = 2 := by decide
  calc nu2 12 = nu2 (2 * 6) := by rw [show (12:Nat) = 2 * 6 from by decide]
    _ = nu2 6 + 1 := nu2_two_mul 6 (by decide)
    _ = 1 + 1 := by rw [nu2_eq_one_of_mod4 6 h6]
    _ = 2 := by decide

theorem nu2_fourteen : nu2 14 = 1 :=
  nu2_eq_one_of_mod4 14 (by decide)

theorem CE_witness_m1 : Mset f3 1 1 6 ∧ Mset f3 1 1 9 ∧
    ¬ Mset f3 1 1 7 ∧ ¬ Mset f3 1 1 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : nu2 (2^1 * 6) = 2 := by
      rw [show 2^1 * 6 = (12:Nat) from by decide]; exact nu2_twelve
    have h2 : nu2 (2^1 * 6 + 2^1 * 1) = 1 := by
      rw [show 2^1 * 6 + 2^1 * 1 = (14:Nat) from by decide]; exact nu2_fourteen
    unfold Mset c; rw [h1, h2]; decide
  · have h1 : nu2 (2^1 * 9) = 1 := by
      rw [show 2^1 * 9 = (18:Nat) from by decide]
      exact nu2_eq_one_of_mod4 18 (by decide)
    have h2 : nu2 (2^1 * 9 + 2^1 * 1) = 2 := by
      rw [show 2^1 * 9 + 2^1 * 1 = (20:Nat) from by decide]
      calc nu2 20 = nu2 (2 * 10) := by rw [show (20:Nat) = 2 * 10 from by decide]
        _ = nu2 10 + 1 := nu2_two_mul 10 (by decide)
        _ = 1 + 1 := by rw [nu2_eq_one_of_mod4 10 (by decide)]
    unfold Mset c; rw [h1, h2]; decide
  · intro hM
    have h1 : nu2 (2^1 * 7) = 1 := by
      rw [show 2^1 * 7 = (14:Nat) from by decide]; exact nu2_fourteen
    have h2 : nu2 (2^1 * 7 + 2^1 * 1) = 4 := by
      rw [show 2^1 * 7 + 2^1 * 1 = (16:Nat) from by decide]; exact nu2_16
    unfold Mset c at hM; rw [h1, h2] at hM; exact hM (by decide)
  · intro hM
    have h1 : nu2 (2^1 * 8) = 4 := by
      rw [show 2^1 * 8 = (16:Nat) from by decide]; exact nu2_16
    have h2 : nu2 (2^1 * 8 + 2^1 * 1) = 1 := by
      rw [show 2^1 * 8 + 2^1 * 1 = (18:Nat) from by decide]
      exact nu2_eq_one_of_mod4 18 (by decide)
    unfold Mset c at hM; rw [h1, h2] at hM; exact hM (by decide)


theorem nu2_ge_three_of_eight_dvd (n : Nat) (hn : n ≠ 0) (h : 8 ∣ n) : 3 ≤ nu2 n := by
  have hd : 2^3 ∣ n := by simpa using h
  exact (nu2_dvd_iff 3 n hn).mpr hd

theorem nu2_eq_two_of_mod8_two (n : Nat) (h : n % 8 = 2) : nu2 n = 1 := by
  exact nu2_eq_one_of_mod4 n (by omega)

theorem nu2_eq_two_of_mod8_six (n : Nat) (h : n % 8 = 6) : nu2 n = 1 := by
  exact nu2_eq_one_of_mod4 n (by omega)

theorem nu2_eq_two_mod8_four (n : Nat) (h : n % 8 = 4) : nu2 n = 2 :=
  nu2_eq_two_of_mod8 n h

theorem eight_dvd_of_even_nu2_mod3 (y : Nat) (hy : 1 ≤ y) (hye : y % 2 = 0)
    (h : nu2 y % 3 = 0) : 8 ∣ y := by
  have hne : y ≠ 0 := by omega
  have hge1 : 1 ≤ nu2 y := nu2_ge_one_of_even y hne hye
  have hge3 : 3 ≤ nu2 y := by omega
  have hd : 2^3 ∣ y := (nu2_dvd_iff 3 y hne).mp hge3
  simpa using hd

theorem nu2_shift_four_of_eight_dvd (y : Nat) (hy : 1 ≤ y) (h8 : 8 ∣ y) :
    nu2 (y + 4) = 2 := by
  have hm8 : (y + 4) % 8 = 12 % 8 := by omega
  have h4 : (y + 4) % 8 = 4 := by omega
  exact nu2_eq_two_of_mod8 _ h4

theorem nu2_shift_two_of_eight_dvd (y : Nat) (hy : 1 ≤ y) (h8 : 8 ∣ y) :
    nu2 (y + 2) = 1 := by
  have h4 : (y + 2) % 8 = 2 := by omega
  exact nu2_eq_one_of_mod4 _ (by omega)


theorem eight_dvd_of_nu2_ge_three (z : Nat) (hz : z ≠ 0) (h : 3 ≤ nu2 z) : 8 ∣ z := by
  have hd : 2^3 ∣ z := (nu2_dvd_iff 3 z hz).mp h
  simpa using hd

theorem nu2_eq_one_of_eight_dvd_add_two (z : Nat) (h8 : 8 ∣ z) : nu2 (z + 2) = 1 := by
  have hm : (z + 2) % 8 = 2 := by
    rcases h8 with ⟨q, hq⟩
    rw [hq]; omega
  exact nu2_eq_one_of_mod4 _ (by omega)

theorem nu2_eq_two_of_eight_dvd_add_four (z : Nat) (h8 : 8 ∣ z) : nu2 (z + 4) = 2 := by
  have hm : (z + 4) % 8 = 4 := by
    rcases h8 with ⟨q, hq⟩
    rw [hq]; omega
  exact nu2_eq_two_of_mod8 _ hm

theorem nu2_eq_one_of_eight_dvd_sub_two (z : Nat) (hz : 2 ≤ z) (h8 : 8 ∣ z) :
    nu2 (z - 2) = 1 := by
  rcases h8 with ⟨q, hq⟩
  have hq1 : 1 ≤ q := by
    by_cases hq0 : q = 0
    · rw [hq0] at hq; omega
    · omega
  have : z - 2 = 8 * (q - 1) + 6 := by omega
  rw [this]
  exact nu2_eq_one_of_mod4 _ (by omega)


theorem block_three_m1 (yd : Nat) (hd : 1 ≤ yd) :
    Mset f3 1 1 yd ∨ Mset f3 1 1 (yd+1) ∨ Mset f3 1 1 (yd+2) := by
  by_cases hye : yd % 2 = 0
  · have hne : yd ≠ 0 := by omega
    by_cases hB : nu2 yd % 3 ≠ 0
    · left
      exact (M3_even 1 1 yd (by decide) hne hye).mpr hB
    · have h3 : nu2 yd % 3 = 0 := by omega
      have h8 : 8 ∣ yd := eight_dvd_of_even_nu2_mod3 yd hd hye h3
      have hm8 : yd % 8 = 0 := mod_of_eight_dvd yd h8
      right; right
      have hnu : nu2 (yd + 2) = 1 := by
        have hmod : (yd + 2) % 4 = 2 := by omega
        exact nu2_eq_one_of_mod4 _ hmod
      exact (M3_even 1 1 (yd+2) (by decide) (by omega) (by omega)).mpr (by rw [hnu]; decide)
  · have hyo : yd % 2 = 1 := by omega
    have hne : yd ≠ 0 := by omega
    by_cases hB : nu2 (yd + 1) % 3 ≠ 0
    · left
      exact (M3_odd 1 1 yd (by decide) hne hyo).mpr (by simpa using hB)
    · have h3 : nu2 (yd + 1) % 3 = 0 := by omega
      have h8 : 8 ∣ (yd + 1) := eight_dvd_of_even_nu2_mod3 (yd+1) (by omega) (by omega) h3
      have hm8 : (yd + 1) % 8 = 0 := mod_of_eight_dvd _ h8
      right; right
      have hnu : nu2 (yd + 3) = 1 := by
        have hmod : (yd + 3) % 4 = 2 := by omega
        exact nu2_eq_one_of_mod4 _ hmod
      exact (M3_odd 1 1 (yd+2) (by decide) (by omega) (by omega)).mpr (by
        have : (yd + 2) + 1 = yd + 3 := by omega
        rw [this, hnu]; decide)


theorem block_two_m3 (yd : Nat) (hd : 1 ≤ yd) :
    Mset f3 1 3 yd ∨ Mset f3 1 3 (yd+1) := by
  by_cases hye : yd % 2 = 0
  · have hne : yd ≠ 0 := by omega
    by_cases hB : nu2 yd % 3 ≠ 0
    · left
      exact (M3_even 1 3 yd (by decide) hne hye).mpr hB
    · have h3 : nu2 yd % 3 = 0 := by omega
      have h8 : 8 ∣ yd := eight_dvd_of_even_nu2_mod3 yd hd hye h3
      right
      have hnu : nu2 (yd + 1 + 3) = 2 := by
        have hm8 : yd % 8 = 0 := mod_of_eight_dvd yd h8
        have hmod : (yd + 4) % 8 = 4 := by omega
        have : yd + 1 + 3 = yd + 4 := by omega
        rw [this]; exact nu2_eq_two_of_mod8 _ hmod
      exact (M3_odd 1 3 (yd+1) (by decide) (by omega) (by omega)).mpr (by
        rw [show yd + 1 + 3 = yd + 4 from by omega]
        rw [hnu]; decide)
  · have hyo : yd % 2 = 1 := by omega
    have hne : yd ≠ 0 := by omega
    by_cases hB : nu2 (yd + 3) % 3 ≠ 0
    · left
      exact (M3_odd 1 3 yd (by decide) hne hyo).mpr hB
    · have h3 : nu2 (yd + 3) % 3 = 0 := by omega
      have h8 : 8 ∣ (yd + 3) := eight_dvd_of_even_nu2_mod3 (yd+3) (by omega) (by omega) h3
      right
      have hnu : nu2 (yd + 1) % 3 ≠ 0 := by
        have hz : yd % 8 = 5 := by
          rcases h8 with ⟨q, hq⟩
          have : yd + 3 = 8 * q := hq
          omega
        have hmod : (yd + 1) % 4 = 2 := by omega
        have hn : nu2 (yd + 1) = 1 := nu2_eq_one_of_mod4 _ hmod
        rw [hn]; decide
      exact (M3_even 1 3 (yd+1) (by decide) (by omega) (by omega)).mpr hnu


theorem CE_upper_m1 (i l : Nat) (hi : 1 ≤ i) (hP : PeriodAt f3 2 i l) :
    l ≤ 7 := by
  have hm : (1:Nat) = 2 / 2^(nu2 2) := by rw [nu2_two]
  have h : l ≤ 2 + 2^(nu2 2) * 3 - 1 := by
    apply period_bound_of_gap f3 2 i l (nu2 2) 1 3 (by decide) (by decide) rfl hm hi hP
    intro y hy
    rw [nu2_two]
    rcases block_three_m1 y hy with h | h | h
    · exact ⟨y, by omega, by omega, h⟩
    · exact ⟨y+1, by omega, by omega, h⟩
    · exact ⟨y+2, by omega, by omega, h⟩
  rw [nu2_two] at h
  omega


theorem nu2_9 : nu2 9 = 0 := nu2_odd 9 (by decide)
theorem nu2_10 : nu2 10 = 1 := nu2_eq_one_of_mod4 10 (by decide)
theorem nu2_11 : nu2 11 = 0 := nu2_odd 11 (by decide)
theorem nu2_13 : nu2 13 = 0 := nu2_odd 13 (by decide)
theorem nu2_15 : nu2 15 = 0 := nu2_odd 15 (by decide)
theorem nu2_17 : nu2 17 = 0 := nu2_odd 17 (by decide)
theorem nu2_18 : nu2 18 = 1 := nu2_eq_one_of_mod4 18 (by decide)
theorem nu2_19 : nu2 19 = 0 := nu2_odd 19 (by decide)

theorem CE_lower_m1 : PeriodAt f3 2 13 7 := by
  intro k hk
  have hkc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hkc with rfl | rfl | rfl | rfl | rfl <;>
    simp only [c, f3, Nat.reduceAdd, nu2_13, nu2_fourteen, nu2_15, nu2_16, nu2_17, nu2_18, nu2_19] <;> decide


theorem CE_upper_m3 (i l : Nat) (hi : 1 ≤ i) (hP : PeriodAt f3 6 i l) : l ≤ 9 := by
  have hm : (3:Nat) = 6 / 2^(nu2 6) := by rw [nu2_six]
  have h : l ≤ 6 + 2^(nu2 6) * 2 - 1 := by
    apply period_bound_of_gap f3 6 i l (nu2 6) 3 2 (by decide) (by decide) rfl hm hi hP
    intro y hy
    have hb : ∀ z, Mset f3 (nu2 6) 3 z ↔ Mset f3 1 3 z := by
      intro z; rw [nu2_six]
    rcases block_two_m3 y hy with h | h
    · exact ⟨y, by omega, by omega, (hb y).mpr h⟩
    · exact ⟨y+1, by omega, by omega, (hb (y+1)).mpr h⟩
  rw [nu2_six] at h
  omega


theorem nu2_20 : nu2 20 = 2 := by
  have : (20:Nat) % 8 = 4 := by decide
  exact nu2_eq_two_of_mod8 20 this
theorem nu2_21 : nu2 21 = 0 := nu2_odd 21 (by decide)
theorem nu2_22 : nu2 22 = 1 := nu2_eq_one_of_mod4 22 (by decide)
theorem nu2_23 : nu2 23 = 0 := nu2_odd 23 (by decide)
theorem nu2_24 : nu2 24 = 3 := by
  have : (24:Nat) = 8 * 3 := by decide
  have : (24:Nat) = 2 * 12 := by decide
  calc nu2 24 = nu2 12 + 1 := by
        rw [show (24:Nat) = 2 * 12 from by decide, nu2_two_mul 12 (by decide)]
    _ = 2 + 1 := by rw [nu2_twelve]
theorem nu2_26 : nu2 26 = 1 := nu2_eq_one_of_mod4 26 (by decide)

theorem CE_lower_m3 : PeriodAt f3 6 9 9 := by
  intro k hk
  have hkc : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hkc with rfl | rfl | rfl <;>
    simp only [c, f3, Nat.reduceAdd, nu2_9, nu2_10, nu2_11, nu2_twelve, nu2_13, nu2_fourteen,
      nu2_15, nu2_16, nu2_17, nu2_18, nu2_19, nu2_20, nu2_21] <;> decide


theorem CE_L2_eq_7 :
    (∃ i, 1 ≤ i ∧ PeriodAt f3 2 i 7) ∧
    (∀ l, (∃ i, 1 ≤ i ∧ PeriodAt f3 2 i l) → l ≤ 7) := by
  constructor
  · exact ⟨13, by decide, CE_lower_m1⟩
  · intro l hl
    rcases hl with ⟨i, hi, hP⟩
    exact CE_upper_m1 i l hi hP

theorem CE_L6_eq_9 :
    (∃ i, 1 ≤ i ∧ PeriodAt f3 6 i 9) ∧
    (∀ l, (∃ i, 1 ≤ i ∧ PeriodAt f3 6 i l) → l ≤ 9) := by
  constructor
  · exact ⟨9, by decide, CE_lower_m3⟩
  · intro l hl
    rcases hl with ⟨i, hi, hP⟩
    exact CE_upper_m3 i l hi hP

theorem CE_no_uniform_g :
    ¬ ∃ g : Nat → Nat, g 1 = 5 ∧ g 1 = 3 := by
  rintro ⟨g, h1, h2⟩
  omega

end P94
