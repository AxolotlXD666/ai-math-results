module

public import Problems.P94

@[expose] public section

namespace P95

def zimin : Nat → List Nat
  | 0 => []
  | k+1 => zimin k ++ ((k+1) :: zimin k)

theorem zimin_length : ∀ k, (zimin k).length = 2^k - 1
  | 0 => by simp [zimin]
  | k+1 => by
      rw [zimin, List.length_append, List.length_cons, zimin_length k]
      have hp : 2^(k+1) = 2^k + 2^k := by rw [Nat.pow_succ]; omega
      have hk : 1 ≤ 2^k := Nat.pow_pos (by decide)
      omega

theorem zimin_left_lt (k i : Nat) (h : i < (zimin k).length) :
    i < (zimin k ++ ((k+1) :: zimin k)).length := by
  rw [List.length_append, List.length_cons]
  omega

theorem nu2_lt_pow (k r : Nat) (hr0 : 0 < r) (hr : r < 2^k) : P94.nu2 r < k := by
  by_cases h : k ≤ P94.nu2 r
  · have hd := (P94.nu2_dvd_iff k r (by omega)).mp h
    rcases hd with ⟨q, hq⟩
    have hq0 : q ≠ 0 := by
      intro hz; subst q; simp at hq; omega
    have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
    have hm : 2^k * 1 ≤ 2^k * q := Nat.mul_le_mul_left (2^k) hq1
    rw [Nat.mul_one] at hm
    have hq' : 2^k * q = r := hq.symm
    exact False.elim (Nat.not_le_of_gt hr (hq' ▸ hm))
  · exact Nat.lt_of_not_ge h

theorem nu2_add_pow (k r : Nat) (hr0 : 0 < r) (hr : r < 2^k) :
    P94.nu2 (2^k + r) = P94.nu2 r := by
  have hk0 : 2^k ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by decide : 0 < 2))
  have hlt := nu2_lt_pow k r hr0 hr
  rcases P94.nu2_add_trichotomy (2^k) r hk0 (by omega) with h | h | h
  · have hp : P94.nu2 (2^k) < P94.nu2 r := h.1
    have hknu : P94.nu2 (2^k) = k := P94.nu2_pow_two k
    rw [hknu] at hp
    omega
  · exact h.2
  · have hp : P94.nu2 (2^k) = P94.nu2 r := h.1
    have hknu : P94.nu2 (2^k) = k := P94.nu2_pow_two k
    rw [hknu] at hp
    omega

theorem zimin_getElem? (k i : Nat) (hi : i < (zimin k).length) :
    (zimin k)[i]? = some (1 + P94.nu2 (i+1)) := by
  induction k generalizing i with
  | zero => simp [zimin] at hi
  | succ k ih =>
    have hlen : (zimin k).length = 2^k - 1 := zimin_length k
    rw [zimin]
    by_cases hlt : i < (zimin k).length
    · have hlt' := zimin_left_lt k i hlt
      rw [List.getElem?_append_left (l₁ := zimin k) (l₂ := (k+1) :: zimin k) hlt]
      exact ih i hlt
    · have hge : (zimin k).length ≤ i := Nat.le_of_not_lt hlt
      by_cases hmid : i = (zimin k).length
      · subst i
        have hget : (zimin k ++ ((k+1) :: zimin k))[(zimin k).length]? = some (k+1) := by
          rw [List.getElem?_append_right (by simp)]
          rw [Nat.sub_self]
          simp
        rw [hget]
        rw [hlen]
        have hp : 2^k - 1 + 1 = 2^k := by rw [Nat.sub_add_cancel (Nat.two_pow_pos k)]
        rw [hp, P94.nu2_pow_two k]
        congr 1
        omega
      · have hgt : (zimin k).length < i := Nat.lt_of_le_of_ne hge (Ne.symm hmid)
        have hge2 : (zimin k).length ≤ i := Nat.le_of_lt hgt
        rw [List.getElem?_append_right (l₁ := zimin k) (l₂ := (k+1) :: zimin k) hge2]
        have hltc : i - (zimin k).length < ((k+1) :: zimin k).length := by
          rw [List.length_cons]
          have hi' : i < (zimin (k+1)).length := hi
          rw [zimin, List.length_append, List.length_cons] at hi'
          omega
        obtain ⟨r, hr⟩ : ∃ r, i - (zimin k).length = r + 1 := by
          exact ⟨i - (zimin k).length - 1, by omega⟩
        rw [hr, List.getElem?_cons_succ]
        have hsub : r < (zimin k).length := by
          rw [hr, List.length_cons] at hltc
          omega
        rw [ih r hsub]
        congr 1
        have hiadd : i + 1 = 2^k + (r + 1) := by
          have hi' : i < (zimin (k+1)).length := hi
          rw [zimin, List.length_append, List.length_cons, hlen] at hi'
          omega
        rw [hiadd]
        have hrpos : 0 < r + 1 := by omega
        have hrlt : r + 1 < 2^k := by
          have hi' : i < (zimin (k+1)).length := hi
          rw [zimin, List.length_append, List.length_cons, hlen] at hi'
          omega
        rw [nu2_add_pow k (r+1) hrpos hrlt]


def entry (j : Nat) : Nat := 1 + P94.nu2 j

theorem entry_odd (j : Nat) (h : j % 2 = 1) : entry j = 1 := by
  unfold entry; rw [P94.nu2_odd j h]

theorem nu2_pos_of_even (j : Nat) (hj : j ≠ 0) (h : j % 2 = 0) : 0 < P94.nu2 j := by
  unfold P94.nu2; simp only [if_neg hj, if_pos h]; omega

theorem entry_even_ne_one (j : Nat) (hj : j ≠ 0) (h : j % 2 = 0) : entry j ≠ 1 := by
  unfold entry; have := nu2_pos_of_even j hj h; omega

theorem entry_eq_one_iff (j : Nat) (hj : 1 ≤ j) : entry j = 1 ↔ j % 2 = 1 := by
  constructor
  · intro h
    by_cases ho : j % 2 = 1
    · exact ho
    · exact False.elim (entry_even_ne_one j (by omega) (by omega) h)
  · intro h; exact entry_odd j h

theorem entry_nonone_iff (j : Nat) (hj : 1 ≤ j) : entry j ≠ 1 ↔ j % 2 = 0 := by
  have h := entry_eq_one_iff j hj
  constructor
  · intro hne
    by_cases ho : j % 2 = 1
    · exact False.elim (hne (h.mpr ho))
    · omega
  · intro he h1; exact absurd (h.mp h1) (by omega)

theorem entry_adj_alt (j : Nat) (hj : 1 ≤ j) :
    (entry j = 1 ∧ entry (j+1) ≠ 1) ∨ (entry j ≠ 1 ∧ entry (j+1) = 1) := by
  by_cases h : j % 2 = 1
  · left; exact ⟨entry_odd j h, entry_even_ne_one (j+1) (by omega) (by omega)⟩
  · right
    have he : j % 2 = 0 := by omega
    exact ⟨entry_even_ne_one j (by omega) he, entry_odd (j+1) (by omega)⟩

theorem nu2_consec_ne (m : Nat) (hm : 1 ≤ m) : P94.nu2 m ≠ P94.nu2 (m+1) := by
  by_cases h : m % 2 = 0
  · have hpos := nu2_pos_of_even m (by omega) h
    have hz := P94.nu2_odd (m+1) (by omega)
    omega
  · have hz := P94.nu2_odd m (by omega)
    have hpos := nu2_pos_of_even (m+1) (by omega) (by omega)
    omega

theorem nu2_even_succ_ne (m : Nat) (hm : 1 ≤ m) : P94.nu2 (2*m) ≠ P94.nu2 (2*(m+1)) := by
  have h1 : P94.nu2 (2*m) = P94.nu2 m + 1 := P94.nu2_two_mul m (by omega)
  have h2 : P94.nu2 (2*(m+1)) = P94.nu2 (m+1) + 1 := P94.nu2_two_mul (m+1) (by omega)
  rw [h1, h2]; have := nu2_consec_ne m hm; omega

theorem entry_dist2_even (m : Nat) (hm : 1 ≤ m) : entry (2*m) ≠ entry (2*(m+1)) := by
  unfold entry; have := nu2_even_succ_ne m hm; omega

theorem entry_dist2_ne (j : Nat) (hj : 1 ≤ j) (he : j % 2 = 0) :
    entry j ≠ entry (j+2) := by
  have hm : 1 ≤ j/2 := by omega
  have hje : j = 2*(j/2) := by omega
  have hj2 : j+2 = 2*((j/2)+1) := by omega
  have h := entry_dist2_even (j/2) hm
  rw [← hje, ← hj2] at h
  exact h

def APAt (τ : Nat → Nat) (i l : Nat) : Prop :=
  (∀ t, t < l → τ (entry (i+t)) ≠ entry (i+t)) ∧
  (∀ t, t < l → entry (i+t) = τ (entry (i+l-1-t)))

theorem APAt_even (τ : Nat → Nat) (i l : Nat) (hl : 1 ≤ l)
    (h : APAt τ i l) : l % 2 = 0 := by
  by_cases he : l % 2 = 0
  · exact he
  · have ho : l % 2 = 1 := by omega
    let t := l/2
    have ht : t < l := by omega
    have href := h.2 t ht
    have hidx : i + l - 1 - t = i + t := by omega
    rw [hidx] at href
    exact False.elim (h.1 t ht href.symm)

theorem APAt_nonone (τ : Nat → Nat) (i l t : Nat) (hi : 1 ≤ i) (hl : 1 ≤ l) (ht : t < l)
    (he : l % 2 = 0) (h : APAt τ i l) (hne : entry (i+t) ≠ 1) :
    entry (i+t) = τ 1 := by
  have href := h.2 t ht
  have hp : 1 ≤ i+t := by omega
  have hpm : (i+t) % 2 = 0 := (entry_nonone_iff _ hp).mp hne
  have hsum : (i+l-1-t) + (i+t) = 2*i + l - 1 := by omega
  have hqodd : (i+l-1-t) % 2 = 1 := by omega
  have hqpos : 1 ≤ i+l-1-t := by omega
  have hmirror : entry (i+l-1-t) = 1 := (entry_eq_one_iff _ hqpos).mpr hqodd
  rw [hmirror] at href
  exact href

theorem APAt_len_le_two (τ : Nat → Nat) (i l : Nat) (hi : 1 ≤ i) (hl : 1 ≤ l)
    (h : APAt τ i l) : l ≤ 2 := by
  have he := APAt_even τ i l hl h
  by_cases hsmall : l ≤ 2
  · exact hsmall
  · have hbig : 4 ≤ l := by omega
    have hpar : i % 2 = 0 ∨ i % 2 = 1 := by omega
    rcases hpar with hp | hp
    · have hn0 : entry i ≠ 1 := (entry_nonone_iff _ (by omega)).mpr hp
      have he2 : (i+2) % 2 = 0 := by omega
      have hn2 : entry (i+2) ≠ 1 := (entry_nonone_iff _ (by omega)).mpr he2
      have h0 := APAt_nonone τ i l 0 hi hl (by omega) he h hn0
      have h2 := APAt_nonone τ i l 2 hi hl (by omega) he h hn2
      have hdist := entry_dist2_ne i (by omega) hp
      exact False.elim (hdist (h0.trans h2.symm))
    · have h1 : (i+1) % 2 = 0 := by omega
      have h3 : (i+3) % 2 = 0 := by omega
      have hn1 : entry (i+1) ≠ 1 := (entry_nonone_iff _ (by omega)).mpr h1
      have hn3 : entry (i+3) ≠ 1 := (entry_nonone_iff _ (by omega)).mpr h3
      have h1a := APAt_nonone τ i l 1 hi hl (by omega) he h hn1
      have h3a := APAt_nonone τ i l 3 hi hl (by omega) he h hn3
      have hdist := entry_dist2_ne (i+1) (by omega) h1
      exact False.elim (hdist (h1a.trans h3a.symm))

theorem APAt_two_iff (τ : Nat → Nat) (i : Nat) (hi : 1 ≤ i)
    (hτ : ∀ x, τ (τ x) = x) :
    APAt τ i 2 ↔
      (τ (entry i) ≠ entry i ∧ τ (entry (i+1)) ≠ entry (i+1) ∧
       entry i = τ (entry (i+1))) := by
  constructor
  · intro h
    refine ⟨h.1 0 (by decide), h.1 1 (by decide), ?_⟩
    have h0 := h.2 0 (by decide)
    have h1 : i + 2 - 1 - 0 = i + 1 := by omega
    rw [h1] at h0
    exact h0
  · rintro ⟨ha, hb, hab⟩
    constructor
    · intro t ht
      have ht2 : t = 0 ∨ t = 1 := by omega
      rcases ht2 with rfl | rfl
      · exact ha
      · exact hb
    · intro t ht
      have ht2 : t = 0 ∨ t = 1 := by omega
      rcases ht2 with rfl | rfl
      · have h1 : i + 2 - 1 - 0 = i + 1 := by omega
        rw [h1]
        exact hab
      · have h1 : i + 2 - 1 - 1 = i := by omega
        simp only [Nat.add_one]
        rw [h1, hab, hτ (entry (i+1))]

theorem APAt_classify (τ : Nat → Nat) (i l : Nat) (hi : 1 ≤ i) (hl : 1 ≤ l)
    (hτ : ∀ x, τ (τ x) = x) (h : APAt τ i l) :
    l = 2 ∧ ((entry i = 1 ∧ entry (i+1) = τ 1) ∨
             (entry i = τ 1 ∧ entry (i+1) = 1)) := by
  have he := APAt_even τ i l hl h
  have hle := APAt_len_le_two τ i l hi hl h
  have hne1 : l ≠ 1 := by
    intro h1; subst l
    have h0 := h.2 0 (by decide); simp at h0
    exact h.1 0 (by decide) h0.symm
  have h2 : l = 2 := by omega
  refine ⟨h2, ?_⟩
  subst l
  have htw := (APAt_two_iff τ i hi hτ).mp h
  by_cases hA : entry i = 1
  · left
    have hodd : i % 2 = 1 := (entry_eq_one_iff i hi).mp hA
    have hB : entry (i+1) = τ 1 := by
      have hn : (i+1) % 2 = 0 := by omega
      have hne : entry (i+1) ≠ 1 := (entry_nonone_iff _ (by omega)).mpr hn
      have := APAt_nonone τ i 2 1 hi (by omega) (by decide) (by omega) h hne
      exact this
    exact ⟨hA, hB⟩
  · right
    have heven : i % 2 = 0 := by
      by_cases ho : i % 2 = 1
      · exact False.elim (hA ((entry_eq_one_iff i hi).mpr ho))
      · omega
    have hodd : (i+1) % 2 = 1 := by omega
    have hB : entry (i+1) = 1 := (entry_eq_one_iff (i+1) (by omega)).mpr hodd
    have hAeq : entry i = τ 1 := by
      have hn : entry i ≠ 1 := hA
      exact APAt_nonone τ i 2 0 hi (by omega) (by decide) (by omega) h hn
    exact ⟨hAeq, hB⟩

theorem APAt_len_two_get (τ : Nat → Nat) (i : Nat)
    (h : APAt τ i 2) :
    τ (entry i) ≠ entry i ∧ τ (entry (i+1)) ≠ entry (i+1) ∧
      entry i = τ (entry (i+1)) := by
  refine ⟨h.1 0 (by decide), h.1 1 (by decide), ?_⟩
  have h0 := h.2 0 (by decide)
  have h1 : i + 2 - 1 - 0 = i + 1 := by omega
  rwa [h1] at h0

theorem APAt_two_of_disj (τ : Nat → Nat) (i : Nat) (hτ : ∀ x, τ (τ x) = x)
    (h : (entry i = 1 ∧ entry (i+1) = τ 1) ∨
         (entry i = τ 1 ∧ entry (i+1) = 1))
    (hτ1 : τ 1 ≠ 1) : APAt τ i 2 := by
  rcases h with h | h
  · constructor
    · intro t ht
      have ht2 : t = 0 ∨ t = 1 := by omega
      rcases ht2 with rfl | rfl
      · simpa [h.1] using hτ1
      · simp only [Nat.add_one]
        rw [h.2]
        simp only [hτ 1]
        exact Ne.symm hτ1
    · intro t ht
      have ht2 : t = 0 ∨ t = 1 := by omega
      rcases ht2 with rfl | rfl
      · simp only [Nat.add_zero]
        have hidx : i + 2 - 1 - 0 = i + 1 := by omega
        rw [hidx, h.1, h.2, hτ 1]
      · simp only [Nat.add_one]
        have hidx : i + 2 - 1 - 1 = i := by omega
        rw [hidx, h.1, h.2]
  · constructor
    · intro t ht
      have ht2 : t = 0 ∨ t = 1 := by omega
      rcases ht2 with rfl | rfl
      · simp only [Nat.add_zero]
        rw [h.1, hτ 1]
        exact Ne.symm hτ1
      · simp only [Nat.add_one]
        rw [h.2]
        exact hτ1
    · intro t ht
      have ht2 : t = 0 ∨ t = 1 := by omega
      rcases ht2 with rfl | rfl
      · simp only [Nat.add_zero]
        have hidx : i + 2 - 1 - 0 = i + 1 := by omega
        rw [hidx, h.1, h.2]
      · simp only [Nat.add_one]
        have hidx : i + 2 - 1 - 1 = i := by omega
        rw [hidx, h.1, h.2, hτ 1]

theorem pow_two_identity (e : Nat) (he : 1 ≤ e) : 2^e = 2 * 2^(e-1) := by
  have h : (e - 1) + 1 = e := Nat.sub_add_cancel he
  calc 2^e = 2^((e - 1) + 1) := by rw [h]
    _ = 2 * 2^(e - 1) := by rw [Nat.pow_succ, Nat.mul_comm]

theorem entry_pow (e : Nat) : entry (2^e) = e + 1 := by
  unfold entry
  rw [P94.nu2_pow_two]
  omega

theorem main_one (τ : Nat → Nat) (k : Nat) (hk : 2 ≤ k)
    (hτ : ∀ x, τ (τ x) = x) (hfix : τ 1 = 1) :
    ∀ i l, 1 ≤ i → 1 ≤ l → i + l - 1 ≤ 2^k - 1 → ¬ APAt τ i l := by
  intro i l hi hl hbound h
  have hc := APAt_classify τ i l hi hl hτ h
  have hpar := (APAt_two_iff τ i hi hτ).mp (by simpa [hc.1] using h)
  rcases hc.2 with hr | hr
  · have hne := hpar.1
    rw [hr.1, hfix] at hne
    exact hne rfl
  · have hne := hpar.2.1
    rw [hr.2, hfix] at hne
    exact hne rfl

theorem main_two (τ : Nat → Nat) (k : Nat) (hk : 2 ≤ k)
    (hτ : ∀ x, τ (τ x) = x) (hbk : ∀ x, x ≤ k → τ x ≤ k)
    (hbp : ∀ x, 1 ≤ x → x ≤ k → 1 ≤ τ x) (hfix : τ 1 ≠ 1) :
    let j := 2^(τ 1 - 1)
    APAt τ (j - 1) 2 ∧ APAt τ j 2 ∧
    (∀ i l, 1 ≤ i → 1 ≤ l → i + l - 1 ≤ 2^k - 1 → APAt τ i l →
      l = 2 ∧ ((entry i = 1 ∧ entry (i+1) = τ 1) ∨
               (entry i = τ 1 ∧ entry (i+1) = 1))) := by
  have hb2 : 2 ≤ τ 1 := by
    have hk1 : 1 ≤ k := by omega
    have hlow : 1 ≤ τ 1 := hbp 1 (by omega) hk1
    omega
  have hle : τ 1 ≤ k := hbk 1 (by omega)
  let e := τ 1 - 1
  have he1 : 1 ≤ e := by omega
  have hek : e < k := by omega
  let j := 2^e
  let m := 2^(e-1)
  have hj : j = 2 * m := pow_two_identity e he1
  have hpowk : 2^k = 2 * 2^(k-1) := pow_two_identity k (by omega)
  have hmlt : m < 2^(k-1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hjfit : j + 1 ≤ 2^k - 1 := by omega
  have hJ : entry j = τ 1 := by
    rw [show entry j = e + 1 from entry_pow e]
    omega
  have hjpar : j % 2 = 0 := by
    rw [show j = 2^e from rfl]
    have hp := pow_two_identity e he1
    rw [hp]
    omega
  have hjpos : 2 ≤ j := by
    have hp := pow_two_identity e he1
    have hm : 1 ≤ m := Nat.one_le_two_pow
    omega
  have hL : entry (j - 1) = 1 := by
    apply entry_odd
    have : (j - 1) % 2 = 1 := by omega
    exact this
  have hR : entry (j + 1) = 1 := by
    apply entry_odd
    have : (j + 1) % 2 = 1 := by omega
    exact this
  have hleft : APAt τ (j - 1) 2 := by
    apply APAt_two_of_disj τ (j - 1) hτ
    · left
      refine ⟨hL, ?_⟩
      have hj1 : j - 1 + 1 = j := Nat.sub_add_cancel (by have := hjpos; omega)
      rw [hj1, hJ]
    · exact hfix
  have hright : APAt τ j 2 := by
    apply APAt_two_of_disj τ j hτ
    · right
      exact ⟨hJ, hR⟩
    · exact hfix
  refine ⟨hleft, hright, ?_⟩
  intro i l hi hl hbound h
  exact APAt_classify τ i l hi hl hτ h

theorem main_classification (τ : Nat → Nat) (k : Nat) (hk : 2 ≤ k)
    (hτ : ∀ x, τ (τ x) = x) (hbk : ∀ x, x ≤ k → τ x ≤ k)
    (hbp : ∀ x, 1 ≤ x → x ≤ k → 1 ≤ τ x) :
    (τ 1 = 1 ∧ ∀ i l, 1 ≤ i → 1 ≤ l → i + l - 1 ≤ 2^k - 1 → ¬ APAt τ i l) ∨
    (τ 1 ≠ 1 ∧ let j := 2^(τ 1 - 1)
      APAt τ (j - 1) 2 ∧ APAt τ j 2 ∧
      (∀ i l, 1 ≤ i → 1 ≤ l → i + l - 1 ≤ 2^k - 1 → APAt τ i l →
        l = 2 ∧ ((entry i = 1 ∧ entry (i+1) = τ 1) ∨
                 (entry i = τ 1 ∧ entry (i+1) = 1)))) := by
  by_cases hfix : τ 1 = 1
  · exact Or.inl ⟨hfix, main_one τ k hk hτ hfix⟩
  · exact Or.inr ⟨hfix, main_two τ k hk hτ hbk hbp hfix⟩

def tauAB (x : Nat) : Nat :=
  if x = 1 then 2 else if x = 2 then 1 else x

theorem tauAB_invol : ∀ x, tauAB (tauAB x) = x := by
  intro x
  unfold tauAB
  by_cases h1 : x = 1 <;> by_cases h2 : x = 2
  · omega
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

theorem tauAB_upper : ∀ x, x ≤ 2 → tauAB x ≤ 2 := by
  intro x hx
  have hx' : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  rcases hx' with rfl | rfl | rfl <;> decide

theorem tauAB_lower : ∀ x, 1 ≤ x → x ≤ 2 → 1 ≤ tauAB x := by
  intro x h1 h2
  have hx' : x = 1 ∨ x = 2 := by omega
  rcases hx' with rfl | rfl <;> decide

theorem corollary_ab (i l : Nat) (hi : 1 ≤ i) (hl : 1 ≤ l)
    (hb : i + l - 1 ≤ 2^2 - 1) (h : APAt tauAB i l) :
    l = 2 ∧ ((entry i = 1 ∧ entry (i+1) = 2) ∨
             (entry i = 2 ∧ entry (i+1) = 1)) := by
  have hm := main_classification tauAB 2 (by decide) tauAB_invol tauAB_upper tauAB_lower
  rcases hm with hfix | hfix
  · have h1 : ¬ tauAB 1 = 1 := by decide
    exact (h1 hfix.1).elim
  · exact hfix.2.2.2 i l hi hl hb h

theorem corollary_ab_exists :
    (∃ j, j = 2^(2 - 1) ∧ APAt tauAB (j - 1) 2 ∧ APAt tauAB j 2) := by
  have hm := main_classification tauAB 2 (by decide) tauAB_invol tauAB_upper tauAB_lower
  rcases hm with hfix | hfix
  · have h1 : ¬ tauAB 1 = 1 := by decide
    exact (h1 hfix.1).elim
  · rcases hfix with ⟨_, hdata⟩
    dsimp at hdata
    have hJ1 : tauAB 1 = 2 := by decide
    have hpow : 2 ^ (tauAB 1 - 1) = 2 ^ (2 - 1) := by rw [hJ1]
    refine ⟨2^(tauAB 1 - 1), hpow, hdata.1, hdata.2.1⟩

def FactorAt (i l : Nat) : List Nat :=
  (List.range l).map (fun t => entry (i+t))

theorem FactorAt_get? (i l t : Nat) (ht : t < l) :
    (FactorAt i l)[t]? = some (entry (i+t)) := by
  unfold FactorAt
  rw [List.getElem?_map]
  rw [show (List.range l)[t]? = some t from List.getElem?_range ht]
  simp

theorem FactorAt_length (i l : Nat) : (FactorAt i l).length = l := by
  simp [FactorAt]

def AntiPalList (τ : Nat → Nat) (u : List Nat) : Prop :=
  (∀ x, x ∈ u → τ x ≠ x) ∧
  ∀ t, t < u.length → ∃ a b,
    u[t]? = some a ∧ u[u.length - 1 - t]? = some b ∧ a = τ b

def Occurs (k : Nat) (u : List Nat) : Prop :=
  ∃ i l, 1 ≤ i ∧ 1 ≤ l ∧ i + l - 1 ≤ 2^k - 1 ∧ u = FactorAt i l

theorem idx_shift (i l t : Nat) (ht : t < l) : i + (l - 1 - t) = i + l - 1 - t := by omega

theorem AntiPalList_factorAt_iff (τ : Nat → Nat) (i l : Nat) :
    AntiPalList τ (FactorAt i l) ↔ APAt τ i l := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro t ht
      have hm := h.1 (entry (i+t)) (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)
      exact hm
    · intro t ht
      have hp := h.2 t (by simpa [FactorAt_length] using ht)
      rcases hp with ⟨a, b, ha, hb, hab⟩
      rw [FactorAt_get? i l t ht] at ha
      rw [FactorAt_length] at hb
      rw [FactorAt_get? i l (l-1-t) (by omega)] at hb
      obtain rfl := Option.some.inj ha
      obtain rfl := Option.some.inj hb
      rw [idx_shift i l t ht] at hab
      exact hab
  · intro h
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
      exact h.1 t (List.mem_range.mp ht)
    · intro t ht
      have htlt : t < l := by simpa [FactorAt_length] using ht
      refine ⟨entry (i+t), entry (i+l-1-t), FactorAt_get? i l t htlt, ?_, h.2 t htlt⟩
      rw [FactorAt_length]
      rw [← idx_shift i l t htlt]
      exact FactorAt_get? i l (l-1-t) (by omega)

theorem List_eq_pair (u : List Nat) (h : u.length = 2) (a b : Nat)
    (ha : u[0]? = some a) (hb : u[1]? = some b) : u = [a, b] := by
  cases u with
  | nil => simp at h
  | cons x xs =>
    cases xs with
    | nil => simp at h
    | cons y ys =>
      cases ys with
      | nil =>
        simp only [List.getElem?_cons_zero] at ha hb
        obtain rfl := Option.some.inj ha
        obtain rfl := Option.some.inj hb
        rfl
      | cons z zs => simp at h

theorem FactorAt_two (i : Nat) (a b : Nat) (hi1 : entry i = a) (hi2 : entry (i+1) = b) :
    FactorAt i 2 = [a, b] := by
  apply List_eq_pair
  · simp [FactorAt_length]
  · simp [FactorAt_get?, hi1]
  · simp [FactorAt_get?, hi2]

theorem pow_two_fit' (k : Nat) (hk : 2 ≤ k) : 2^(k-1) + 1 ≤ 2^k - 1 := by
  have hk1 : 1 ≤ k := by omega
  have hsub : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
  have h2 : 2^k = 2 * 2^(k-1) := by
    calc 2^k = 2^((k-1)+1) := by rw [hsub]
      _ = 2 * 2^(k-1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have hk2 : 1 ≤ k - 1 := by omega
  have hsub2 : (k - 2) + 1 = k - 1 := Nat.sub_add_cancel hk2
  have hpow : 2^(k-1) = 2 * 2^(k-2) := by
    calc 2^(k-1) = 2^((k-2)+1) := by rw [hsub2]
      _ = 2 * 2^(k-2) := by rw [Nat.pow_succ, Nat.mul_comm]
  have h1 : 2 ≤ 2^(k-1) := by
    rw [hpow]
    have hp : 1 ≤ 2^(k-2) := Nat.one_le_two_pow
    omega
  omega

theorem main_set (τ : Nat → Nat) (k : Nat) (hk : 2 ≤ k)
    (hτ : ∀ x, τ (τ x) = x) (hbk : ∀ x, x ≤ k → τ x ≤ k)
    (hbp : ∀ x, 1 ≤ x → x ≤ k → 1 ≤ τ x) :
    (τ 1 = 1 ∧ ∀ u, ¬ (Occurs k u ∧ AntiPalList τ u)) ∨
    (τ 1 ≠ 1 ∧ ∀ u, Occurs k u ∧ AntiPalList τ u ↔ u = [1, τ 1] ∨ u = [τ 1, 1]) := by
  have hm := main_classification τ k hk hτ hbk hbp
  rcases hm with hfix | hfix
  · left
    refine ⟨hfix.1, ?_⟩
    rintro u ⟨⟨i, l, hi, hl, hb, rfl⟩, hap⟩
    exact hfix.2 i l hi hl hb ((AntiPalList_factorAt_iff τ i l).mp hap)
  · right
    rcases hfix with ⟨hneq, hdata⟩
    dsimp only at hdata
    let j := 2^(τ 1 - 1)
    have hleft := hdata.1
    have hright := hdata.2.1
    have hclass := hdata.2.2
    have hb : 2 ≤ τ 1 := by
      have hk1 : 1 ≤ k := by omega
      have hlow := hbp 1 (by omega) hk1
      omega
    have hτk : τ 1 ≤ k := hbk 1 (by omega)
    have hjle : j ≤ 2^(k-1) := by
      dsimp [j]
      apply Nat.pow_le_pow_right (by decide)
      omega
    have hjfit : j + 1 ≤ 2^k - 1 := Nat.le_trans (by omega) (pow_two_fit' k hk)
    have he1 : 1 ≤ τ 1 - 1 := by omega
    have hpow : 2^(τ 1 - 1) = 2 * 2^(τ 1 - 2) := pow_two_identity (τ 1 - 1) he1
    have hjpos : 2 ≤ j := by
      dsimp [j]
      rw [hpow]
      have hp : 1 ≤ 2^(τ 1 - 2) := Nat.one_le_two_pow
      omega
    have hjpar : j % 2 = 0 := by
      dsimp [j]
      rw [hpow]
      omega
    have hJ : entry j = τ 1 := by
      dsimp [j]
      rw [entry_pow (τ 1 - 1)]
      omega
    have hL : entry (j - 1) = 1 := by
      apply entry_odd
      have : (j - 1) % 2 = 1 := by omega
      exact this
    have hR : entry (j + 1) = 1 := by
      apply entry_odd
      have : (j + 1) % 2 = 1 := by omega
      exact this
    have hfacL : FactorAt (j - 1) 2 = [1, τ 1] := by
      rw [FactorAt_two (j-1) 1 (τ 1) hL]
      have hs : j - 1 + 1 = j := Nat.sub_add_cancel (by omega)
      rw [hs, hJ]
    have hfacR : FactorAt j 2 = [τ 1, 1] := FactorAt_two j (τ 1) 1 hJ hR
    have hoccL : Occurs k (FactorAt (j-1) 2) ∧ AntiPalList τ (FactorAt (j-1) 2) := by
      refine ⟨⟨j-1, 2, by omega, by omega, by (have := hjfit; omega), rfl⟩, ?_⟩
      exact (AntiPalList_factorAt_iff τ (j-1) 2).mpr hleft
    have hoccR : Occurs k (FactorAt j 2) ∧ AntiPalList τ (FactorAt j 2) := by
      refine ⟨⟨j, 2, by omega, by omega, by (have := hjfit; omega), rfl⟩, ?_⟩
      exact (AntiPalList_factorAt_iff τ j 2).mpr hright
    refine ⟨hneq, ?_⟩
    intro u
    constructor
    · rintro ⟨⟨i, l, hi, hl, hbnd, rfl⟩, hap⟩
      have w := (AntiPalList_factorAt_iff τ i l).mp hap
      have hc := hclass i l hi hl hbnd w
      have hl2 := hc.1
      have hu := FactorAt_two i (entry i) (entry (i+1)) rfl rfl
      rw [← hl2] at hu
      rcases hc.2 with hr | hr
      · left; rw [hu, hr.1, hr.2]
      · right; rw [hu, hr.1, hr.2]
    · intro hu
      rw [← hfacL] at hu
      rw [← hfacR] at hu
      rcases hu with hu | hu
      · rw [hu]; exact hoccL
      · rw [hu]; exact hoccR

end P95
