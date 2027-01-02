module

public import NegationTightFormulas.Hypercube

@[expose] public section

/-!
# Theorem 1: Double-Shadow Hypercube Connectivity

Proves that for any two upsets `A, B ⊆ Q_n` with `B ≠ ∅`, `0^n ∉ B`, and `∂₂⁻ B ⊆ A`,
the induced subgraph `Q_n[A \ B]` is connected with diameter at most `2n`.
In fact, any two maximal elements of `Q_n \ B` are joined inside `A \ B` by a geodesic
of exact length `d_H(u*, v*)`.
-/

namespace NegationTightFormulas

/-- An upward-closed subset (upset / monotone family) of `Q_n`. -/
def IsUpset {n : Nat} (A : Vert n → Prop) : Prop :=
  ∀ u v : Vert n, A u → Ble u v → A v

/-- Double lower shadow inclusion `∂₂⁻ B ⊆ A`: every vertex within Hamming distance `≤ 2` below `B` lies in `A`. -/
def DoubleShadow {n : Nat} (A B : Vert n → Prop) : Prop :=
  ∀ b : Vert n, B b → ∀ x : Vert n, Ble x b → weight b - weight x ≤ 2 → A x

/-- Path of exact length `d` in the induced subgraph `Q_n[S]`. -/
inductive ReachLen {n : Nat} (S : Vert n → Prop) : Vert n → Vert n → Nat → Prop where
  | refl {u : Vert n} (hu : S u) : ReachLen S u u 0
  | step {u v w : Vert n} {d : Nat} (hu : S u) (hadj : Adj u v) (hr : ReachLen S v w d) :
      ReachLen S u w (d + 1)

/-- Connectivity relation inside `Q_n[S]`. -/
def ReachIn {n : Nat} (S : Vert n → Prop) (u v : Vert n) : Prop :=
  ∃ d : Nat, ReachLen S u v d

theorem ReachLen.trans {n : Nat} {S : Vert n → Prop} {u v w : Vert n} {d1 d2 : Nat}
    (h1 : ReachLen S u v d1) (h2 : ReachLen S v w d2) :
    ReachLen S u w (d1 + d2) := by
  induction h1 with
  | refl _ => simpa using h2
  | step hu hadj _ ih =>
    have h := ReachLen.step hu hadj (ih h2)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem ReachLen.end_mem {n : Nat} {S : Vert n → Prop} {u v : Vert n} {d : Nat}
    (h : ReachLen S u v d) : S v := by
  induction h with
  | refl hu => exact hu
  | step _ _ _ ih => exact ih

theorem ReachLen.symm {n : Nat} {S : Vert n → Prop} {u v : Vert n} {d : Nat}
    (h : ReachLen S u v d) : ReachLen S v u d := by
  induction h with
  | refl hu => exact ReachLen.refl hu
  | @step a b c _ hu hadj hr ih =>
    have hv : S b := by
      cases hr with
      | refl hv' => exact hv'
      | step hv' _ _ => exact hv'
    exact ih.trans (ReachLen.step hv (adj_symm hadj) (ReachLen.refl hu))

theorem ReachIn.refl {n : Nat} {S : Vert n → Prop} {u : Vert n} (hu : S u) : ReachIn S u u :=
  ⟨0, ReachLen.refl hu⟩

theorem ReachIn.symm {n : Nat} {S : Vert n → Prop} {u v : Vert n} (h : ReachIn S u v) :
    ReachIn S v u := by
  rcases h with ⟨d, hd⟩
  exact ⟨d, hd.symm⟩

theorem ReachIn.trans {n : Nat} {S : Vert n → Prop} {u v w : Vert n}
    (h1 : ReachIn S u v) (h2 : ReachIn S v w) : ReachIn S u w := by
  rcases h1 with ⟨d1, hd1⟩
  rcases h2 with ⟨d2, hd2⟩
  exact ⟨d1 + d2, hd1.trans hd2⟩

/-- From any `u ∈ A \ B` (`A, B` upsets), an upward chain inside `A \ B` reaches a maximal element of `¬B`. -/
theorem exists_maximal_not_in_upset {n : Nat} {A B : Vert n → Prop}
    (hA : IsUpset A) {u : Vert n} (huA : A u) (huB : ¬ B u) :
    ∃ uStar : Vert n,
      Ble u uStar ∧ A uStar ∧ ¬ B uStar ∧
      (∀ i : Fin n, uStar i = false → B (setBit uStar i true)) ∧
      ReachLen (fun x => A x ∧ ¬ B x) u uStar (weight uStar - weight u) := by
  suffices ∀ k : Nat, ∀ u : Vert n, n - weight u = k → A u → ¬ B u →
      ∃ uStar : Vert n,
        Ble u uStar ∧ A uStar ∧ ¬ B uStar ∧
        (∀ i : Fin n, uStar i = false → B (setBit uStar i true)) ∧
        ReachLen (fun x => A x ∧ ¬ B x) u uStar (weight uStar - weight u) by
    exact this (n - weight u) u rfl huA huB
  intro k
  induction k with
  | zero =>
    intro u hk huA huB
    have hwle := weight_le u
    have hwn : weight u = n := by omega
    have hu1 : u = oneVert n := (weight_eq_n_iff u).mp hwn
    refine ⟨u, ble_refl u, huA, huB, ?_, ?_⟩
    · intro i hi
      rw [hu1] at hi
      simp [oneVert] at hi
    · simpa using ReachLen.refl ⟨huA, huB⟩
  | succ k ih =>
    intro u hk huA huB
    by_cases hmax : ∀ i : Fin n, u i = false → B (setBit u i true)
    · refine ⟨u, ble_refl u, huA, huB, hmax, ?_⟩
      simpa using ReachLen.refl ⟨huA, huB⟩
    · have hex : ∃ i : Fin n, u i = false ∧ ¬ B (setBit u i true) := by
        apply Classical.byContradiction
        intro hnone
        apply hmax
        intro i hi
        apply Classical.byContradiction
        intro hnb
        exact hnone ⟨i, hi, hnb⟩
      rcases hex with ⟨i, hui, hnb'⟩
      let u' := setBit u i true
      have hcov : Cover u u' := ⟨i, hui, rfl⟩
      have hu'A : A u' := hA u u' huA (cover_ble hcov)
      have hw' : weight u' = weight u + 1 := weight_setBit_true u i hui
      have hwle' := weight_le u'
      have hk' : n - weight u' = k := by omega
      rcases ih u' hk' hu'A hnb' with ⟨uStar, hble', huStarA, huStarB, hmaxStar, hreach'⟩
      have hble : Ble u uStar := ble_trans (cover_ble hcov) hble'
      have hwStar := weight_mono hble'
      have hstep := ReachLen.step (S := fun x => A x ∧ ¬ B x) ⟨huA, huB⟩ (Or.inl hcov) hreach'
      have hlen : weight uStar - weight u' + 1 = weight uStar - weight u := by omega
      rw [hlen] at hstep
      exact ⟨uStar, hble, huStarA, huStarB, hmaxStar, hstep⟩

/-- Single lower shadow membership: `x` lies in `∂⁻ B \ B`. -/
def InShadow1 {n : Nat} (B : Vert n → Prop) (x : Vert n) : Prop :=
  ¬ B x ∧ ∃ i : Fin n, x i = false ∧ B (setBit x i true)

/-- Geodesic step: any `x ∈ ∂⁻ B \ B` connects to any maximal `v* ∈ max(¬B)` inside `A \ B`
    by a path of exact length `d_H(x, v*)`. -/
theorem geodesic_shadow_to_maximal {n : Nat} {A B : Vert n → Prop}
    (hB : IsUpset B) (hDS : DoubleShadow A B)
    {vStar : Vert n} (hvB : ¬ B vStar)
    (hvMax : ∀ i : Fin n, vStar i = false → B (setBit vStar i true)) :
    ∀ d : Nat, ∀ x : Vert n,
      InShadow1 B x → hammingDist x vStar = d →
      ReachLen (fun w => A w ∧ ¬ B w) x vStar d := by
  intro d
  -- Strong induction on d
  suffices ∀ m : Nat, ∀ d ≤ m, ∀ x : Vert n,
      InShadow1 B x → hammingDist x vStar = d →
      ReachLen (fun w => A w ∧ ¬ B w) x vStar d by
    exact this d d (Nat.le_refl d)
  intro m
  induction m with
  | zero =>
    intro d hd x hx hdist
    have hd0 : d = 0 := by omega
    subst hd0
    have heq : x = vStar := (hammingDist_eq_zero_iff x vStar).mp hdist
    subst heq
    rcases hx with ⟨hxB, i, hxi, hbi⟩
    have hxA : A x := hDS (setBit x i true) hbi x (ble_setBit_true x i)
      (by rw [weight_setBit_true x i hxi]; omega)
    exact ReachLen.refl ⟨hxA, hxB⟩
  | succ m ih =>
    intro d hd x hx hdist
    by_cases hdm : d ≤ m
    · exact ih d hdm x hx hdist
    · have hdeq : d = m + 1 := by omega
      subst hdeq
      have hne : x ≠ vStar := by
        intro heq; subst heq
        have h0 := (hammingDist_eq_zero_iff x x).mpr rfl
        omega
      rcases hx with ⟨hxB, p, hxp, hbp⟩
      have hxA : A x := hDS (setBit x p true) hbp x (ble_setBit_true x p)
        (by rw [weight_setBit_true x p hxp]; omega)
      -- Case 1: there exists i with x i = false, vStar i = true, and ¬ B (setBit x i true)
      by_cases hcase1 : ∃ i : Fin n, x i = false ∧ vStar i = true ∧ ¬ B (setBit x i true)
      · rcases hcase1 with ⟨i, hxi, hvi, hnb'⟩
        let x' := setBit x i true
        have hcov : Cover x x' := ⟨i, hxi, rfl⟩
        have hx'Sh : InShadow1 B x' := by
          refine ⟨hnb', ?_⟩
          by_cases hpi : p = i
          · subst hpi; exact absurd hbp hnb'
          · refine ⟨p, by simp [x', hpi, hxp], ?_⟩
            have hble : Ble (setBit x p true) (setBit x' p true) := by
              rw [setBit_comm x (Ne.symm hpi) true true]
              exact ble_setBit_true (setBit x p true) i
            exact hB _ _ hbp hble
        have hdiff : x i ≠ vStar i := by rw [hxi, hvi]; decide
        have hdist' : hammingDist x' vStar = m := by
          have hdec := hammingDist_setBit_dec x vStar i hdiff
          have hxv : setBit x i (vStar i) = x' := by simp [x', hvi]
          rw [hxv] at hdec
          omega
        have hr := ih m (Nat.le_refl m) x' hx'Sh hdist'
        exact ReachLen.step ⟨hxA, hxB⟩ (Or.inl hcov) hr
      · -- Case 2: for every i with x i = false and vStar i = true, B (setBit x i true)
        have hallB : ∀ i : Fin n, x i = false → vStar i = true → B (setBit x i true) := by
          intro i hxi hvi
          apply Classical.byContradiction
          intro hnb
          exact hcase1 ⟨i, hxi, hvi, hnb⟩
        -- First: ∃ i, x i = false ∧ vStar i = true (else vStar ≤ x, contradicting maximality of vStar)
        have hexI : ∃ i : Fin n, x i = false ∧ vStar i = true := by
          apply Classical.byContradiction
          intro hnone
          have hble : Ble vStar x := by
            intro i hvi
            cases hxi : x i
            · exact absurd ⟨i, hxi, hvi⟩ hnone
            · rfl
          have heq : vStar = x := by
            apply Classical.byContradiction
            intro hne'
            rcases exists_diff_of_ble_ne hble hne' with ⟨k, hvk, hxk⟩
            have hbk : B (setBit vStar k true) := hvMax k hvk
            have hblek : Ble (setBit vStar k true) x := by
              intro j hj
              by_cases hjk : j = k
              · subst hjk; exact hxk
              · simp [setBit, hjk] at hj
                exact hble j hj
            exact hxB (hB _ _ hbk hblek)
          exact hne heq.symm
        -- Second: ∃ j, x j = true ∧ vStar j = false (else x ⊂ vStar, contradicting hallB)
        have hexJ : ∃ j : Fin n, x j = true ∧ vStar j = false := by
          rcases hexI with ⟨i, hxi, hvi⟩
          apply Classical.byContradiction
          intro hnone
          have hble : Ble x vStar := by
            intro j hxj
            cases hvj : vStar j
            · exact absurd ⟨j, hxj, hvj⟩ hnone
            · rfl
          have hblei : Ble (setBit x i true) vStar := by
            intro j hj
            by_cases hji : j = i
            · subst hji; exact hvi
            · simp [setBit, hji] at hj
              exact hble j hj
          exact hvB (hB _ _ (hallB i hxi hvi) hblei)
        rcases hexI with ⟨i, hxi, hvi⟩
        rcases hexJ with ⟨j, hxj, hvj⟩
        have hij : i ≠ j := by intro h; subst h; rw [hxi] at hxj; contradiction
        let b := setBit x i true
        let y := setBit x j false
        let z := setBit y i true
        have hbB : B b := hallB i hxi hvi
        have hcov_yx : Cover y x := ⟨j, by simp [y], by
          funext k
          by_cases hkj : k = j
          · subst hkj; simp [y, hxj]
          · simp [y, setBit, hkj]⟩
        have hcov_xb : Cover x b := ⟨i, hxi, rfl⟩
        have hyb_ble : Ble y b := ble_trans (cover_ble hcov_yx) (cover_ble hcov_xb)
        have hyb_w : weight b - weight y ≤ 2 := by
          have w1 := cover_weight hcov_yx
          have w2 := cover_weight hcov_xb
          omega
        have hyA : A y := hDS b hbB y hyb_ble hyb_w
        have hyB : ¬ B y := fun h => hxB (hB y x h (cover_ble hcov_yx))
        have hcov_yz : Cover y z := ⟨i, by simp [y, hij, hxi], rfl⟩
        have hzb_eq : setBit z j true = b := by
          funext k
          by_cases hkj : k = j
          · subst hkj; simp [b, setBit, hij.symm, hxj]
          · by_cases hki : k = i
            · subst hki; simp [z, b, setBit, hkj]
            · simp [z, y, b, setBit, hkj, hki]
        have hdist_y : hammingDist x vStar = hammingDist y vStar + 1 := by
          have hdj : x j ≠ vStar j := by rw [hxj, hvj]; decide
          have hdec := hammingDist_setBit_dec x vStar j hdj
          simpa [y, hvj] using hdec
        by_cases hzB : B z
        · -- Subcase 2b: z ∈ B, so y ∈ ∂⁻ B \ B and x ~ y decreases distance by 1!
          have hySh : InShadow1 B y := ⟨hyB, i, by simp [y, hij, hxi], hzB⟩
          have hr := ih m (Nat.le_refl m) y hySh (by omega)
          exact ReachLen.step ⟨hxA, hxB⟩ (Or.inr hcov_yx) hr
        · -- Subcase 2a: z ∉ B, so z ∈ ∂⁻ B \ B and x ~ y ~ z decreases distance by 2!
          have hzSh : InShadow1 B z := ⟨hzB, j, by simp [z, y, setBit, hij.symm], by
            rw [hzb_eq]; exact hbB⟩
          have hdist_z : hammingDist y vStar = hammingDist z vStar + 1 := by
            have hdi : y i ≠ vStar i := by simp [y, hij, hxi, hvi]
            have hdec := hammingDist_setBit_dec y vStar i hdi
            simpa [z, hvi] using hdec
          have hm1 : hammingDist z vStar ≤ m := by omega
          have hr := ih (hammingDist z vStar) hm1 z hzSh rfl
          have h2 : ReachLen (fun w => A w ∧ ¬ B w) x vStar (hammingDist z vStar + 2) :=
            ReachLen.step ⟨hxA, hxB⟩ (Or.inr hcov_yx)
              (ReachLen.step ⟨hyA, hyB⟩ (Or.inl hcov_yz) hr)
          have hlen : hammingDist z vStar + 2 = m + 1 := by omega
          rwa [hlen] at h2

/-- Pointwise bound: `|u| + |v| + d_H(u, v) ≤ 2n`. -/
theorem weight_add_weight_add_hammingDist_le {n : Nat} (u v : Vert n) :
    weight u + weight v + hammingDist u v ≤ 2 * n := by
  unfold weight hammingDist
  have hgen : ∀ l : List (Fin n),
      (l.filter u).length + (l.filter v).length + (l.filter (fun i => u i != v i)).length ≤
      2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      cases hua : u a <;> cases hva : v a <;> simp [List.filter, hua, hva] <;> omega
  have h := hgen (allFins n)
  rwa [length_allFins n] at h

/-- **Theorem 1 (Double-Shadow Hypercube Connectivity & Diameter Bound)**:
    If `A, B ⊆ Q_n` are upsets with `B ≠ ∅`, `0^n ∉ B`, and `∂₂⁻ B ⊆ A`,
    then any two vertices `u, v ∈ A \ B` are joined inside `Q_n[A \ B]` by a path of length `≤ 2n`. -/
theorem double_shadow_diameter_le_two_n {n : Nat} {A B : Vert n → Prop}
    (hA : IsUpset A) (hB : IsUpset B)
    (hBne : ∃ b : Vert n, B b) (hDS : DoubleShadow A B)
    {u v : Vert n} (hu : A u ∧ ¬ B u) (hv : A v ∧ ¬ B v) :
    ∃ d : Nat, d ≤ 2 * n ∧ ReachLen (fun w => A w ∧ ¬ B w) u v d := by
  have hB1 : B (oneVert n) := by
    rcases hBne with ⟨b, hb⟩
    exact hB b (oneVert n) hb (ble_one b)
  rcases exists_maximal_not_in_upset hA hu.1 hu.2 with
    ⟨uStar, hbleU, _, huStarB, huMax, hreachU⟩
  rcases exists_maximal_not_in_upset hA hv.1 hv.2 with
    ⟨vStar, hbleV, _, hvStarB, hvMax, hreachV⟩
  have huStarNe1 : uStar ≠ oneVert n := fun heq => huStarB (heq ▸ hB1)
  have huStarSh : InShadow1 B uStar := by
    refine ⟨huStarB, ?_⟩
    rcases exists_diff_of_ble_ne (ble_one uStar) huStarNe1 with ⟨i, hui, _⟩
    exact ⟨i, hui, huMax i hui⟩
  have hgeo := geodesic_shadow_to_maximal hB hDS hvStarB hvMax
    (hammingDist uStar vStar) uStar huStarSh rfl
  have hfull := (hreachU.trans hgeo).trans hreachV.symm
  refine ⟨_, ?_, hfull⟩
  have hsum := weight_add_weight_add_hammingDist_le uStar vStar
  have hwu := weight_mono hbleU
  have hwv := weight_mono hbleV
  omega

/-- **Theorem 1 (Connectivity Corollary)**: `Q_n[A \ B]` is connected. -/
theorem double_shadow_connected {n : Nat} {A B : Vert n → Prop}
    (hA : IsUpset A) (hB : IsUpset B)
    (hBne : ∃ b : Vert n, B b) (hDS : DoubleShadow A B)
    {u v : Vert n} (hu : A u ∧ ¬ B u) (hv : A v ∧ ¬ B v) :
    ReachIn (fun w => A w ∧ ¬ B w) u v := by
  rcases double_shadow_diameter_le_two_n hA hB hBne hDS hu hv with ⟨d, _, hd⟩
  exact ⟨d, hd⟩

end NegationTightFormulas
