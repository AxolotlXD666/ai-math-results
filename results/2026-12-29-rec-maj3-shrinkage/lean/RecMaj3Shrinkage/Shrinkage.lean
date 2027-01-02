module

public import RecMaj3Shrinkage.BlockDist

@[expose] public section

namespace RecMaj3Shrinkage

/-! ## Lifting single-block and two-block inequalities to `sumRestrSize` -/

theorem sumRestrSize_node_le {n : Nat} (D : Fin n → BlockDist) (op : GateOp)
    (l r : Formula (Fin n × Fin 3)) :
    sumRestrSize D (.node op l r) ≤ sumRestrSize D l + sumRestrSize D r := by
  unfold sumRestrSize
  rw [← sumOverBlocks_add]
  exact sumOverBlocks_mono D (List.finRange n) (fun _ => none) _ _ (fun ρ => Formula.restrSize_node_le op l r ρ)

/-- Case 2 on `sumRestrSize` for arbitrary `D`: `2 * sumRestrSize D (cherry) ≤ distCard D`. -/
theorem sumRestrSize_cherry_le_half {n : Nat} (D : Fin n → BlockDist) (op : GateOp)
    (i₁ i₂ : Fin n) (x₁ x₂ : Fin 3) (p₁ p₂ : Bool)
    (hne : (i₁, x₁) ≠ (i₂, x₂))
    (ha₁ : (D i₁).allowed x₁ = true) (ha₂ : (D i₂).allowed x₂ = true) :
    2 * sumRestrSize D (.node op (.lit (i₁, x₁) p₁) (.lit (i₂, x₂) p₂)) ≤ distCard D := by
  by_cases hi : i₁ = i₂
  · subst hi
    have hxne : x₁ ≠ x₂ := fun h => hne (by subst h; rfl)
    obtain ⟨rest, hp, hni, _⟩ :=
      exists_perm_cons_of_mem (List.mem_finRange i₁) (List.nodup_finRange n)
    unfold sumRestrSize distCard
    rw [sumOverBlocks_perm D hp (List.nodup_finRange n), distCardList_perm D hp]
    simp only [sumOverBlocks, distCardList]
    have hinner : ∀ o,
        sumOverBlocks D rest (updateBlock (fun _ => none) i₁ o)
          (fun ρ => (Formula.node op (.lit (i₁, x₁) p₁) (.lit (i₁, x₂) p₂)).restrSize ρ) =
        distCardList D rest * pairRestrSize op (o x₁) p₁ (o x₂) p₂ := by
      intro o
      rw [sumOverBlocks_indep D rest (updateBlock (fun _ => none) i₁ o)]
      · simp [restrSize_cherry_eq, updateBlock]
      · intro ρ₁ ρ₂ hagree
        rw [restrSize_cherry_eq, restrSize_cherry_eq, hagree i₁ x₁ hni, hagree i₁ x₂ hni]
    have hmap : ((D i₁).outcomes.map fun o =>
        sumOverBlocks D rest (updateBlock (fun _ => none) i₁ o)
          (fun ρ => (Formula.node op (.lit (i₁, x₁) p₁) (.lit (i₁, x₂) p₂)).restrSize ρ)) =
        ((D i₁).outcomes.map fun o => distCardList D rest * pairRestrSize op (o x₁) p₁ (o x₂) p₂) := by
      congr 1; funext o; exact hinner o
    rw [hmap]
    -- Factor out `distCardList D rest`
    have hfac : ∀ (xs : List (Fin 3 → Option Bool)) (c : Nat) (f : (Fin 3 → Option Bool) → Nat),
        (xs.map fun o => c * f o).sum = c * (xs.map f).sum := by
      intro xs c f; induction xs with
      | nil => simp
      | cons a as ih => simp [ih, Nat.mul_add]
    rw [hfac]
    have hsb := sameBlock_cherry_sum_le (D i₁) x₁ x₂ hxne ha₁ ha₂ p₁ p₂ op
    have hmul := Nat.mul_le_mul_right (distCardList D rest) hsb
    have eq1 : 2 * (distCardList D rest *
        ((D i₁).outcomes.map fun o => pairRestrSize op (o x₁) p₁ (o x₂) p₂).sum) =
        2 * ((D i₁).outcomes.map fun o => pairRestrSize op (o x₁) p₁ (o x₂) p₂).sum *
        distCardList D rest := by ac_rfl
    omega
  · obtain ⟨rest, hp, h1nr, h2nr, _⟩ := exists_perm_cons2 hi
    unfold sumRestrSize distCard
    rw [sumOverBlocks_perm D hp (List.nodup_finRange n), distCardList_perm D hp]
    simp only [sumOverBlocks, distCardList]
    have hinner : ∀ o₁ o₂,
        sumOverBlocks D rest (updateBlock (updateBlock (fun _ => none) i₁ o₁) i₂ o₂)
          (fun ρ => (Formula.node op (.lit (i₁, x₁) p₁) (.lit (i₂, x₂) p₂)).restrSize ρ) =
        distCardList D rest * pairRestrSize op (o₁ x₁) p₁ (o₂ x₂) p₂ := by
      intro o₁ o₂
      rw [sumOverBlocks_indep D rest]
      · simp [restrSize_cherry_eq, updateBlock, hi]
      · intro ρ₁ ρ₂ hagree
        rw [restrSize_cherry_eq, restrSize_cherry_eq, hagree i₁ x₁ h1nr, hagree i₂ x₂ h2nr]
    have hfac : ∀ {α : Type} (xs : List α) (c : Nat) (f : α → Nat),
        (xs.map fun o => c * f o).sum = c * (xs.map f).sum := by
      intro α xs c f; induction xs with
      | nil => simp
      | cons a as ih => simp [ih, Nat.mul_add]
    have hmap : ((D i₁).outcomes.map fun o₁ =>
        ((D i₂).outcomes.map fun o₂ =>
          sumOverBlocks D rest (updateBlock (updateBlock (fun _ => none) i₁ o₁) i₂ o₂)
            (fun ρ => (Formula.node op (.lit (i₁, x₁) p₁) (.lit (i₂, x₂) p₂)).restrSize ρ)).sum).sum =
        distCardList D rest *
        ((D i₁).outcomes.map fun o₁ =>
          ((D i₂).outcomes.map fun o₂ => pairRestrSize op (o₁ x₁) p₁ (o₂ x₂) p₂).sum).sum := by
      have hstep : ∀ o₁, ((D i₂).outcomes.map fun o₂ =>
          sumOverBlocks D rest (updateBlock (updateBlock (fun _ => none) i₁ o₁) i₂ o₂)
            (fun ρ => (Formula.node op (.lit (i₁, x₁) p₁) (.lit (i₂, x₂) p₂)).restrSize ρ)).sum =
          distCardList D rest *
            ((D i₂).outcomes.map fun o₂ => pairRestrSize op (o₁ x₁) p₁ (o₂ x₂) p₂).sum := by
        intro o₁
        have hm2 : ((D i₂).outcomes.map fun o₂ =>
            sumOverBlocks D rest (updateBlock (updateBlock (fun _ => none) i₁ o₁) i₂ o₂)
              (fun ρ => (Formula.node op (.lit (i₁, x₁) p₁) (.lit (i₂, x₂) p₂)).restrSize ρ)) =
            ((D i₂).outcomes.map fun o₂ => distCardList D rest * pairRestrSize op (o₁ x₁) p₁ (o₂ x₂) p₂) := by
          congr 1; funext o₂; exact hinner o₁ o₂
        rw [hm2, hfac]
      have hm1 : ((D i₁).outcomes.map fun o₁ =>
          ((D i₂).outcomes.map fun o₂ =>
            sumOverBlocks D rest (updateBlock (updateBlock (fun _ => none) i₁ o₁) i₂ o₂)
              (fun ρ => (Formula.node op (.lit (i₁, x₁) p₁) (.lit (i₂, x₂) p₂)).restrSize ρ)).sum) =
          ((D i₁).outcomes.map fun o₁ =>
            distCardList D rest *
              ((D i₂).outcomes.map fun o₂ => pairRestrSize op (o₁ x₁) p₁ (o₂ x₂) p₂).sum) := by
        congr 1; funext o₁; exact hstep o₁
      rw [hm1, hfac]
    rw [hmap]
    have hdb := diffBlock_cherry_sum_le (D i₁) (D i₂) x₁ x₂ ha₁ ha₂ p₁ p₂ op
    have hmul := Nat.mul_le_mul_right (distCardList D rest) hdb
    have eq1 : 2 * (distCardList D rest *
        ((D i₁).outcomes.map fun o₁ =>
          ((D i₂).outcomes.map fun o₂ => pairRestrSize op (o₁ x₁) p₁ (o₂ x₂) p₂).sum).sum) =
        2 * ((D i₁).outcomes.map fun o₁ =>
          ((D i₂).outcomes.map fun o₂ => pairRestrSize op (o₁ x₁) p₁ (o₂ x₂) p₂).sum).sum *
        distCardList D rest := by ac_rfl
    have eq2 : (D i₁).card * ((D i₂).card * distCardList D rest) =
        (D i₁).card * (D i₂).card * distCardList D rest := by ac_rfl
    omega

/-- Case 2 on `sumRestrSize` for `FULL^n`: `9 * sumRestrSize full (cherry) ≤ 4 * 6^n`. -/
theorem sumRestrSize_cherry_full_le {n : Nat} (op : GateOp)
    (i₁ i₂ : Fin n) (x₁ x₂ : Fin 3) (p₁ p₂ : Bool)
    (hne : (i₁, x₁) ≠ (i₂, x₂)) :
    9 * sumRestrSize (fun _ => .full) (.node op (.lit (i₁, x₁) p₁) (.lit (i₂, x₂) p₂)) ≤ 4 * 6 ^ n := by
  let D : Fin n → BlockDist := fun _ => .full
  have hfac : ∀ {α : Type} (xs : List α) (c : Nat) (f : α → Nat),
      (xs.map fun o => c * f o).sum = c * (xs.map f).sum := by
    intro α xs c f; induction xs with
    | nil => simp
    | cons a as ih => simp [ih, Nat.mul_add]
  by_cases hi : i₁ = i₂
  · subst hi
    have hxne : x₁ ≠ x₂ := fun h => hne (by subst h; rfl)
    obtain ⟨rest, hp, hni, _⟩ :=
      exists_perm_cons_of_mem (List.mem_finRange i₁) (List.nodup_finRange n)
    have hcard : 6 * distCardList D rest = 6 ^ n := by
      have h1 := distCardList_perm D hp
      rw [← distCard_full n]
      simpa [distCard, distCardList, D, BlockDist.card] using h1.symm
    change 9 * sumRestrSize D (.node op (.lit (i₁, x₁) p₁) (.lit (i₁, x₂) p₂)) ≤ 4 * 6 ^ n
    unfold sumRestrSize
    rw [sumOverBlocks_perm D hp (List.nodup_finRange n)]
    simp only [sumOverBlocks, D]
    have hinner : ∀ o,
        sumOverBlocks D rest (updateBlock (fun _ => none) i₁ o)
          (fun ρ => (Formula.node op (.lit (i₁, x₁) p₁) (.lit (i₁, x₂) p₂)).restrSize ρ) =
        distCardList D rest * pairRestrSize op (o x₁) p₁ (o x₂) p₂ := by
      intro o
      rw [sumOverBlocks_indep D rest]
      · simp [restrSize_cherry_eq, updateBlock]
      · intro ρ₁ ρ₂ hagree
        rw [restrSize_cherry_eq, restrSize_cherry_eq, hagree i₁ x₁ hni, hagree i₁ x₂ hni]
    have hmap : (BlockDist.full.outcomes.map fun o =>
        sumOverBlocks D rest (updateBlock (fun _ => none) i₁ o)
          (fun ρ => (Formula.node op (.lit (i₁, x₁) p₁) (.lit (i₁, x₂) p₂)).restrSize ρ)) =
        (BlockDist.full.outcomes.map fun o => distCardList D rest * pairRestrSize op (o x₁) p₁ (o x₂) p₂) := by
      congr 1; funext o; exact hinner o
    rw [hmap, hfac]
    have hsb := sameBlock_cherry_sum_full x₁ x₂ hxne p₁ p₂ op
    have hmul := Nat.mul_le_mul_right (distCardList D rest) hsb
    have eq1 : 9 * (distCardList D rest *
        (BlockDist.full.outcomes.map fun o => pairRestrSize op (o x₁) p₁ (o x₂) p₂).sum) =
        9 * (BlockDist.full.outcomes.map fun o => pairRestrSize op (o x₁) p₁ (o x₂) p₂).sum *
        distCardList D rest := by ac_rfl
    omega
  · obtain ⟨rest, hp, h1nr, h2nr, _⟩ := exists_perm_cons2 hi
    have hcard : 36 * distCardList D rest = 6 ^ n := by
      have h1 := distCardList_perm D hp
      have h2 : 6 ^ n = 6 * (6 * distCardList D rest) := by
        rw [← distCard_full n]
        simpa [distCard, distCardList, D, BlockDist.card] using h1
      omega
    change 9 * sumRestrSize D (.node op (.lit (i₁, x₁) p₁) (.lit (i₂, x₂) p₂)) ≤ 4 * 6 ^ n
    unfold sumRestrSize
    rw [sumOverBlocks_perm D hp (List.nodup_finRange n)]
    simp only [sumOverBlocks, D]
    have hinner : ∀ o₁ o₂,
        sumOverBlocks D rest (updateBlock (updateBlock (fun _ => none) i₁ o₁) i₂ o₂)
          (fun ρ => (Formula.node op (.lit (i₁, x₁) p₁) (.lit (i₂, x₂) p₂)).restrSize ρ) =
        distCardList D rest * pairRestrSize op (o₁ x₁) p₁ (o₂ x₂) p₂ := by
      intro o₁ o₂
      rw [sumOverBlocks_indep D rest]
      · simp [restrSize_cherry_eq, updateBlock, hi]
      · intro ρ₁ ρ₂ hagree
        rw [restrSize_cherry_eq, restrSize_cherry_eq, hagree i₁ x₁ h1nr, hagree i₂ x₂ h2nr]
    have hmap : (BlockDist.full.outcomes.map fun o₁ =>
        (BlockDist.full.outcomes.map fun o₂ =>
          sumOverBlocks D rest (updateBlock (updateBlock (fun _ => none) i₁ o₁) i₂ o₂)
            (fun ρ => (Formula.node op (.lit (i₁, x₁) p₁) (.lit (i₂, x₂) p₂)).restrSize ρ)).sum).sum =
        distCardList D rest *
        (BlockDist.full.outcomes.map fun o₁ =>
          (BlockDist.full.outcomes.map fun o₂ => pairRestrSize op (o₁ x₁) p₁ (o₂ x₂) p₂).sum).sum := by
      have hstep : ∀ o₁, (BlockDist.full.outcomes.map fun o₂ =>
          sumOverBlocks D rest (updateBlock (updateBlock (fun _ => none) i₁ o₁) i₂ o₂)
            (fun ρ => (Formula.node op (.lit (i₁, x₁) p₁) (.lit (i₂, x₂) p₂)).restrSize ρ)).sum =
          distCardList D rest *
            (BlockDist.full.outcomes.map fun o₂ => pairRestrSize op (o₁ x₁) p₁ (o₂ x₂) p₂).sum := by
        intro o₁
        have hm2 : (BlockDist.full.outcomes.map fun o₂ =>
            sumOverBlocks D rest (updateBlock (updateBlock (fun _ => none) i₁ o₁) i₂ o₂)
              (fun ρ => (Formula.node op (.lit (i₁, x₁) p₁) (.lit (i₂, x₂) p₂)).restrSize ρ)) =
            (BlockDist.full.outcomes.map fun o₂ => distCardList D rest * pairRestrSize op (o₁ x₁) p₁ (o₂ x₂) p₂) := by
          congr 1; funext o₂; exact hinner o₁ o₂
        rw [hm2, hfac]
      have hm1 : (BlockDist.full.outcomes.map fun o₁ =>
          (BlockDist.full.outcomes.map fun o₂ =>
            sumOverBlocks D rest (updateBlock (updateBlock (fun _ => none) i₁ o₁) i₂ o₂)
              (fun ρ => (Formula.node op (.lit (i₁, x₁) p₁) (.lit (i₂, x₂) p₂)).restrSize ρ)).sum) =
          (BlockDist.full.outcomes.map fun o₁ =>
            distCardList D rest *
              (BlockDist.full.outcomes.map fun o₂ => pairRestrSize op (o₁ x₁) p₁ (o₂ x₂) p₂).sum) := by
        congr 1; funext o₁; exact hstep o₁
      rw [hm1, hfac]
    rw [hmap, diffBlock_cherry_sum_full x₁ x₂ p₁ p₂ op]
    omega

/-- Case 3 peeling inequality lifted to `sumRestrSize` (left literal). -/
theorem sumRestrSize_peel_left_le {n : Nat} (D : Fin n → BlockDist) (op : GateOp)
    (i : Fin n) (x : Fin 3) (pol : Bool) (R : Formula (Fin n × Fin 3))
    (hx : (D i).allowed x = true)
    (hadmR : Admissible D R) (hzero : R.varCount (i, x) = 0) :
    ∃ rest : List (Fin n),
      distCard D = (D i).card * distCardList D rest ∧
      distCard (updateDist D i ((D i).next x pol op)) =
        ((D i).next x pol op).card * distCardList D rest ∧
      sumRestrSize D (.node op (.lit (i, x) pol) R) ≤
        (D i).survCount * distCardList D rest +
        (D i).multFactor pol op * sumRestrSize (updateDist D i ((D i).next x pol op)) R := by
  obtain ⟨rest, hp, hni, _⟩ :=
    exists_perm_cons_of_mem (List.mem_finRange i) (List.nodup_finRange n)
  let nd := (D i).next x pol op
  let D' := updateDist D i nd
  have hcard1 : distCard D = (D i).card * distCardList D rest := by
    unfold distCard
    rw [distCardList_perm D hp]; rfl
  have hcard2 : distCard D' = nd.card * distCardList D rest := by
    unfold distCard
    rw [distCardList_perm D' hp]
    simp only [distCardList, D', updateDist, ↓reduceIte]
    rw [distCardList_updateDist_of_not_mem D nd hni]
  -- Swap `i` to the INNERMOST position (after `rest`)!
  have hp_end : (List.finRange n).Perm (rest ++ [i]) :=
    hp.trans (List.perm_append_singleton i rest).symm
  have hsum_append : ∀ (E : Fin n → BlockDist) (xs : List (Fin n)) (k : Fin n)
      (base : Fin n × Fin 3 → Option Bool) (F : (Fin n × Fin 3 → Option Bool) → Nat),
      sumOverBlocks E (xs ++ [k]) base F =
      sumOverBlocks E xs base (fun ρ => ((E k).outcomes.map fun o => F (updateBlock ρ k o)).sum) := by
    intro E xs k base F
    induction xs generalizing base with
    | nil => rfl
    | cons a as ih =>
      simp only [List.cons_append, sumOverBlocks]
      congr 1; congr 1; funext o; exact ih (updateBlock base a o)
  refine ⟨rest, hcard1, hcard2, ?_⟩
  unfold sumRestrSize
  rw [sumOverBlocks_perm D hp_end (List.nodup_finRange n),
      sumOverBlocks_perm D' hp_end (List.nodup_finRange n),
      hsum_append D rest i, hsum_append D' rest i]
  rw [sumOverBlocks_updateDist_of_not_mem D nd hni]
  rw [Nat.mul_comm (D i).survCount (distCardList D rest)]
  rw [← sumOverBlocks_const D rest (fun _ => none) (D i).survCount]
  rw [← sumOverBlocks_mul_left D rest (fun _ => none) ((D i).multFactor pol op)]
  rw [← sumOverBlocks_add]
  apply sumOverBlocks_mono
  intro ρ
  have hle2 := peelBlock_sum_le (D i) x hx pol op (fun o => R.restrSize (updateBlock ρ i o)) (by
    intro o₁ o₂ hagree
    apply Formula.restrSize_congr R
    intro ⟨k, j⟩ hpos
    simp only [updateBlock]
    by_cases hki : k = i
    · rw [hki] at hpos
      simp only [hki, ↓reduceIte]
      have hj : (D i).allowed j = true := admissible_allowed_of_varCount_pos hadmR i j hpos
      have hne : j ≠ x := fun heq => by subst heq; omega
      exact hagree j (BlockDist.allowed_next_of_ne pol op hx hj hne)
    · simp [hki])
  have hD'i : D' i = (D i).next x pol op := by simp [D', nd, updateDist]
  rw [hD'i]
  refine Nat.le_trans ?_ hle2
  have hmap_le : ∀ (xs : List (Fin 3 → Option Bool)) (f g : (Fin 3 → Option Bool) → Nat),
      (∀ o, f o ≤ g o) → (xs.map f).sum ≤ (xs.map g).sum := by
    intro xs f g h; induction xs with
    | nil => simp
    | cons a as ih => simp only [List.map_cons, List.sum_cons]; have := h a; omega
  apply hmap_le
  intro o
  have hp' := Formula.restrSize_peel_left op (i, x) pol R (updateBlock ρ i o)
  have hupd : updateBlock ρ i o (i, x) = o x := by simp [updateBlock]
  rw [hupd] at hp'
  cases ho : o x <;> simpa [ho] using hp'

/-- Mirror Case 3 peeling inequality for `.node op L (.lit (i, x) pol)`. -/
theorem sumRestrSize_peel_right_le {n : Nat} (D : Fin n → BlockDist) (op : GateOp)
    (L : Formula (Fin n × Fin 3)) (i : Fin n) (x : Fin 3) (pol : Bool)
    (hx : (D i).allowed x = true)
    (hadmL : Admissible D L) (hzero : L.varCount (i, x) = 0) :
    ∃ rest : List (Fin n),
      distCard D = (D i).card * distCardList D rest ∧
      distCard (updateDist D i ((D i).next x pol op)) =
        ((D i).next x pol op).card * distCardList D rest ∧
      sumRestrSize D (.node op L (.lit (i, x) pol)) ≤
        (D i).survCount * distCardList D rest +
        (D i).multFactor pol op * sumRestrSize (updateDist D i ((D i).next x pol op)) L := by
  -- Identical proof using `restrSize_peel_right`
  obtain ⟨rest, hp, hni, _⟩ :=
    exists_perm_cons_of_mem (List.mem_finRange i) (List.nodup_finRange n)
  let nd := (D i).next x pol op
  let D' := updateDist D i nd
  have hcard1 : distCard D = (D i).card * distCardList D rest := by
    unfold distCard; rw [distCardList_perm D hp]; rfl
  have hcard2 : distCard D' = nd.card * distCardList D rest := by
    unfold distCard; rw [distCardList_perm D' hp]
    simp only [distCardList, D', updateDist, ↓reduceIte]
    rw [distCardList_updateDist_of_not_mem D nd hni]
  have hp_end : (List.finRange n).Perm (rest ++ [i]) :=
    hp.trans (List.perm_append_singleton i rest).symm
  have hsum_append : ∀ (E : Fin n → BlockDist) (xs : List (Fin n)) (k : Fin n)
      (base : Fin n × Fin 3 → Option Bool) (F : (Fin n × Fin 3 → Option Bool) → Nat),
      sumOverBlocks E (xs ++ [k]) base F =
      sumOverBlocks E xs base (fun ρ => ((E k).outcomes.map fun o => F (updateBlock ρ k o)).sum) := by
    intro E xs k base F
    induction xs generalizing base with
    | nil => rfl
    | cons a as ih =>
      simp only [List.cons_append, sumOverBlocks]
      congr 1; congr 1; funext o; exact ih (updateBlock base a o)
  refine ⟨rest, hcard1, hcard2, ?_⟩
  unfold sumRestrSize
  rw [sumOverBlocks_perm D hp_end (List.nodup_finRange n),
      sumOverBlocks_perm D' hp_end (List.nodup_finRange n),
      hsum_append D rest i, hsum_append D' rest i]
  rw [sumOverBlocks_updateDist_of_not_mem D nd hni]
  rw [Nat.mul_comm (D i).survCount (distCardList D rest)]
  rw [← sumOverBlocks_const D rest (fun _ => none) (D i).survCount]
  rw [← sumOverBlocks_mul_left D rest (fun _ => none) ((D i).multFactor pol op)]
  rw [← sumOverBlocks_add]
  apply sumOverBlocks_mono
  intro ρ
  have hle2 := peelBlock_sum_le (D i) x hx pol op (fun o => L.restrSize (updateBlock ρ i o)) (by
    intro o₁ o₂ hagree
    apply Formula.restrSize_congr L
    intro ⟨k, j⟩ hpos
    simp only [updateBlock]
    by_cases hki : k = i
    · rw [hki] at hpos
      simp only [hki, ↓reduceIte]
      have hj : (D i).allowed j = true := admissible_allowed_of_varCount_pos hadmL i j hpos
      have hne : j ≠ x := fun heq => by subst heq; omega
      exact hagree j (BlockDist.allowed_next_of_ne pol op hx hj hne)
    · simp [hki])
  have hD'i : D' i = (D i).next x pol op := by simp [D', nd, updateDist]
  rw [hD'i]
  refine Nat.le_trans ?_ hle2
  have hmap_le : ∀ (xs : List (Fin 3 → Option Bool)) (f g : (Fin 3 → Option Bool) → Nat),
      (∀ o, f o ≤ g o) → (xs.map f).sum ≤ (xs.map g).sum := by
    intro xs f g h; induction xs with
    | nil => simp
    | cons a as ih => simp only [List.map_cons, List.sum_cons]; have := h a; omega
  apply hmap_le
  intro o
  have hp' := Formula.restrSize_peel_right op L (i, x) pol (updateBlock ρ i o)
  have hupd : updateBlock ρ i o (i, x) = o x := by simp [updateBlock]
  rw [hupd] at hp'
  cases ho : o x <;> simpa [ho] using hp'

/-! ## Lemma 1 (Universal 1/4-Shrinkage on Closed 5-Type Family) & Lemma 2 (Sharp 2/9-Shrinkage on FULL^n) -/

/-- Lemma 1: For every 5-type block distribution profile `D` and every `D`-admissible
    locally-minimal formula `T` with `|T| ≥ 2`, `4 * sumRestrSize D T ≤ distCard D * T.size`. -/
theorem sumRestrSize_le_quarter {n : Nat} :
    ∀ (s : Nat) (D : Fin n → BlockDist) (T : Formula (Fin n × Fin 3)),
      T.size = s → 2 ≤ T.size → LocalMin T → Admissible D T →
      4 * sumRestrSize D T ≤ distCard D * T.size := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro D T hs hsz hmin hadm
    cases T with
    | lit _ _ => simp [Formula.size] at hsz
    | node op l r =>
      simp only [Formula.size] at hs hsz
      rcases hmin with ⟨hml, hmr, hlr, hrl⟩
      rcases hadm with ⟨hadml, hadmr⟩
      by_cases hl2 : 2 ≤ l.size
      · by_cases hr2 : 2 ≤ r.size
        · -- Case 1: `|l| ≥ 2` and `|r| ≥ 2`
          have h1 := ih l.size (by omega) D l rfl hl2 hml hadml
          have h2 := ih r.size (by omega) D r rfl hr2 hmr hadmr
          have hnode := sumRestrSize_node_le D op l r
          simp only [Formula.size, Nat.mul_add]
          omega
        · -- Case 3 (mirror): `|l| ≥ 2` and `|r| = 1`
          have hr1 : r.size = 1 := by have := r.size_pos; omega
          cases r with
          | node _ r₁ r₂ =>
            have := r₁.size_pos; have := r₂.size_pos; simp [Formula.size] at hr1; omega
          | lit v pol =>
            rcases v with ⟨i, x⟩
            have hzero : l.varCount (i, x) = 0 := hrl (i, x) pol rfl
            obtain ⟨rest, hcard1, hcard2, hpeel⟩ :=
              sumRestrSize_peel_right_le D op l i x pol hadmr hadml hzero
            let D' := updateDist D i ((D i).next x pol op)
            have hadmL' : Admissible D' l :=
              admissible_updateDist_of_next pol op hadmr hadml hzero
            have hih := ih l.size (by omega) D' l rfl hl2 hml hadmL'
            rcases (D i).peel_budget_quarter x pol op with ⟨hb1, hb2⟩
            have hmul_ih := Nat.mul_le_mul_left ((D i).multFactor pol op) hih
            have hcomb : 4 * sumRestrSize D (.node op l (.lit (i, x) pol)) ≤
                (4 * (D i).survCount + (D i).multFactor pol op * ((D i).next x pol op).card * l.size) *
                distCardList D rest := by
              have eqA : (D i).multFactor pol op * (4 * sumRestrSize D' l) =
                  4 * ((D i).multFactor pol op * sumRestrSize D' l) := by ac_rfl
              have eqB : (D i).multFactor pol op * (distCard D' * l.size) =
                  ((D i).multFactor pol op * ((D i).next x pol op).card * l.size) *
                  distCardList D rest := by rw [hcard2]; ac_rfl
              have eqC : 4 * ((D i).survCount * distCardList D rest) =
                  (4 * (D i).survCount) * distCardList D rest := by ac_rfl
              dsimp only [D'] at hmul_ih eqA eqB
              rw [Nat.add_mul]; omega
            have hlin : 4 * (D i).survCount +
                (D i).multFactor pol op * ((D i).next x pol op).card * l.size ≤
                (D i).card * (l.size + 1) := by
              have hl_split : l.size = 2 + (l.size - 2) := by omega
              rw [hl_split, Nat.mul_add]
              have htail := Nat.mul_le_mul_right (l.size - 2) hb1
              have hcard_mul : (D i).card * (2 + (l.size - 2) + 1) =
                  3 * (D i).card + (D i).card * (l.size - 2) := by
                have : 2 + (l.size - 2) + 1 = 3 + (l.size - 2) := by omega
                rw [this, Nat.mul_add, Nat.mul_comm (D i).card 3]
              omega
            have hfinal := Nat.mul_le_mul_right (distCardList D rest) hlin
            have eqR : distCard D * (Formula.node op l (.lit (i, x) pol)).size =
                (D i).card * (l.size + 1) * distCardList D rest := by
              simp only [Formula.size, hcard1]; ac_rfl
            omega
      · -- `|l| = 1`
        have hl1 : l.size = 1 := by have := l.size_pos; omega
        cases l with
        | node _ l₁ l₂ =>
          have := l₁.size_pos; have := l₂.size_pos; simp [Formula.size] at hl1; omega
        | lit v pol =>
          rcases v with ⟨i, x⟩
          by_cases hr2 : 2 ≤ r.size
          · -- Case 3: `|l| = 1` and `|r| ≥ 2`
            have hzero : r.varCount (i, x) = 0 := hlr (i, x) pol rfl
            obtain ⟨rest, hcard1, hcard2, hpeel⟩ :=
              sumRestrSize_peel_left_le D op i x pol r hadml hadmr hzero
            let D' := updateDist D i ((D i).next x pol op)
            have hadmR' : Admissible D' r :=
              admissible_updateDist_of_next pol op hadml hadmr hzero
            have hih := ih r.size (by omega) D' r rfl hr2 hmr hadmR'
            rcases (D i).peel_budget_quarter x pol op with ⟨hb1, hb2⟩
            have hmul_ih := Nat.mul_le_mul_left ((D i).multFactor pol op) hih
            have hcomb : 4 * sumRestrSize D (.node op (.lit (i, x) pol) r) ≤
                (4 * (D i).survCount + (D i).multFactor pol op * ((D i).next x pol op).card * r.size) *
                distCardList D rest := by
              have eqA : (D i).multFactor pol op * (4 * sumRestrSize D' r) =
                  4 * ((D i).multFactor pol op * sumRestrSize D' r) := by ac_rfl
              have eqB : (D i).multFactor pol op * (distCard D' * r.size) =
                  ((D i).multFactor pol op * ((D i).next x pol op).card * r.size) *
                  distCardList D rest := by rw [hcard2]; ac_rfl
              have eqC : 4 * ((D i).survCount * distCardList D rest) =
                  (4 * (D i).survCount) * distCardList D rest := by ac_rfl
              dsimp only [D'] at hmul_ih eqA eqB
              rw [Nat.add_mul]; omega
            have hlin : 4 * (D i).survCount +
                (D i).multFactor pol op * ((D i).next x pol op).card * r.size ≤
                (D i).card * (1 + r.size) := by
              have hr_split : r.size = 2 + (r.size - 2) := by omega
              rw [hr_split, Nat.mul_add]
              have htail := Nat.mul_le_mul_right (r.size - 2) hb1
              have hcard_mul : (D i).card * (1 + (2 + (r.size - 2))) =
                  3 * (D i).card + (D i).card * (r.size - 2) := by
                have : 1 + (2 + (r.size - 2)) = 3 + (r.size - 2) := by omega
                rw [this, Nat.mul_add, Nat.mul_comm (D i).card 3]
              omega
            have hfinal := Nat.mul_le_mul_right (distCardList D rest) hlin
            have eqR : distCard D * (Formula.node op (.lit (i, x) pol) r).size =
                (D i).card * (1 + r.size) * distCardList D rest := by
              simp only [Formula.size, hcard1]; ac_rfl
            omega
          · -- Case 2: `|l| = 1` and `|r| = 1`
            have hr1 : r.size = 1 := by have := r.size_pos; omega
            cases r with
            | node _ r₁ r₂ =>
              have := r₁.size_pos; have := r₂.size_pos; simp [Formula.size] at hr1; omega
            | lit v₂ pol₂ =>
              rcases v₂ with ⟨i₂, x₂⟩
              have hne : (i, x) ≠ (i₂, x₂) := by
                intro heq
                have hz := hlr (i, x) pol rfl
                rw [heq] at hz
                simp [Formula.varCount] at hz
              have hc := sumRestrSize_cherry_le_half D op i i₂ x x₂ pol pol₂ hne hadml hadmr
              simp only [Formula.size]
              omega

/-- Lemma 2 (Sharp 2/9-Shrinkage on `FULL^n`): for every locally-minimal formula `T`
    with `|T| ≥ 2`, `9 * sumRestrSize (fun _ => .full) T ≤ 2 * 6 ^ n * T.size`. -/
theorem sumRestrSize_full_le {n : Nat} :
    ∀ (s : Nat) (T : Formula (Fin n × Fin 3)),
      T.size = s → 2 ≤ T.size → LocalMin T →
      9 * sumRestrSize (fun _ => .full) T ≤ 2 * 6 ^ n * T.size := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro T hs hsz hmin
    let D : Fin n → BlockDist := fun _ => .full
    cases T with
    | lit _ _ => simp [Formula.size] at hsz
    | node op l r =>
      simp only [Formula.size] at hs hsz
      rcases hmin with ⟨hml, hmr, hlr, hrl⟩
      by_cases hl2 : 2 ≤ l.size
      · by_cases hr2 : 2 ≤ r.size
        · -- Case 1: `|l| ≥ 2` and `|r| ≥ 2`
          have h1 := ih l.size (by omega) l rfl hl2 hml
          have h2 := ih r.size (by omega) r rfl hr2 hmr
          have hnode := sumRestrSize_node_le (fun _ => .full) op l r
          simp only [Formula.size, Nat.mul_add]
          omega
        · -- Case 3 (mirror): `|l| ≥ 2` and `|r| = 1`
          have hr1 : r.size = 1 := by have := r.size_pos; omega
          cases r with
          | node _ r₁ r₂ =>
            have := r₁.size_pos; have := r₂.size_pos; simp [Formula.size] at hr1; omega
          | lit v pol =>
            rcases v with ⟨i, x⟩
            have hzero : l.varCount (i, x) = 0 := hrl (i, x) pol rfl
            obtain ⟨rest, hcard1, hcard2, hpeel⟩ :=
              sumRestrSize_peel_right_le D op l i x pol rfl (admissible_full l) hzero
            let D' := updateDist D i (BlockDist.full.next x pol op)
            have hadmL' : Admissible D' l :=
              admissible_updateDist_of_next pol op rfl (admissible_full l) hzero
            have hq := sumRestrSize_le_quarter l.size D' l rfl hl2 hml hadmL'
            have h6n : 6 ^ n = 6 * distCardList D rest := by
              rw [← distCard_full n]; exact hcard1
            have hD'card : distCard D' = 4 * distCardList D rest := by
              simpa [BlockDist.next, BlockDist.card, D, D'] using hcard2
            have hpeel' : sumRestrSize (fun _ => .full) (.node op l (.lit (i, x) pol)) ≤
                2 * distCardList D rest + sumRestrSize D' l := by
              simpa [D, BlockDist.survCount, BlockDist.multFactor] using hpeel
            -- Multiply by 9: `9 * sum ≤ 18 * R + 9 * sum'`, and `4 * sum' ≤ 4 * R * |l|`, so `sum' ≤ R * |l|`
            have hq' : sumRestrSize D' l ≤ distCardList D rest * l.size := by
              rw [hD'card] at hq
              have eq1 : 4 * distCardList D rest * l.size = 4 * (distCardList D rest * l.size) := by ac_rfl
              omega
            have hlin : 18 + 9 * l.size ≤ 12 * (l.size + 1) := by omega
            have hmul := Nat.mul_le_mul_right (distCardList D rest) hlin
            simp only [Formula.size, h6n]
            have eq1 : (18 + 9 * l.size) * distCardList D rest =
                18 * distCardList D rest + 9 * (distCardList D rest * l.size) := by
              rw [Nat.add_mul]; congr 1; ac_rfl
            have eq2 : 2 * (6 * distCardList D rest) * (l.size + 1) =
                12 * (l.size + 1) * distCardList D rest := by
              have h26 : 2 * 6 = 12 := rfl
              rw [← Nat.mul_assoc 2 6, h26]; ac_rfl
            omega
      · -- `|l| = 1`
        have hl1 : l.size = 1 := by have := l.size_pos; omega
        cases l with
        | node _ l₁ l₂ =>
          have := l₁.size_pos; have := l₂.size_pos; simp [Formula.size] at hl1; omega
        | lit v pol =>
          rcases v with ⟨i, x⟩
          by_cases hr2 : 2 ≤ r.size
          · -- Case 3: `|l| = 1` and `|r| ≥ 2`
            have hzero : r.varCount (i, x) = 0 := hlr (i, x) pol rfl
            obtain ⟨rest, hcard1, hcard2, hpeel⟩ :=
              sumRestrSize_peel_left_le D op i x pol r rfl (admissible_full r) hzero
            let D' := updateDist D i (BlockDist.full.next x pol op)
            have hadmR' : Admissible D' r :=
              admissible_updateDist_of_next pol op rfl (admissible_full r) hzero
            have hq := sumRestrSize_le_quarter r.size D' r rfl hr2 hmr hadmR'
            have h6n : 6 ^ n = 6 * distCardList D rest := by
              rw [← distCard_full n]; exact hcard1
            have hD'card : distCard D' = 4 * distCardList D rest := by
              simpa [BlockDist.next, BlockDist.card, D, D'] using hcard2
            have hpeel' : sumRestrSize (fun _ => .full) (.node op (.lit (i, x) pol) r) ≤
                2 * distCardList D rest + sumRestrSize D' r := by
              simpa [D, BlockDist.survCount, BlockDist.multFactor] using hpeel
            have hq' : sumRestrSize D' r ≤ distCardList D rest * r.size := by
              rw [hD'card] at hq
              have eq1 : 4 * distCardList D rest * r.size = 4 * (distCardList D rest * r.size) := by ac_rfl
              omega
            have hlin : 18 + 9 * r.size ≤ 12 * (1 + r.size) := by omega
            have hmul := Nat.mul_le_mul_right (distCardList D rest) hlin
            simp only [Formula.size, h6n]
            have eq1 : (18 + 9 * r.size) * distCardList D rest =
                18 * distCardList D rest + 9 * (distCardList D rest * r.size) := by
              rw [Nat.add_mul]; congr 1; ac_rfl
            have eq2 : 2 * (6 * distCardList D rest) * (1 + r.size) =
                12 * (1 + r.size) * distCardList D rest := by
              have h26 : 2 * 6 = 12 := rfl
              rw [← Nat.mul_assoc 2 6, h26]; ac_rfl
            omega
          · -- Case 2: `|l| = 1` and `|r| = 1`
            have hr1 : r.size = 1 := by have := r.size_pos; omega
            cases r with
            | node _ r₁ r₂ =>
              have := r₁.size_pos; have := r₂.size_pos; simp [Formula.size] at hr1; omega
            | lit v₂ pol₂ =>
              rcases v₂ with ⟨i₂, x₂⟩
              have hne : (i, x) ≠ (i₂, x₂) := by
                intro heq
                have hz := hlr (i, x) pol rfl
                rw [heq] at hz
                simp [Formula.varCount] at hz
              have hc := sumRestrSize_cherry_full_le op i i₂ x x₂ pol pol₂ hne
              simp only [Formula.size]
              have : 2 * 6 ^ n * (1 + 1) = 4 * 6 ^ n := by omega
              omega

/-! ## Theorem 1: Universal `9/2` Composition Lower Bound (`L` and `L_m`) -/

/-- Every balanced outcome in `BlockDist.full.outcomes` projects `maj3` to its unique free coordinate. -/
private theorem full_outcome_projects_maj3 (o : Fin 3 → Option Bool)
    (ho : o ∈ BlockDist.full.outcomes) :
    ∃ z : Fin 3, o z = none ∧
      ∀ b : Bool, maj3 (fun j => (o j).getD b) = b := by
  simp only [BlockDist.outcomes, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨⟨0, by decide⟩, rfl, fun b => by cases b <;> rfl⟩
  · refine ⟨⟨0, by decide⟩, rfl, fun b => by cases b <;> rfl⟩
  · refine ⟨⟨1, by decide⟩, rfl, fun b => by cases b <;> rfl⟩
  · refine ⟨⟨1, by decide⟩, rfl, fun b => by cases b <;> rfl⟩
  · refine ⟨⟨2, by decide⟩, rfl, fun b => by cases b <;> rfl⟩
  · refine ⟨⟨2, by decide⟩, rfl, fun b => by cases b <;> rfl⟩

/-- Any formula computing `comp f maj3` requires at least 2 leaves. -/
private theorem size_ge_two_of_comp_maj3 {n : Nat} {f : (Fin n → Bool) → Bool}
    {T : Formula (Fin (n * 3))} (hT : T.eval = comp f maj3) :
    2 ≤ T.size := by
  apply Classical.byContradiction
  intro hlt
  have h1 : T.size = 1 := by have := T.size_pos; omega
  cases T with
  | node _ l r => have := l.size_pos; have := r.size_pos; simp [Formula.size] at h1; omega
  | lit v pol =>
    -- A single literal `(v, pol)` flips when `v` flips, whereas `maj3` is insensitive to `v`
    -- when the other two bits in `v`'s block are both `false`.
    let iv := unBlockIdx3 v
    let i₀ : Fin n := iv.1
    let j₀ : Fin 3 := iv.2
    -- Any `env` with the two other coordinates of block `i₀` set to `false` has `maj3` constant `false` on block `i₀`!
    let e0 : Fin (n * 3) → Bool := fun x => false
    let e1 : Fin (n * 3) → Bool := Formula.updateEnv e0 v true
    have hmaj_eq : (fun i => maj3 (fun j => e0 (blockIdx i j))) =
        (fun i => maj3 (fun j => e1 (blockIdx i j))) := by
      funext i
      by_cases hi : i = i₀
      · subst hi
        have hblock : ∀ j : Fin 3, e1 (blockIdx i₀ j) = (j == j₀) := by
          intro j
          simp only [e1, e0, Formula.updateEnv]
          by_cases hj : j = j₀
          · subst hj
            have hv : blockIdx i₀ j₀ = v := blockIdx_unBlockIdx3 v
            simp [hv]
          · have hne : blockIdx i₀ j ≠ v := by
              intro heq
              have := congrArg unBlockIdx3 heq
              rw [unBlockIdx3_blockIdx] at this
              exact hj (congrArg Prod.snd this)
            simp [hne, hj]
        simp only [maj3, e0, hblock]
        rcases fin3_eq j₀ with hj0 | hj0 | hj0 <;> rw [hj0] <;> rfl
      · congr 1; funext j
        have hne : blockIdx i j ≠ v := by
          intro heq
          have := congrArg unBlockIdx3 heq
          rw [unBlockIdx3_blockIdx] at this
          exact hi (congrArg Prod.fst this)
        simp [e1, Formula.updateEnv, hne]
    have hc0 : comp f maj3 e0 = comp f maj3 e1 := by
      simp only [comp, hmaj_eq]
    have ht0 : (Formula.lit v pol).eval e0 = (Formula.lit v pol).eval e1 := by
      rw [hT]; exact hc0
    have hflip : (Formula.lit v pol).eval e0 ≠ (Formula.lit v pol).eval e1 := by
      simp [Formula.eval, e0, e1, Formula.updateEnv]
      cases pol <;> decide
    exact hflip ht0

/-- Generic lower bound helper for `sumOverBlocks` when every full outcome satisfies `F ρ ≥ m`. -/
private theorem sumOverBlocks_ge_of_forall {n : Nat} (xs : List (Fin n))
    (base : Fin n × Fin 3 → Option Bool) (m : Nat)
    (F : (Fin n × Fin 3 → Option Bool) → Nat)
    (hge : ∀ ρ, (∀ k ∈ xs, (fun j => ρ (k, j)) ∈ BlockDist.full.outcomes) →
                (∀ k, k ∉ xs → ∀ j, ρ (k, j) = base (k, j)) → m ≤ F ρ) :
    6 ^ xs.length * m ≤ sumOverBlocks (fun _ => .full) xs base F := by
  induction xs generalizing base with
  | nil =>
    simp only [List.length_nil, Nat.pow_zero, Nat.one_mul, sumOverBlocks]
    exact hge base (fun _ h => by cases h) (fun _ _ _ => rfl)
  | cons i rest ih =>
    simp only [List.length_cons, Nat.pow_succ, sumOverBlocks]
    have hstep : ∀ o ∈ BlockDist.full.outcomes,
        6 ^ rest.length * m ≤ sumOverBlocks (fun _ => .full) rest (updateBlock base i o) F := by
      intro o ho
      apply ih (updateBlock base i o)
      intro ρ hrest hbase
      apply hge ρ
      · intro k hk
        cases List.mem_cons.mp hk with
        | inl hki =>
          subst hki
          by_cases hkr : k ∈ rest
          · exact hrest k hkr
          · have : (fun j => ρ (k, j)) = o := funext fun j => by
              rw [hbase k hkr j]; simp [updateBlock]
            rw [this]; exact ho
        | inr hmem => exact hrest k hmem
      · intro k hkn j
        have hki : k ≠ i := fun h => hkn (h ▸ List.mem_cons_self)
        have hkr : k ∉ rest := fun h => hkn (List.mem_cons_of_mem i h)
        rw [hbase k hkr j]
        simp [updateBlock, hki]
    have hsum_le : ∀ (ys : List (Fin 3 → Option Bool)) (c : Nat) (g : (Fin 3 → Option Bool) → Nat),
        (∀ y ∈ ys, c ≤ g y) → ys.length * c ≤ (ys.map g).sum := by
      intro ys c g h; induction ys with
      | nil => simp
      | cons a as ihy =>
        simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
        have h1 := h a List.mem_cons_self
        have h2 := ihy (fun y hy => h y (List.mem_cons_of_mem a hy))
        omega
    have h6 := hsum_le BlockDist.full.outcomes (6 ^ rest.length * m)
      (fun o => sumOverBlocks (fun _ => .full) rest (updateBlock base i o) F) hstep
    simp only [BlockDist.outcomes_length, BlockDist.card] at h6
    have eq1 : 6 ^ rest.length * 6 * m = 6 * (6 ^ rest.length * m) := by ac_rfl
    omega

/-- Theorem 1 (Non-Monotone): For every non-constant Boolean function `f : {0,1}^n → {0,1}`,
    `L(f ◇ MAJ_3) ≥ (9/2) L(f)`, stated in pure `Nat` as `9 * L(f) ≤ 2 * L(f ◇ MAJ_3)`. -/
theorem formulaSize_comp_maj3_ge {n : Nat} (f : (Fin n → Bool) → Bool)
    (hnc : ¬ IsConstant f) :
    9 * formulaSize f ≤ 2 * formulaSize (comp f maj3) := by
  have hn : 0 < n := by
    apply Classical.byContradiction
    intro h0
    have hn0 : n = 0 := by omega
    subst hn0
    apply hnc
    refine ⟨f (fun i => Fin.elim0 i), fun env => ?_⟩
    congr 1; funext i; exact Fin.elim0 i
  have hhas : HasFormula (comp f maj3) := hasFormula_fin (by omega) (comp f maj3)
  rcases exists_min_formula hhas with ⟨T, hTev, hTsz⟩
  have hnc_comp : ¬ IsConstant (comp f maj3) := comp_maj3_not_const hnc
  have hminT : LocalMin T := localMin_of_min_formula hnc_comp hTev hTsz
  have hsz2 : 2 ≤ T.size := size_ge_two_of_comp_maj3 hTev
  -- Map `T` from `Fin (n * 3)` to `Fin n × Fin 3`
  let T' : Formula (Fin n × Fin 3) := T.mapVars unBlockIdx3
  have hT'sz : T'.size = T.size := Formula.size_mapVars unBlockIdx3 T
  have hT'min : LocalMin T' := localMin_mapVars_of_inj unBlockIdx3_inj hminT
  -- Upper bound from Lemma 2
  have hupper : 9 * sumRestrSize (fun _ => .full) T' ≤ 2 * 6 ^ n * T.size := by
    rw [← hT'sz]
    exact sumRestrSize_full_le T'.size T' rfl (by omega) hT'min
  -- Lower bound: every full outcome projects `T'` to a formula computing `f`
  have hlower : 6 ^ n * formulaSize f ≤ sumRestrSize (fun _ => .full) T' := by
    unfold sumRestrSize
    have h0 : 6 ^ (List.finRange n).length * formulaSize f ≤
        sumOverBlocks (fun _ => .full) (List.finRange n) (fun _ => none) (fun ρ => T'.restrSize ρ) := by
      apply sumOverBlocks_ge_of_forall (List.finRange n) (fun _ => none) (formulaSize f)
      intro ρ hfull _
      have hproj : ∀ i : Fin n, ∃ z : Fin 3, ρ (i, z) = none ∧
          ∀ b : Bool, maj3 (fun j => (ρ (i, j)).getD b) = b :=
        fun i => full_outcome_projects_maj3 (fun j => ρ (i, j)) (hfull i (List.mem_finRange i))
      have hT'_eval : ∀ (env : Fin n → Bool),
          T'.eval (Formula.applyAssign ρ (fun p => env p.1)) = f env := by
        intro env
        simp only [T', Formula.eval_mapVars]
        have hT_on : T.eval (fun x => Formula.applyAssign ρ (fun p => env p.1) (unBlockIdx3 x)) =
            comp f maj3 (fun x => Formula.applyAssign ρ (fun p => env p.1) (unBlockIdx3 x)) :=
          congrFun hTev _
        rw [hT_on]
        simp only [comp]
        congr 1; funext i
        rcases hproj i with ⟨_, _, hmaj⟩
        have hblock : (fun j => Formula.applyAssign ρ (fun p => env p.1) (unBlockIdx3 (blockIdx i j))) =
            (fun j => (ρ (i, j)).getD (env i)) := by
          funext j
          simp [Formula.applyAssign, unBlockIdx3_blockIdx]
        rw [hblock]
        exact hmaj (env i)
      cases hres : T'.restrict ρ with
      | inl b =>
        exfalso; apply hnc
        refine ⟨b, fun env => ?_⟩
        have h1 := Formula.eval_restrict ρ T' (fun p => env p.1)
        rw [hres] at h1
        rw [← hT'_eval env, ← h1]
      | inr R =>
        simp only [Formula.restrSize, hres, Formula.sumSize]
        let Rf : Formula (Fin n) := R.mapVars Prod.fst
        have hRf_ev : Rf.eval = f := by
          funext env
          simp only [Rf, Formula.eval_mapVars]
          have h1 := Formula.eval_restrict ρ T' (fun p => env p.1)
          rw [hres] at h1
          dsimp only at h1
          rw [h1, hT'_eval env]
        have hRf_le := formulaSize_le Rf hRf_ev
        simpa [Rf] using hRf_le
    simpa only [List.length_finRange] using h0
  -- Chain `9 * 6^n * formulaSize f ≤ 9 * sumRestrSize ≤ 2 * 6^n * T.size` and cancel `6^n > 0`
  have hchain : 6 ^ n * (9 * formulaSize f) ≤ 6 ^ n * (2 * T.size) := by
    have h9l := Nat.mul_le_mul_left 9 hlower
    have eq1 : 6 ^ n * (9 * formulaSize f) = 9 * (6 ^ n * formulaSize f) := by ac_rfl
    have eq2 : 6 ^ n * (2 * T.size) = 2 * 6 ^ n * T.size := by ac_rfl
    omega
  have hpos6 : 0 < 6 ^ n := Nat.pow_pos (by decide)
  rw [← hTsz]
  exact Nat.le_of_mul_le_mul_left hchain hpos6

/-- Theorem 1 (Monotone): For every non-constant monotone Boolean function `f : {0,1}^n → {0,1}`,
    `L_m(f ◇ MAJ_3) ≥ (9/2) L_m(f)`, stated in pure `Nat` as `9 * L_m(f) ≤ 2 * L_m(f ◇ MAJ_3)`. -/
theorem monoFormulaSize_comp_maj3_ge {n : Nat} (f : (Fin n → Bool) → Bool)
    (hmono : IsMonotoneFn f) (hnc : ¬ IsConstant f) :
    9 * monoFormulaSize f ≤ 2 * monoFormulaSize (comp f maj3) := by
  have hnc_comp : ¬ IsConstant (comp f maj3) := comp_maj3_not_const hnc
  have hmono_comp : IsMonotoneFn (comp f maj3) := comp_isMonotone hmono maj3_isMonotone
  have hhas : HasMonoFormula (comp f maj3) := hasMonoFormula_fin (comp f maj3) hmono_comp hnc_comp
  rcases exists_min_mono_formula hhas with ⟨T, hTmono, hTev, hTsz⟩
  have hminT : LocalMin T := localMin_of_min_mono_formula hnc_comp hTmono hTev hTsz
  have hsz2 : 2 ≤ T.size := size_ge_two_of_comp_maj3 hTev
  let T' : Formula (Fin n × Fin 3) := T.mapVars unBlockIdx3
  have hT'sz : T'.size = T.size := Formula.size_mapVars unBlockIdx3 T
  have hT'min : LocalMin T' := localMin_mapVars_of_inj unBlockIdx3_inj hminT
  have hT'mono : T'.IsMonotone := Formula.isMonotone_mapVars unBlockIdx3 hTmono
  have hupper : 9 * sumRestrSize (fun _ => .full) T' ≤ 2 * 6 ^ n * T.size := by
    rw [← hT'sz]
    exact sumRestrSize_full_le T'.size T' rfl (by omega) hT'min
  have hlower : 6 ^ n * monoFormulaSize f ≤ sumRestrSize (fun _ => .full) T' := by
    unfold sumRestrSize
    have h0 : 6 ^ (List.finRange n).length * monoFormulaSize f ≤
        sumOverBlocks (fun _ => .full) (List.finRange n) (fun _ => none) (fun ρ => T'.restrSize ρ) := by
      apply sumOverBlocks_ge_of_forall (List.finRange n) (fun _ => none) (monoFormulaSize f)
      intro ρ hfull _
      have hproj : ∀ i : Fin n, ∃ z : Fin 3, ρ (i, z) = none ∧
          ∀ b : Bool, maj3 (fun j => (ρ (i, j)).getD b) = b :=
        fun i => full_outcome_projects_maj3 (fun j => ρ (i, j)) (hfull i (List.mem_finRange i))
      have hT'_eval : ∀ (env : Fin n → Bool),
          T'.eval (Formula.applyAssign ρ (fun p => env p.1)) = f env := by
        intro env
        simp only [T', Formula.eval_mapVars]
        have hT_on : T.eval (fun x => Formula.applyAssign ρ (fun p => env p.1) (unBlockIdx3 x)) =
            comp f maj3 (fun x => Formula.applyAssign ρ (fun p => env p.1) (unBlockIdx3 x)) :=
          congrFun hTev _
        rw [hT_on]
        simp only [comp]
        congr 1; funext i
        rcases hproj i with ⟨_, _, hmaj⟩
        have hblock : (fun j => Formula.applyAssign ρ (fun p => env p.1) (unBlockIdx3 (blockIdx i j))) =
            (fun j => (ρ (i, j)).getD (env i)) := by
          funext j; simp [Formula.applyAssign, unBlockIdx3_blockIdx]
        rw [hblock]; exact hmaj (env i)
      cases hres : T'.restrict ρ with
      | inl b =>
        exfalso; apply hnc
        refine ⟨b, fun env => ?_⟩
        have h1 := Formula.eval_restrict ρ T' (fun p => env p.1)
        rw [hres] at h1
        rw [← hT'_eval env, ← h1]
      | inr R =>
        simp only [Formula.restrSize, hres, Formula.sumSize]
        have hRmono : R.IsMonotone := Formula.isMonotone_restrict ρ hT'mono hres
        let Rf : Formula (Fin n) := R.mapVars Prod.fst
        have hRf_mono : Rf.IsMonotone := Formula.isMonotone_mapVars Prod.fst hRmono
        have hRf_ev : Rf.eval = f := by
          funext env
          simp only [Rf, Formula.eval_mapVars]
          have h1 := Formula.eval_restrict ρ T' (fun p => env p.1)
          rw [hres] at h1
          dsimp only at h1
          rw [h1, hT'_eval env]
        have hRf_le := monoFormulaSize_le Rf hRf_mono hRf_ev
        simpa [Rf] using hRf_le
    simpa only [List.length_finRange] using h0
  have hchain : 6 ^ n * (9 * monoFormulaSize f) ≤ 6 ^ n * (2 * T.size) := by
    have h9l := Nat.mul_le_mul_left 9 hlower
    have eq1 : 6 ^ n * (9 * monoFormulaSize f) = 9 * (6 ^ n * monoFormulaSize f) := by ac_rfl
    have eq2 : 6 ^ n * (2 * T.size) = 2 * 6 ^ n * T.size := by ac_rfl
    omega
  have hpos6 : 0 < 6 ^ n := Nat.pow_pos (by decide)
  rw [← hTsz]
  exact Nat.le_of_mul_le_mul_left hchain hpos6

end RecMaj3Shrinkage
