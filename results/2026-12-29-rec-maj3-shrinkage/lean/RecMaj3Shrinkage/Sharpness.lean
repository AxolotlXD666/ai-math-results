module

public import RecMaj3Shrinkage.Shrinkage

@[expose] public section

namespace RecMaj3Shrinkage

/-- Single-block 3-leaf monotone gadget `A_i = u_i ∨ (v_i ∧ w_i)` on block `i`. -/
def gadgetA {k : Nat} (i : Fin k) : Formula (Fin k × Fin 3) :=
  .node .or (.lit (i, ⟨0, by decide⟩) true)
            (.node .and (.lit (i, ⟨1, by decide⟩) true) (.lit (i, ⟨2, by decide⟩) true))

/-- Prefix conjunction `⋀_{r=0}^m A_r` on `Fin k × Fin 3`. -/
def tkSub (k : Nat) : (m : Nat) → m < k → Formula (Fin k × Fin 3)
  | 0, hm => gadgetA ⟨0, hm⟩
  | m + 1, hm => .node .and (tkSub k m (by omega)) (gadgetA ⟨m + 1, hm⟩)

/-- Sharpness witness family `T_k = ⋀_{i=0}^{k-1} (u_i ∨ (v_i ∧ w_i))` of size `3k` (`k ≥ 1`). -/
def Tk (k : Nat) (hk : 1 ≤ k) : Formula (Fin k × Fin 3) :=
  tkSub k (k - 1) (by omega)

theorem gadgetA_size {k : Nat} (i : Fin k) : (gadgetA i).size = 3 := rfl

theorem gadgetA_isMonotone {k : Nat} (i : Fin k) : (gadgetA i).IsMonotone := ⟨rfl, rfl, rfl⟩

theorem gadgetA_localMin {k : Nat} (i : Fin k) : LocalMin (gadgetA i) := by
  refine ⟨trivial, ⟨trivial, trivial, ?_, ?_⟩, ?_, ?_⟩
  · intro v pol h; cases h; simp [Formula.varCount]
  · intro v pol h; cases h; simp [Formula.varCount]
  · intro v pol h; cases h; simp [Formula.varCount]
  · intro v pol h; cases h

theorem tkSub_size (k : Nat) (m : Nat) (hm : m < k) :
    (tkSub k m hm).size = 3 * (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [tkSub, Formula.size, gadgetA_size, ih (by omega)]
    omega

theorem Tk_size (k : Nat) (hk : 1 ≤ k) : (Tk k hk).size = 3 * k := by
  unfold Tk
  rw [tkSub_size]
  omega

theorem tkSub_isMonotone (k : Nat) (m : Nat) (hm : m < k) :
    (tkSub k m hm).IsMonotone := by
  induction m with
  | zero => exact gadgetA_isMonotone _
  | succ m ih => exact ⟨ih (by omega), gadgetA_isMonotone _⟩

theorem Tk_isMonotone (k : Nat) (hk : 1 ≤ k) : (Tk k hk).IsMonotone :=
  tkSub_isMonotone k (k - 1) (by omega)

theorem tkSub_localMin (k : Nat) (m : Nat) (hm : m < k) :
    LocalMin (tkSub k m hm) := by
  induction m with
  | zero => exact gadgetA_localMin _
  | succ m ih =>
    refine ⟨ih (by omega), gadgetA_localMin _, ?_, ?_⟩
    · intro v pol h
      cases m with
      | zero => simp [tkSub, gadgetA] at h
      | succ m' => simp [tkSub] at h
    · intro v pol h
      simp [gadgetA] at h

theorem Tk_localMin (k : Nat) (hk : 1 ≤ k) : LocalMin (Tk k hk) :=
  tkSub_localMin k (k - 1) (by omega)

/-- Under any balanced `FULL` outcome on block `i`, `gadgetA i` never collapses to `false`. -/
theorem gadgetA_never_false {k : Nat} (i : Fin k) (ρ : Fin k × Fin 3 → Option Bool)
    (hfull : (fun j => ρ (i, j)) ∈ BlockDist.full.outcomes) :
    (gadgetA i).restrict ρ ≠ .inl false := by
  simp only [BlockDist.outcomes, List.mem_cons, List.not_mem_nil, or_false] at hfull
  have h0 : ρ (i, ⟨0, by decide⟩) = (fun j => ρ (i, j)) ⟨0, by decide⟩ := rfl
  have h1 : ρ (i, ⟨1, by decide⟩) = (fun j => ρ (i, j)) ⟨1, by decide⟩ := rfl
  have h2 : ρ (i, ⟨2, by decide⟩) = (fun j => ρ (i, j)) ⟨2, by decide⟩ := rfl
  simp only [gadgetA, Formula.restrict]
  rw [h0, h1, h2]
  rcases hfull with h | h | h | h | h | h <;>
    rw [h] <;> simp [mkTriple, Formula.evalLit, GateOp.absorb, GateOp.eval]

theorem tkSub_never_false {k : Nat} (m : Nat) (hm : m < k) (ρ : Fin k × Fin 3 → Option Bool)
    (hfull : ∀ i : Fin k, (fun j => ρ (i, j)) ∈ BlockDist.full.outcomes) :
    (tkSub k m hm).restrict ρ ≠ .inl false := by
  induction m with
  | zero => exact gadgetA_never_false ⟨0, hm⟩ ρ (hfull _)
  | succ m ih =>
    have hl := ih (by omega)
    have hr := gadgetA_never_false ⟨m + 1, hm⟩ ρ (hfull _)
    simp only [tkSub, Formula.restrict]
    cases h1 : (tkSub k m (by omega)).restrict ρ with
    | inl b =>
      have hb : b = true := by cases b with | false => exact absurd h1 hl | true => rfl
      subst hb
      cases h2 : (gadgetA ⟨m + 1, hm⟩).restrict ρ with
      | inl c =>
        have hc : c = true := by cases c with | false => exact absurd h2 hr | true => rfl
        subst hc; simp [GateOp.eval]
      | inr r' => simp [GateOp.absorb]
    | inr l' =>
      cases h2 : (gadgetA ⟨m + 1, hm⟩).restrict ρ with
      | inl c =>
        have hc : c = true := by cases c with | false => exact absurd h2 hr | true => rfl
        subst hc; simp [GateOp.absorb]
      | inr r' => simp

/-- Exact additivity of `restrSize` at an `AND` gate when neither branch collapses to `false`. -/
theorem restrSize_and_eq_of_ne_false {α : Type} (l r : Formula α) (ρ : α → Option Bool)
    (hl : l.restrict ρ ≠ .inl false) (hr : r.restrict ρ ≠ .inl false) :
    (Formula.node .and l r).restrSize ρ = l.restrSize ρ + r.restrSize ρ := by
  simp only [Formula.restrSize, Formula.restrict]
  cases h1 : l.restrict ρ with
  | inl b =>
    have hb : b = true := by cases b with | false => exact absurd h1 hl | true => rfl
    subst hb
    cases h2 : r.restrict ρ with
    | inl c =>
      have hc : c = true := by cases c with | false => exact absurd h2 hr | true => rfl
      subst hc; rfl
    | inr r' => simp [GateOp.absorb, Formula.sumSize]
  | inr l' =>
    cases h2 : r.restrict ρ with
    | inl c =>
      have hc : c = true := by cases c with | false => exact absurd h2 hr | true => rfl
      subst hc; simp [GateOp.absorb, Formula.sumSize]
    | inr r' => simp [Formula.sumSize, Formula.size]

/-- Helper: `sumOverBlocks` congruence restricted to outcomes in `FULL^xs`. -/
private theorem sumOverBlocks_full_congr {k : Nat} (xs : List (Fin k))
    (base : Fin k × Fin 3 → Option Bool)
    (F G : (Fin k × Fin 3 → Option Bool) → Nat)
    (h : ∀ ρ, (∀ i ∈ xs, (fun j => ρ (i, j)) ∈ BlockDist.full.outcomes) →
              (∀ i, i ∉ xs → ∀ j, ρ (i, j) = base (i, j)) → F ρ = G ρ) :
    sumOverBlocks (fun _ => .full) xs base F = sumOverBlocks (fun _ => .full) xs base G := by
  induction xs generalizing base with
  | nil => exact h base (fun _ hm => by cases hm) (fun _ _ _ => rfl)
  | cons i rest ih =>
    simp only [sumOverBlocks]
    have hmap : ∀ (ys : List (Fin 3 → Option Bool)) (f g : (Fin 3 → Option Bool) → Nat),
        (∀ o ∈ ys, f o = g o) → (ys.map f).sum = (ys.map g).sum := by
      intro ys f g hfg; induction ys with
      | nil => rfl
      | cons a as ihy =>
        simp only [List.map_cons, List.sum_cons, hfg a List.mem_cons_self,
          ihy (fun y hy => hfg y (List.mem_cons_of_mem a hy))]
    apply hmap
    intro o ho
    apply ih (updateBlock base i o)
    intro ρ hrest hbase
    apply h ρ
    · intro r hr
      cases List.mem_cons.mp hr with
      | inl hri =>
        subst hri
        by_cases hrr : r ∈ rest
        · exact hrest r hrr
        · have : (fun j => ρ (r, j)) = o := funext fun j => by
            rw [hbase r hrr j]; simp [updateBlock]
          rw [this]; exact ho
      | inr hmem => exact hrest r hmem
    · intro r hrn j
      have hri : r ≠ i := fun heq => hrn (heq ▸ List.mem_cons_self)
      have hrr : r ∉ rest := fun heq => hrn (List.mem_cons_of_mem i heq)
      rw [hbase r hrr j]
      simp [updateBlock, hri]

/-- Exact sum for a single gadget `A_i` under `FULL^k`: `sumRestrSize full (gadgetA i) = 4 * 6^(k-1)`. -/
theorem sumRestrSize_gadgetA {k : Nat} (hk : 1 ≤ k) (i : Fin k) :
    sumRestrSize (fun _ => .full) (gadgetA i) = 4 * 6 ^ (k - 1) := by
  let D : Fin k → BlockDist := fun _ => .full
  obtain ⟨rest, hp, hni, _⟩ :=
    exists_perm_cons_of_mem (List.mem_finRange i) (List.nodup_finRange k)
  have hlen : rest.length = k - 1 := by
    have := hp.length_eq
    simp only [List.length_finRange, List.length_cons] at this
    omega
  have hcard : distCardList D rest = 6 ^ (k - 1) := by
    rw [distCardList_full rest, hlen]
  change sumRestrSize D (gadgetA i) = 4 * 6 ^ (k - 1)
  unfold sumRestrSize
  rw [sumOverBlocks_perm D hp (List.nodup_finRange k)]
  simp only [sumOverBlocks, D]
  have hinner : ∀ o,
      sumOverBlocks D rest (updateBlock (fun _ => none) i o) (fun ρ => (gadgetA i).restrSize ρ) =
      6 ^ (k - 1) * (gadgetA i).restrSize (updateBlock (fun _ => none) i o) := by
    intro o
    rw [sumOverBlocks_indep D rest, hcard]
    intro ρ₁ ρ₂ hagree
    apply Formula.restrSize_congr (gadgetA i)
    intro ⟨r, j⟩ hpos
    have hri : r = i := by
      simp only [gadgetA, Formula.varCount] at hpos
      apply Classical.byContradiction
      intro hne
      have hne' : i ≠ r := Ne.symm hne
      simp [hne'] at hpos
    subst hri
    exact hagree r j hni
  have hmap : (BlockDist.full.outcomes.map fun o =>
      sumOverBlocks D rest (updateBlock (fun _ => none) i o) (fun ρ => (gadgetA i).restrSize ρ)) =
      (BlockDist.full.outcomes.map fun o =>
        6 ^ (k - 1) * (gadgetA i).restrSize (updateBlock (fun _ => none) i o)) := by
    congr 1; funext o; exact hinner o
  rw [hmap]
  have hfac : ∀ (xs : List (Fin 3 → Option Bool)) (c : Nat) (f : (Fin 3 → Option Bool) → Nat),
      (xs.map fun o => c * f o).sum = c * (xs.map f).sum := by
    intro xs c f; induction xs with
    | nil => simp
    | cons a as ih => simp [ih, Nat.mul_add]
  rw [hfac]
  have h4 : (BlockDist.full.outcomes.map fun o =>
      (gadgetA i).restrSize (updateBlock (fun _ => none) i o)).sum = 4 := by
    simp [BlockDist.outcomes, gadgetA, Formula.restrSize, Formula.restrict, Formula.sumSize,
      Formula.size, updateBlock, mkTriple, Formula.evalLit, GateOp.absorb, GateOp.eval]
  rw [h4, Nat.mul_comm]

theorem sumRestrSize_tkSub {k : Nat} (hk : 1 ≤ k) (m : Nat) (hm : m < k) :
    sumRestrSize (fun _ => .full) (tkSub k m hm) = (m + 1) * (4 * 6 ^ (k - 1)) := by
  induction m with
  | zero =>
    simp only [tkSub, Nat.zero_add, Nat.one_mul]
    exact sumRestrSize_gadgetA hk ⟨0, hm⟩
  | succ m ih =>
    have heq : sumRestrSize (fun _ => .full) (tkSub k (m + 1) hm) =
        sumRestrSize (fun _ => .full) (tkSub k m (by omega)) +
        sumRestrSize (fun _ => .full) (gadgetA ⟨m + 1, hm⟩) := by
      unfold sumRestrSize
      rw [← sumOverBlocks_add]
      apply sumOverBlocks_full_congr
      intro ρ hfull _
      have hfa : ∀ i : Fin k, (fun j => ρ (i, j)) ∈ BlockDist.full.outcomes :=
        fun i => hfull i (List.mem_finRange i)
      exact restrSize_and_eq_of_ne_false (tkSub k m (by omega)) (gadgetA ⟨m + 1, hm⟩) ρ
        (tkSub_never_false m (by omega) ρ hfa)
        (gadgetA_never_false ⟨m + 1, hm⟩ ρ (hfa _))
    rw [heq, ih (by omega), sumRestrSize_gadgetA hk ⟨m + 1, hm⟩]
    rw [Nat.add_mul (m + 1) 1, Nat.one_mul]

/-- Theorem 2 (Exact Sharpness of Lemma 2): The monotone read-once formula `T_k` (`|T_k| = 3k`)
    attains exact equality `9 * sumRestrSize full (Tk k) = 2 * 6^k * (Tk k).size` for all `k ≥ 1`. -/
theorem sharpness_Tk_exact (k : Nat) (hk : 1 ≤ k) :
    9 * sumRestrSize (fun _ => .full) (Tk k hk) = 2 * 6 ^ k * (Tk k hk).size := by
  unfold Tk
  rw [sumRestrSize_tkSub hk (k - 1) (by omega), tkSub_size]
  have hk1 : k - 1 + 1 = k := by omega
  rw [hk1]
  have hpow : 6 ^ k = 6 * 6 ^ (k - 1) := by
    have h1 : 6 ^ (k - 1 + 1) = 6 ^ (k - 1) * 6 := Nat.pow_succ 6 (k - 1)
    rw [hk1] at h1
    rw [h1, Nat.mul_comm]
  rw [hpow]
  have h94 : 9 * 4 = 36 := rfl
  have h263 : 2 * 6 * 3 = 36 := rfl
  have lhs_eq : 9 * (k * (4 * 6 ^ (k - 1))) = 36 * (k * 6 ^ (k - 1)) := by
    rw [← h94]; ac_rfl
  have rhs_eq : 2 * (6 * 6 ^ (k - 1)) * (3 * k) = 36 * (k * 6 ^ (k - 1)) := by
    rw [← h263]; ac_rfl
  omega

end RecMaj3Shrinkage
