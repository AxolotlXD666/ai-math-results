module

public import RecMaj3Shrinkage.LocalMin

@[expose] public section

namespace RecMaj3Shrinkage

/-- Construct a 3-entry partial assignment on `Fin 3`. -/
def mkTriple (a b c : Option Bool) : Fin 3 → Option Bool
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

@[simp] theorem mkTriple_0 (a b c : Option Bool) : mkTriple a b c ⟨0, by decide⟩ = a := rfl
@[simp] theorem mkTriple_1 (a b c : Option Bool) : mkTriple a b c ⟨1, by decide⟩ = b := rfl
@[simp] theorem mkTriple_2 (a b c : Option Bool) : mkTriple a b c ⟨2, by decide⟩ = c := rfl

theorem fin3_eq (x : Fin 3) :
    x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr rfl)

/-- Closed 5-type block distribution family on a 3-variable block `Fin 3`. -/
inductive BlockDist where
  | full
  | cond (ban : Fin 3) (bit : Bool)
  | single (keep : Fin 3)
  | const (keep : Fin 3) (b : Bool)
  | dead
  deriving DecidableEq, Repr

namespace BlockDist

/-- Allowed coordinates inside the block for formulas admissible under `bd`. -/
def allowed : BlockDist → Fin 3 → Bool
  | .full, _ => true
  | .cond ban _, j => j != ban
  | .single keep, j => j == keep
  | .const keep _, j => j == keep
  | .dead, _ => false

/-- Finite uniform sample space `Ω(bd)` as a list of partial assignments on `Fin 3`. -/
def outcomes : BlockDist → List (Fin 3 → Option Bool)
  | .full =>
    [ mkTriple none (some false) (some true)
    , mkTriple none (some true) (some false)
    , mkTriple (some false) none (some true)
    , mkTriple (some true) none (some false)
    , mkTriple (some false) (some true) none
    , mkTriple (some true) (some false) none ]
  | .cond ⟨0, _⟩ bit =>
    [ mkTriple (some bit) (some false) (some true)
    , mkTriple (some bit) (some true) (some false)
    , mkTriple (some bit) none (some bit)
    , mkTriple (some bit) (some bit) none ]
  | .cond ⟨1, _⟩ bit =>
    [ mkTriple (some false) (some bit) (some true)
    , mkTriple (some true) (some bit) (some false)
    , mkTriple none (some bit) (some bit)
    , mkTriple (some bit) (some bit) none ]
  | .cond ⟨2, _⟩ bit =>
    [ mkTriple (some false) (some true) (some bit)
    , mkTriple (some true) (some false) (some bit)
    , mkTriple none (some bit) (some bit)
    , mkTriple (some bit) none (some bit) ]
  | .single ⟨0, _⟩ =>
    [ mkTriple none (some false) (some false)
    , mkTriple (some false) (some false) (some false)
    , mkTriple (some true) (some false) (some false) ]
  | .single ⟨1, _⟩ =>
    [ mkTriple (some false) none (some false)
    , mkTriple (some false) (some false) (some false)
    , mkTriple (some false) (some true) (some false) ]
  | .single ⟨2, _⟩ =>
    [ mkTriple (some false) (some false) none
    , mkTriple (some false) (some false) (some false)
    , mkTriple (some false) (some false) (some true) ]
  | .const ⟨0, _⟩ b => [mkTriple (some b) (some false) (some false)]
  | .const ⟨1, _⟩ b => [mkTriple (some false) (some b) (some false)]
  | .const ⟨2, _⟩ b => [mkTriple (some false) (some false) (some b)]
  | .dead => [mkTriple (some false) (some false) (some false)]

/-- Cardinality `|Ω(bd)|` of each block distribution. -/
def card : BlockDist → Nat
  | .full => 6
  | .cond _ _ => 4
  | .single _ => 3
  | .const _ _ => 1
  | .dead => 1

@[simp] theorem outcomes_length (bd : BlockDist) : bd.outcomes.length = bd.card := by
  cases bd with
  | full => rfl
  | cond ban bit => rcases fin3_eq ban with rfl | rfl | rfl <;> rfl
  | single keep => rcases fin3_eq keep with rfl | rfl | rfl <;> rfl
  | const keep b => rcases fin3_eq keep with rfl | rfl | rfl <;> rfl
  | dead => rfl

theorem card_pos (bd : BlockDist) : 0 < bd.card := by
  cases bd <;> simp [card]

/-- The unique remaining index in `Fin 3 \ {a, b}` when `a ≠ b`. -/
def otherThird (a b : Fin 3) : Fin 3 :=
  match a.val, b.val with
  | 0, 1 => ⟨2, by decide⟩
  | 1, 0 => ⟨2, by decide⟩
  | 0, 2 => ⟨1, by decide⟩
  | 2, 0 => ⟨1, by decide⟩
  | 1, 2 => ⟨0, by decide⟩
  | 2, 1 => ⟨0, by decide⟩
  | _, _ => ⟨0, by decide⟩

/-- The unique absorbing input value of variable `x` for literal `(x, pol)` under gate `op`. -/
@[inline] def absorbInput (pol : Bool) (op : GateOp) : Bool :=
  if pol then op.absorb else !op.absorb

/-- Conditioned next block distribution after peeling literal `(x, pol)` under gate `op`. -/
def next (bd : BlockDist) (x : Fin 3) (pol : Bool) (op : GateOp) : BlockDist :=
  let absV := absorbInput pol op
  match bd with
  | .full => .cond x absV
  | .cond ban bit =>
    let rem := otherThird ban x
    if absV == bit then .const rem bit else .single rem
  | .single _ => .dead
  | .const _ _ => .dead
  | .dead => .dead

/-- Number of outcomes in `Ω(bd)` where `x` is left unassigned (`none`). -/
def survCount : BlockDist → Nat
  | .full => 2
  | .cond _ _ => 1
  | .single _ => 1
  | .const _ _ => 0
  | .dead => 0

/-- Multiplicity factor `k` relating non-absorbing outcomes to `(bd.next x pol op).outcomes`. -/
def multFactor (bd : BlockDist) (pol : Bool) (op : GateOp) : Nat :=
  let absV := absorbInput pol op
  match bd with
  | .full => 1
  | .cond _ bit => if absV == bit then 2 else 1
  | .single _ => 2
  | .const _ _ => 1
  | .dead => 1

theorem allowed_next_of_ne {bd : BlockDist} {x j : Fin 3} (pol : Bool) (op : GateOp)
    (hx : bd.allowed x = true) (hj : bd.allowed j = true) (hne : j ≠ x) :
    (bd.next x pol op).allowed j = true := by
  cases bd with
  | full =>
    simp only [next, allowed, bne_iff_ne]
    exact hne
  | cond ban bit =>
    rcases fin3_eq ban with rfl | rfl | rfl <;>
    rcases fin3_eq x with rfl | rfl | rfl <;>
    rcases fin3_eq j with rfl | rfl | rfl <;>
    cases pol <;> cases op <;> cases bit <;> simp_all [allowed, next, otherThird, absorbInput, GateOp.absorb]
  | single keep =>
    rcases fin3_eq keep with rfl | rfl | rfl <;>
    rcases fin3_eq x with rfl | rfl | rfl <;>
    rcases fin3_eq j with rfl | rfl | rfl <;> simp_all [allowed]
  | const keep b =>
    rcases fin3_eq keep with rfl | rfl | rfl <;>
    rcases fin3_eq x with rfl | rfl | rfl <;>
    rcases fin3_eq j with rfl | rfl | rfl <;> simp_all [allowed]
  | dead => simp [allowed] at hx

/-- Pure-`Nat` arithmetic budget for Claim 1 (4-factor). -/
theorem peel_budget_quarter (bd : BlockDist) (x : Fin 3) (pol : Bool) (op : GateOp) :
    bd.multFactor pol op * (bd.next x pol op).card ≤ bd.card ∧
    4 * bd.survCount + 2 * (bd.multFactor pol op * (bd.next x pol op).card) ≤ 3 * bd.card := by
  cases bd with
  | full => cases pol <;> cases op <;> simp [multFactor, next, card, survCount]
  | cond ban bit =>
    cases bit <;> cases pol <;> cases op <;> simp [multFactor, next, card, survCount, absorbInput, GateOp.absorb]
  | single keep => cases pol <;> cases op <;> simp [multFactor, next, card, survCount]
  | const keep b => cases pol <;> cases op <;> simp [multFactor, next, card, survCount]
  | dead => cases pol <;> cases op <;> simp [multFactor, next, card, survCount]

end BlockDist

/-! ## Product block distributions and finite sums over `List (Fin n)` -/

/-- Admissibility of a formula `T` on `Fin n × Fin 3` for a block-distribution profile `D`. -/
def Admissible {n : Nat} (D : Fin n → BlockDist) : Formula (Fin n × Fin 3) → Prop
  | .lit (i, j) _ => (D i).allowed j = true
  | .node _ l r => Admissible D l ∧ Admissible D r

theorem admissible_full {n : Nat} (T : Formula (Fin n × Fin 3)) :
    Admissible (fun _ => .full) T := by
  induction T with
  | lit v _ => rfl
  | node _ _ _ ihl ihr => exact ⟨ihl, ihr⟩

theorem admissible_allowed_of_varCount_pos {n : Nat} {D : Fin n → BlockDist}
    {T : Formula (Fin n × Fin 3)} (hadm : Admissible D T) (i : Fin n) (j : Fin 3)
    (hpos : 0 < T.varCount (i, j)) : (D i).allowed j = true := by
  induction T with
  | lit v pol =>
    simp only [Formula.varCount] at hpos
    have hv : v = (i, j) := by split at hpos <;> omega
    subst hv
    exact hadm
  | node _ l r ihl ihr =>
    simp only [Formula.varCount] at hpos
    by_cases hl : 0 < l.varCount (i, j)
    · exact ihl hadm.1 hl
    · exact ihr hadm.2 (by omega)

/-- Update a block-distribution profile at one block `i`. -/
def updateDist {n : Nat} (D : Fin n → BlockDist) (i : Fin n) (bd : BlockDist) :
    Fin n → BlockDist :=
  fun k => if k = i then bd else D k

theorem admissible_updateDist_of_next {n : Nat} {D : Fin n → BlockDist}
    {i : Fin n} {x : Fin 3} (pol : Bool) (op : GateOp)
    (hx : (D i).allowed x = true) {R : Formula (Fin n × Fin 3)}
    (hadm : Admissible D R) (hzero : R.varCount (i, x) = 0) :
    Admissible (updateDist D i ((D i).next x pol op)) R := by
  induction R with
  | lit v pol' =>
    rcases v with ⟨k, j⟩
    simp only [Admissible, updateDist]
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte]
      have hne : j ≠ x := by
        intro heq; subst heq; simp [Formula.varCount] at hzero
      exact BlockDist.allowed_next_of_ne pol op hx hadm hne
    · simp only [hki, ↓reduceIte]
      exact hadm
  | node _ l r ihl ihr =>
    simp only [Formula.varCount] at hzero
    exact ⟨ihl hadm.1 (by omega), ihr hadm.2 (by omega)⟩

/-- Update a partial assignment `Fin n × Fin 3 → Option Bool` on block `i` with `o : Fin 3 → Option Bool`. -/
def updateBlock {n : Nat} (base : Fin n × Fin 3 → Option Bool) (i : Fin n)
    (o : Fin 3 → Option Bool) : Fin n × Fin 3 → Option Bool :=
  fun p => if p.1 = i then o p.2 else base p

theorem updateBlock_comm {n : Nat} (base : Fin n × Fin 3 → Option Bool)
    {i j : Fin n} (hne : i ≠ j) (o₁ o₂ : Fin 3 → Option Bool) :
    updateBlock (updateBlock base i o₁) j o₂ = updateBlock (updateBlock base j o₂) i o₁ := by
  funext ⟨k, r⟩
  simp only [updateBlock]
  by_cases hkj : k = j
  · subst hkj
    have hki : k ≠ i := hne.symm
    simp [hki]
  · simp [hkj]

/-- Product cardinality over a list of blocks. -/
def distCardList {n : Nat} (D : Fin n → BlockDist) : List (Fin n) → Nat
  | [] => 1
  | i :: rest => (D i).card * distCardList D rest

/-- Total cardinality `|Ω(D)|` over all `n` blocks. -/
def distCard {n : Nat} (D : Fin n → BlockDist) : Nat :=
  distCardList D (List.finRange n)

theorem distCardList_pos {n : Nat} (D : Fin n → BlockDist) (xs : List (Fin n)) :
    0 < distCardList D xs := by
  induction xs with
  | nil => simp [distCardList]
  | cons i rest ih =>
    simp only [distCardList]
    exact Nat.mul_pos (D i).card_pos ih

theorem distCardList_full {n : Nat} (xs : List (Fin n)) :
    distCardList (fun _ => .full) xs = 6 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons _ rest ih =>
    simp only [distCardList, BlockDist.card, List.length_cons, ih, Nat.pow_succ, Nat.mul_comm]

theorem distCard_full (n : Nat) : distCard (fun _ : Fin n => BlockDist.full) = 6 ^ n := by
  simp [distCard, distCardList_full]

theorem distCardList_perm {n : Nat} (D : Fin n → BlockDist) {xs ys : List (Fin n)}
    (hp : xs.Perm ys) : distCardList D xs = distCardList D ys := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [distCardList, ih]
  | swap x y l => simp only [distCardList]; ac_rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem distCardList_updateDist_of_not_mem {n : Nat} (D : Fin n → BlockDist)
    {i : Fin n} (bd : BlockDist) {xs : List (Fin n)} (hni : i ∉ xs) :
    distCardList (updateDist D i bd) xs = distCardList D xs := by
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    have hki : k ≠ i := fun h => hni (h ▸ List.mem_cons_self)
    have hni' : i ∉ rest := fun h => hni (List.mem_cons_of_mem k h)
    simp [distCardList, updateDist, hki, ih hni']

/-- Exact integer sum of `F ρ` over all outcomes drawn from `D` on `blocks`. -/
def sumOverBlocks {n : Nat} (D : Fin n → BlockDist) :
    List (Fin n) → (Fin n × Fin 3 → Option Bool) → ((Fin n × Fin 3 → Option Bool) → Nat) → Nat
  | [], base, F => F base
  | i :: rest, base, F =>
    ((D i).outcomes.map fun o => sumOverBlocks D rest (updateBlock base i o) F).sum

/-- Exact integer sum `∑_{ρ ∈ Ω(D)} |restr(T, ρ)|_0`. -/
def sumRestrSize {n : Nat} (D : Fin n → BlockDist) (T : Formula (Fin n × Fin 3)) : Nat :=
  sumOverBlocks D (List.finRange n) (fun _ => none) (fun ρ => T.restrSize ρ)

/-! ## Elementary list-sum helpers -/

private theorem list_sum_map_le {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h x List.mem_cons_self
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

private theorem list_sum_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem list_sum_map_const {α : Type} (xs : List α) (c : Nat) :
    (xs.map fun _ => c).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.add_mul, Nat.one_mul]
    omega

private theorem list_sum_map_mul_left {α : Type} (xs : List α) (c : Nat) (f : α → Nat) :
    (xs.map fun x => c * f x).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem list_sum_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map fun x => (ys.map fun y => f x y).sum).sum =
    (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction ys with
    | nil => rfl
    | cons _ _ ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← list_sum_map_add]

/-! ## Properties of `sumOverBlocks` -/

theorem sumOverBlocks_mono {n : Nat} (D : Fin n → BlockDist) (xs : List (Fin n))
    (base : Fin n × Fin 3 → Option Bool) (F G : (Fin n × Fin 3 → Option Bool) → Nat)
    (h : ∀ ρ, F ρ ≤ G ρ) :
    sumOverBlocks D xs base F ≤ sumOverBlocks D xs base G := by
  induction xs generalizing base with
  | nil => exact h base
  | cons i rest ih =>
    simp only [sumOverBlocks]
    exact list_sum_map_le _ _ _ (fun o _ => ih (updateBlock base i o))

theorem sumOverBlocks_congr {n : Nat} (D : Fin n → BlockDist) (xs : List (Fin n))
    (base : Fin n × Fin 3 → Option Bool) (F G : (Fin n × Fin 3 → Option Bool) → Nat)
    (h : ∀ ρ, F ρ = G ρ) :
    sumOverBlocks D xs base F = sumOverBlocks D xs base G := by
  have h1 := sumOverBlocks_mono D xs base F G (fun ρ => Nat.le_of_eq (h ρ))
  have h2 := sumOverBlocks_mono D xs base G F (fun ρ => Nat.le_of_eq (h ρ).symm)
  omega

theorem sumOverBlocks_add {n : Nat} (D : Fin n → BlockDist) (xs : List (Fin n))
    (base : Fin n × Fin 3 → Option Bool) (F G : (Fin n × Fin 3 → Option Bool) → Nat) :
    sumOverBlocks D xs base (fun ρ => F ρ + G ρ) =
    sumOverBlocks D xs base F + sumOverBlocks D xs base G := by
  induction xs generalizing base with
  | nil => rfl
  | cons i rest ih =>
    simp only [sumOverBlocks]
    have hmap : ((D i).outcomes.map fun o => sumOverBlocks D rest (updateBlock base i o) (fun ρ => F ρ + G ρ)) =
        ((D i).outcomes.map fun o => sumOverBlocks D rest (updateBlock base i o) F +
                                     sumOverBlocks D rest (updateBlock base i o) G) := by
      congr 1; funext o; exact ih (updateBlock base i o)
    rw [hmap, list_sum_map_add]

theorem sumOverBlocks_const {n : Nat} (D : Fin n → BlockDist) (xs : List (Fin n))
    (base : Fin n × Fin 3 → Option Bool) (c : Nat) :
    sumOverBlocks D xs base (fun _ => c) = distCardList D xs * c := by
  induction xs generalizing base with
  | nil => simp [sumOverBlocks, distCardList]
  | cons i rest ih =>
    simp only [sumOverBlocks, distCardList]
    have hmap : ((D i).outcomes.map fun o => sumOverBlocks D rest (updateBlock base i o) (fun _ => c)) =
        ((D i).outcomes.map fun _ => distCardList D rest * c) := by
      congr 1; funext o; exact ih (updateBlock base i o)
    rw [hmap, list_sum_map_const, BlockDist.outcomes_length, Nat.mul_assoc]

theorem sumOverBlocks_mul_left {n : Nat} (D : Fin n → BlockDist) (xs : List (Fin n))
    (base : Fin n × Fin 3 → Option Bool) (c : Nat) (F : (Fin n × Fin 3 → Option Bool) → Nat) :
    sumOverBlocks D xs base (fun ρ => c * F ρ) = c * sumOverBlocks D xs base F := by
  induction xs generalizing base with
  | nil => rfl
  | cons i rest ih =>
    simp only [sumOverBlocks]
    have hmap : ((D i).outcomes.map fun o => sumOverBlocks D rest (updateBlock base i o) (fun ρ => c * F ρ)) =
        ((D i).outcomes.map fun o => c * sumOverBlocks D rest (updateBlock base i o) F) := by
      congr 1; funext o; exact ih (updateBlock base i o)
    rw [hmap, list_sum_map_mul_left]

theorem sumOverBlocks_updateDist_of_not_mem {n : Nat} (D : Fin n → BlockDist)
    {i : Fin n} (bd : BlockDist) {xs : List (Fin n)} (hni : i ∉ xs)
    (base : Fin n × Fin 3 → Option Bool) (F : (Fin n × Fin 3 → Option Bool) → Nat) :
    sumOverBlocks (updateDist D i bd) xs base F = sumOverBlocks D xs base F := by
  induction xs generalizing base with
  | nil => rfl
  | cons k rest ih =>
    have hki : k ≠ i := fun h => hni (h ▸ List.mem_cons_self)
    have hni' : i ∉ rest := fun h => hni (List.mem_cons_of_mem k h)
    simp only [sumOverBlocks, updateDist, hki, ↓reduceIte]
    congr 1; congr 1; funext o; exact ih hni' (updateBlock base k o)

theorem sumOverBlocks_perm {n : Nat} (D : Fin n → BlockDist) {xs ys : List (Fin n)}
    (hp : xs.Perm ys) (hnd : xs.Nodup)
    (base : Fin n × Fin 3 → Option Bool) (F : (Fin n × Fin 3 → Option Bool) → Nat) :
    sumOverBlocks D xs base F = sumOverBlocks D ys base F := by
  induction hp generalizing base with
  | nil => rfl
  | cons x _ ih =>
    rcases List.nodup_cons.mp hnd with ⟨_, hnd'⟩
    simp only [sumOverBlocks]
    congr 1; congr 1; funext o; exact ih hnd' (updateBlock base x o)
  | swap x y rest =>
    rcases List.nodup_cons.mp hnd with ⟨hymem, _⟩
    have hyx : y ≠ x := fun h => hymem (h ▸ List.mem_cons_self)
    simp only [sumOverBlocks]
    rw [list_sum_swap]
    congr 1; congr 1; funext ox
    congr 1; congr 1; funext oy
    rw [updateBlock_comm base hyx oy ox]
  | trans hp1 hp2 ih1 ih2 =>
    have hnd2 : _ := hp1.nodup_iff.mp hnd
    exact (ih1 hnd base).trans (ih2 hnd2 base)

/-- If `F` does not depend on any block in `xs`, summing over `xs` multiplies `F base` by `distCardList D xs`. -/
theorem sumOverBlocks_indep {n : Nat} (D : Fin n → BlockDist) (xs : List (Fin n))
    (base : Fin n × Fin 3 → Option Bool) (F : (Fin n × Fin 3 → Option Bool) → Nat)
    (hind : ∀ ρ₁ ρ₂, (∀ k j, k ∉ xs → ρ₁ (k, j) = ρ₂ (k, j)) → F ρ₁ = F ρ₂) :
    sumOverBlocks D xs base F = distCardList D xs * F base := by
  induction xs generalizing base with
  | nil => simp [sumOverBlocks, distCardList]
  | cons i rest ih =>
    simp only [sumOverBlocks, distCardList]
    have hstep : ∀ o, sumOverBlocks D rest (updateBlock base i o) F = distCardList D rest * F base := by
      intro o
      have h1 : sumOverBlocks D rest (updateBlock base i o) F =
          distCardList D rest * F (updateBlock base i o) := by
        apply ih
        intro ρ₁ ρ₂ hagree
        apply hind
        intro k j hk
        exact hagree k j (fun hmem => hk (List.mem_cons_of_mem i hmem))
      have h2 : F (updateBlock base i o) = F base := by
        apply hind
        intro k j hk
        have hki : k ≠ i := fun heq => hk (heq ▸ List.mem_cons_self)
        simp [updateBlock, hki]
      rw [h1, h2]
    have hmap : ((D i).outcomes.map fun o => sumOverBlocks D rest (updateBlock base i o) F) =
        ((D i).outcomes.map fun _ => distCardList D rest * F base) := by
      congr 1; funext o; exact hstep o
    rw [hmap, list_sum_map_const, BlockDist.outcomes_length, Nat.mul_assoc]

/-- Pull a single block `i` out to the front of `List.finRange n`. -/
theorem exists_perm_cons_of_mem {α : Type} [DecidableEq α] {xs : List α} {x : α}
    (hx : x ∈ xs) (hnd : xs.Nodup) :
    ∃ rest : List α, xs.Perm (x :: rest) ∧ x ∉ rest ∧ rest.Nodup := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.nodup_cons.mp hnd with ⟨hyn, hndy⟩
    cases List.mem_cons.mp hx with
    | inl hxy =>
      subst hxy
      exact ⟨ys, List.Perm.refl _, hyn, hndy⟩
    | inr hmem =>
      obtain ⟨rest, hp, hnr, hndr⟩ := ih hmem hndy
      have hxy : x ≠ y := fun h => hyn (h ▸ hmem)
      refine ⟨y :: rest, ?_, ?_, ?_⟩
      · exact (List.Perm.cons y hp).trans (List.Perm.swap x y rest)
      · intro hc
        cases List.mem_cons.mp hc with
        | inl h => exact hxy h
        | inr h => exact hnr h
      · exact List.nodup_cons.mpr ⟨fun hyr => hyn (hp.mem_iff.mpr (List.mem_cons_of_mem x hyr)), hndr⟩

/-- Pull two distinct blocks `i₁ ≠ i₂` out to the front of `List.finRange n`. -/
theorem exists_perm_cons2 {n : Nat} {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) :
    ∃ rest : List (Fin n), (List.finRange n).Perm (i₁ :: i₂ :: rest) ∧
      i₁ ∉ rest ∧ i₂ ∉ rest ∧ rest.Nodup := by
  obtain ⟨r1, hp1, h1nr1, hndr1⟩ :=
    exists_perm_cons_of_mem (List.mem_finRange i₁) (List.nodup_finRange n)
  have hi2_in : i₂ ∈ r1 := by
    have hmem : i₂ ∈ i₁ :: r1 := hp1.mem_iff.mp (List.mem_finRange i₂)
    cases List.mem_cons.mp hmem with
    | inl h => exact absurd h.symm hne
    | inr h => exact h
  obtain ⟨rest, hp2, h2nr, hndr⟩ := exists_perm_cons_of_mem hi2_in hndr1
  refine ⟨rest, hp1.trans (List.Perm.cons i₁ hp2), ?_, h2nr, hndr⟩
  intro h1in
  exact h1nr1 (hp2.mem_iff.mpr (List.mem_cons_of_mem i₂ h1in))

/-! ## Single-block and two-block core inequalities (Case 2 and Case 3) -/

/-- Exact restricted leaf size of a cherry `(l₁ ★ l₂)` given the option values on the two leaves. -/
def pairRestrSize (op : GateOp) (v₁ : Option Bool) (p₁ : Bool)
    (v₂ : Option Bool) (p₂ : Bool) : Nat :=
  match v₁, v₂ with
  | none, none => 2
  | none, some b₂ => if Formula.evalLit p₂ b₂ = op.absorb then 0 else 1
  | some b₁, none => if Formula.evalLit p₁ b₁ = op.absorb then 0 else 1
  | some _, some _ => 0

theorem restrSize_cherry_eq {α : Type} (op : GateOp) (v₁ v₂ : α) (p₁ p₂ : Bool)
    (ρ : α → Option Bool) :
    (Formula.node op (.lit v₁ p₁) (.lit v₂ p₂)).restrSize ρ =
      pairRestrSize op (ρ v₁) p₁ (ρ v₂) p₂ := by
  simp only [Formula.restrSize, Formula.restrict, pairRestrSize]
  cases ρ v₁ with
  | none =>
    cases ρ v₂ with
    | none => rfl
    | some b₂ => by_cases h : Formula.evalLit p₂ b₂ = op.absorb <;> simp [h, Formula.sumSize, Formula.size]
  | some b₁ =>
    cases ρ v₂ with
    | none => by_cases h : Formula.evalLit p₁ b₁ = op.absorb <;> simp [h, Formula.sumSize, Formula.size]
    | some b₂ => rfl

/-- Same-block Case 2 bound (all 5 types: `≤ card/2`; on `full`: `= 2 ≤ 4/9 * 6`). -/
theorem sameBlock_cherry_sum_le (bd : BlockDist) (x₁ x₂ : Fin 3) (hne : x₁ ≠ x₂)
    (ha₁ : bd.allowed x₁ = true) (ha₂ : bd.allowed x₂ = true)
    (p₁ p₂ : Bool) (op : GateOp) :
    2 * (bd.outcomes.map fun o => pairRestrSize op (o x₁) p₁ (o x₂) p₂).sum ≤ bd.card := by
  cases bd with
  | full =>
    rcases fin3_eq x₁ with rfl | rfl | rfl <;>
    rcases fin3_eq x₂ with rfl | rfl | rfl <;>
    cases p₁ <;> cases p₂ <;> cases op <;>
      simp_all [BlockDist.outcomes, BlockDist.card, mkTriple, pairRestrSize, GateOp.absorb]
  | cond ban bit =>
    rcases fin3_eq ban with rfl | rfl | rfl <;>
    rcases fin3_eq x₁ with rfl | rfl | rfl <;>
    rcases fin3_eq x₂ with rfl | rfl | rfl <;>
    cases bit <;> cases p₁ <;> cases p₂ <;> cases op <;>
      simp_all [BlockDist.allowed, BlockDist.outcomes, BlockDist.card, mkTriple, pairRestrSize, GateOp.absorb]
  | single keep =>
    rcases fin3_eq keep with rfl | rfl | rfl <;>
    rcases fin3_eq x₁ with rfl | rfl | rfl <;>
    rcases fin3_eq x₂ with rfl | rfl | rfl <;> simp_all [BlockDist.allowed]
  | const keep b =>
    rcases fin3_eq keep with rfl | rfl | rfl <;>
    rcases fin3_eq x₁ with rfl | rfl | rfl <;>
    rcases fin3_eq x₂ with rfl | rfl | rfl <;> simp_all [BlockDist.allowed]
  | dead => simp [BlockDist.allowed] at ha₁

theorem sameBlock_cherry_sum_full (x₁ x₂ : Fin 3) (hne : x₁ ≠ x₂)
    (p₁ p₂ : Bool) (op : GateOp) :
    9 * (BlockDist.full.outcomes.map fun o => pairRestrSize op (o x₁) p₁ (o x₂) p₂).sum ≤ 24 := by
  rcases fin3_eq x₁ with rfl | rfl | rfl <;>
  rcases fin3_eq x₂ with rfl | rfl | rfl <;>
  cases p₁ <;> cases p₂ <;> cases op <;>
    simp_all [BlockDist.outcomes, mkTriple, pairRestrSize, GateOp.absorb]

/-- Cross-block Case 2 helper: number of `none` and non-absorbing outcomes for a single leaf. -/
private def noneCount (bd : BlockDist) (x : Fin 3) : Nat :=
  (bd.outcomes.map fun o => match o x with | none => 1 | some _ => 0).sum

private def nonAbsCount (bd : BlockDist) (x : Fin 3) (p : Bool) (op : GateOp) : Nat :=
  (bd.outcomes.map fun o =>
    match o x with
    | none => 1
    | some b => if Formula.evalLit p b = op.absorb then 0 else 1).sum

private theorem pairRestrSize_eq_split (op : GateOp) (v₁ : Option Bool) (p₁ : Bool)
    (v₂ : Option Bool) (p₂ : Bool) :
    pairRestrSize op v₁ p₁ v₂ p₂ =
      (match v₁ with | none => 1 | some _ => 0) *
        (match v₂ with | none => 1 | some b => if Formula.evalLit p₂ b = op.absorb then 0 else 1) +
      (match v₁ with | none => 1 | some b => if Formula.evalLit p₁ b = op.absorb then 0 else 1) *
        (match v₂ with | none => 1 | some _ => 0) := by
  cases v₁ with
  | none =>
    cases v₂ with
    | none => rfl
    | some b₂ => by_cases h : Formula.evalLit p₂ b₂ = op.absorb <;> simp [pairRestrSize, h]
  | some b₁ =>
    cases v₂ with
    | none => by_cases h : Formula.evalLit p₁ b₁ = op.absorb <;> simp [pairRestrSize, h]
    | some b₂ => simp [pairRestrSize]

private theorem doubleSum_mul {α β : Type} (xs : List α) (ys : List β) (f : α → Nat) (g : β → Nat) :
    (xs.map fun x => (ys.map fun y => f x * g y).sum).sum = (xs.map f).sum * (ys.map g).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rw [List.map_cons, List.sum_cons, list_sum_map_mul_left, ih]
    rw [List.map_cons, List.sum_cons, Nat.add_mul]

private theorem diffBlock_doubleSum_eq (bd₁ bd₂ : BlockDist) (x₁ x₂ : Fin 3)
    (p₁ p₂ : Bool) (op : GateOp) :
    (bd₁.outcomes.map fun o₁ =>
      (bd₂.outcomes.map fun o₂ => pairRestrSize op (o₁ x₁) p₁ (o₂ x₂) p₂).sum).sum =
      noneCount bd₁ x₁ * nonAbsCount bd₂ x₂ p₂ op +
      nonAbsCount bd₁ x₁ p₁ op * noneCount bd₂ x₂ := by
  have h1 : (bd₁.outcomes.map fun o₁ =>
      (bd₂.outcomes.map fun o₂ => pairRestrSize op (o₁ x₁) p₁ (o₂ x₂) p₂).sum).sum =
      (bd₁.outcomes.map fun o₁ =>
        (bd₂.outcomes.map fun o₂ =>
          (match o₁ x₁ with | none => 1 | some _ => 0) *
            (match o₂ x₂ with | none => 1 | some b => if Formula.evalLit p₂ b = op.absorb then 0 else 1)).sum +
        (bd₂.outcomes.map fun o₂ =>
          (match o₁ x₁ with | none => 1 | some b => if Formula.evalLit p₁ b = op.absorb then 0 else 1) *
            (match o₂ x₂ with | none => 1 | some _ => 0)).sum).sum := by
    congr 1; congr 1; funext o₁
    rw [← list_sum_map_add]
    congr 1; congr 1; funext o₂
    exact pairRestrSize_eq_split op (o₁ x₁) p₁ (o₂ x₂) p₂
  rw [h1, list_sum_map_add, doubleSum_mul, doubleSum_mul]
  rfl

private theorem singleLeaf_counts_le (bd : BlockDist) (x : Fin 3) (ha : bd.allowed x = true)
    (p : Bool) (op : GateOp) :
    (noneCount bd x = 0 ∧ nonAbsCount bd x p op ≤ bd.card) ∨
    (4 * noneCount bd x ≤ bd.card ∧ 4 * nonAbsCount bd x p op ≤ 3 * bd.card) ∨
    (3 * noneCount bd x ≤ bd.card ∧ 3 * nonAbsCount bd x p op ≤ 2 * bd.card) := by
  cases bd with
  | full =>
    right; right
    rcases fin3_eq x with rfl | rfl | rfl <;> cases p <;> cases op <;>
      simp [noneCount, nonAbsCount, BlockDist.outcomes, BlockDist.card, mkTriple, Formula.evalLit, GateOp.absorb]
  | cond ban bit =>
    right; left
    rcases fin3_eq ban with rfl | rfl | rfl <;>
    rcases fin3_eq x with rfl | rfl | rfl <;>
    cases bit <;> cases p <;> cases op <;>
      simp_all [BlockDist.allowed, noneCount, nonAbsCount, BlockDist.outcomes, BlockDist.card, mkTriple, Formula.evalLit, GateOp.absorb]
  | single keep =>
    right; right
    rcases fin3_eq keep with rfl | rfl | rfl <;>
    rcases fin3_eq x with rfl | rfl | rfl <;>
    cases p <;> cases op <;>
      simp_all [BlockDist.allowed, noneCount, nonAbsCount, BlockDist.outcomes, BlockDist.card, mkTriple, Formula.evalLit, GateOp.absorb]
  | const keep b =>
    left
    rcases fin3_eq keep with rfl | rfl | rfl <;>
    rcases fin3_eq x with rfl | rfl | rfl <;>
    cases b <;> cases p <;> cases op <;>
      simp_all [BlockDist.allowed, noneCount, nonAbsCount, BlockDist.outcomes, BlockDist.card, mkTriple, Formula.evalLit, GateOp.absorb]
  | dead => simp [BlockDist.allowed] at ha

private theorem mul_mul_rearr (a b c d : Nat) : (a * b) * (c * d) = (a * c) * (b * d) := by ac_rfl

/-- Cross-block Case 2 bound (`2 * doubleSum ≤ card₁ * card₂`, and exact `16` on `full × full`). -/
theorem diffBlock_cherry_sum_le (bd₁ bd₂ : BlockDist) (x₁ x₂ : Fin 3)
    (ha₁ : bd₁.allowed x₁ = true) (ha₂ : bd₂.allowed x₂ = true)
    (p₁ p₂ : Bool) (op : GateOp) :
    2 * (bd₁.outcomes.map fun o₁ =>
      (bd₂.outcomes.map fun o₂ => pairRestrSize op (o₁ x₁) p₁ (o₂ x₂) p₂).sum).sum ≤
      bd₁.card * bd₂.card := by
  rw [diffBlock_doubleSum_eq]
  have h1 := singleLeaf_counts_le bd₁ x₁ ha₁ p₁ op
  have h2 := singleLeaf_counts_le bd₂ x₂ ha₂ p₂ op
  have h1u : 3 * noneCount bd₁ x₁ ≤ bd₁.card ∧ nonAbsCount bd₁ x₁ p₁ op ≤ bd₁.card := by
    rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> omega
  have h2u : 3 * noneCount bd₂ x₂ ≤ bd₂.card ∧ nonAbsCount bd₂ x₂ p₂ op ≤ bd₂.card := by
    rcases h2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> omega
  rcases h1 with ⟨hn1, hna1⟩ | ⟨h1q, h1b⟩ | ⟨h1a, h1t⟩
  · rw [hn1, Nat.zero_mul, Nat.zero_add]
    have m := Nat.mul_le_mul hna1 h2u.1
    have eq1 : nonAbsCount bd₁ x₁ p₁ op * (3 * noneCount bd₂ x₂) =
        3 * (nonAbsCount bd₁ x₁ p₁ op * noneCount bd₂ x₂) := by ac_rfl
    omega
  · rcases h2 with ⟨hn2, hna2⟩ | ⟨h2q, h2b⟩ | ⟨h2a, h2t⟩
    · rw [hn2, Nat.mul_zero, Nat.add_zero]
      have m := Nat.mul_le_mul h1u.1 hna2
      have eq1 : (3 * noneCount bd₁ x₁) * nonAbsCount bd₂ x₂ p₂ op =
          3 * (noneCount bd₁ x₁ * nonAbsCount bd₂ x₂ p₂ op) := by ac_rfl
      omega
    · have m1 := Nat.mul_le_mul h1q h2b
      have m2 := Nat.mul_le_mul h1b h2q
      rw [mul_mul_rearr] at m1 m2
      have eq3 : bd₁.card * (3 * bd₂.card) = 3 * (bd₁.card * bd₂.card) := by ac_rfl
      have eq4 : (3 * bd₁.card) * bd₂.card = 3 * (bd₁.card * bd₂.card) := by ac_rfl
      omega
    · have m1 := Nat.mul_le_mul h1q h2t
      have m2 := Nat.mul_le_mul h1b h2a
      rw [mul_mul_rearr] at m1 m2
      have eq3 : bd₁.card * (2 * bd₂.card) = 2 * (bd₁.card * bd₂.card) := by ac_rfl
      have eq4 : (3 * bd₁.card) * bd₂.card = 3 * (bd₁.card * bd₂.card) := by ac_rfl
      omega
  · rcases h2 with ⟨hn2, hna2⟩ | ⟨h2q, h2b⟩ | ⟨h2a, h2t⟩
    · rw [hn2, Nat.mul_zero, Nat.add_zero]
      have m := Nat.mul_le_mul h1u.1 hna2
      have eq1 : (3 * noneCount bd₁ x₁) * nonAbsCount bd₂ x₂ p₂ op =
          3 * (noneCount bd₁ x₁ * nonAbsCount bd₂ x₂ p₂ op) := by ac_rfl
      omega
    · have m1 := Nat.mul_le_mul h1a h2b
      have m2 := Nat.mul_le_mul h1t h2q
      rw [mul_mul_rearr] at m1 m2
      have eq3 : bd₁.card * (3 * bd₂.card) = 3 * (bd₁.card * bd₂.card) := by ac_rfl
      have eq4 : (2 * bd₁.card) * bd₂.card = 2 * (bd₁.card * bd₂.card) := by ac_rfl
      omega
    · have m1 := Nat.mul_le_mul h1a h2t
      have m2 := Nat.mul_le_mul h1t h2a
      rw [mul_mul_rearr] at m1 m2
      have eq3 : bd₁.card * (2 * bd₂.card) = 2 * (bd₁.card * bd₂.card) := by ac_rfl
      have eq4 : (2 * bd₁.card) * bd₂.card = 2 * (bd₁.card * bd₂.card) := by ac_rfl
      omega

theorem diffBlock_cherry_sum_full (x₁ x₂ : Fin 3) (p₁ p₂ : Bool) (op : GateOp) :
    (BlockDist.full.outcomes.map fun o₁ =>
      (BlockDist.full.outcomes.map fun o₂ => pairRestrSize op (o₁ x₁) p₁ (o₂ x₂) p₂).sum).sum = 16 := by
  rw [diffBlock_doubleSum_eq]
  rcases fin3_eq x₁ with rfl | rfl | rfl <;>
  rcases fin3_eq x₂ with rfl | rfl | rfl <;>
  cases p₁ <;> cases p₂ <;> cases op <;>
    simp [noneCount, nonAbsCount, BlockDist.outcomes, mkTriple, Formula.evalLit, GateOp.absorb]

/-- Canonical projection of `o : Fin 3 → Option Bool` onto the allowed coordinates of `nd`. -/
private def projTriple (nd : BlockDist) (o : Fin 3 → Option Bool) : Fin 3 → Option Bool :=
  mkTriple (if nd.allowed ⟨0, by decide⟩ then o ⟨0, by decide⟩ else none)
           (if nd.allowed ⟨1, by decide⟩ then o ⟨1, by decide⟩ else none)
           (if nd.allowed ⟨2, by decide⟩ then o ⟨2, by decide⟩ else none)

/-- Single-block Case 3 peeling inequality: for fixed assignment on all blocks `≠ i`,
    summing over `o ∈ (D i).outcomes` satisfies the exact transition bound to `(D i).next x pol op`. -/
theorem peelBlock_sum_le (bd : BlockDist) (x : Fin 3) (hx : bd.allowed x = true)
    (pol : Bool) (op : GateOp) (g : (Fin 3 → Option Bool) → Nat)
    (hg : ∀ o₁ o₂, (∀ j, (bd.next x pol op).allowed j = true → o₁ j = o₂ j) → g o₁ = g o₂) :
    (bd.outcomes.map fun o =>
      match o x with
      | none => 1 + g o
      | some b => if Formula.evalLit pol b = op.absorb then 0 else g o).sum ≤
      bd.survCount + bd.multFactor pol op * ((bd.next x pol op).outcomes.map g).sum := by
  let nd := bd.next x pol op
  have hproj : ∀ o, g o = g (projTriple nd o) := fun o =>
    hg o (projTriple nd o) (by
      intro j hj
      rcases fin3_eq j with rfl | rfl | rfl <;>
        (dsimp only [projTriple, mkTriple]; rw [hj]; rfl))
  have h1 : (bd.outcomes.map fun o =>
      match o x with
      | none => 1 + g o
      | some b => if Formula.evalLit pol b = op.absorb then 0 else g o) =
      (bd.outcomes.map fun o =>
        match o x with
        | none => 1 + g (projTriple nd o)
        | some b => if Formula.evalLit pol b = op.absorb then 0 else g (projTriple nd o)) := by
    congr 1; funext o; rw [hproj o]
  have h2 : (nd.outcomes.map g) = (nd.outcomes.map fun o => g (projTriple nd o)) := by
    congr 1; funext o; rw [hproj o]
  change (bd.outcomes.map fun o =>
      match o x with
      | none => 1 + g o
      | some b => if Formula.evalLit pol b = op.absorb then 0 else g o).sum ≤
      bd.survCount + bd.multFactor pol op * (nd.outcomes.map g).sum
  rw [h1, h2]
  cases bd with
  | full =>
    rcases fin3_eq x with rfl | rfl | rfl <;> cases pol <;> cases op <;>
    · simp [nd, BlockDist.outcomes, BlockDist.next, BlockDist.survCount, BlockDist.multFactor,
        BlockDist.absorbInput, BlockDist.allowed, GateOp.absorb, Formula.evalLit, projTriple,
        mkTriple, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      omega
  | cond ban bit =>
    rcases fin3_eq ban with rfl | rfl | rfl <;>
    rcases fin3_eq x with rfl | rfl | rfl <;>
    cases bit <;> cases pol <;> cases op <;>
    (try simp [BlockDist.allowed] at hx) <;>
    · simp [nd, BlockDist.outcomes, BlockDist.next, BlockDist.survCount, BlockDist.multFactor,
        BlockDist.absorbInput, BlockDist.otherThird, BlockDist.allowed, GateOp.absorb,
        Formula.evalLit, projTriple, mkTriple, Nat.two_mul, Nat.add_assoc, Nat.add_left_comm,
        Nat.add_comm]
  | single keep =>
    rcases fin3_eq keep with rfl | rfl | rfl <;>
    rcases fin3_eq x with rfl | rfl | rfl <;>
    (try simp [BlockDist.allowed] at hx) <;>
    cases pol <;> cases op <;>
    · simp [nd, BlockDist.outcomes, BlockDist.next, BlockDist.survCount, BlockDist.multFactor,
        BlockDist.allowed, GateOp.absorb, Formula.evalLit, projTriple, mkTriple, Nat.two_mul,
        Nat.add_left_comm, Nat.add_comm]
  | const keep b =>
    rcases fin3_eq keep with rfl | rfl | rfl <;>
    rcases fin3_eq x with rfl | rfl | rfl <;>
    (try simp [BlockDist.allowed] at hx) <;>
    cases b <;> cases pol <;> cases op <;>
    · simp [nd, BlockDist.outcomes, BlockDist.next, BlockDist.survCount, BlockDist.multFactor,
        BlockDist.allowed, GateOp.absorb, Formula.evalLit, projTriple, mkTriple]
  | dead => simp [BlockDist.allowed] at hx

end RecMaj3Shrinkage
