module

public import NegationTightFormulas.ChainTight
public import NegationTightFormulas.Khrapchenko

@[expose] public section

/-!
# Theorem 3: Exact Negation-Optimal Formula Size for All Symmetric Functions,
# Unconditional Cubic Lower Bound for Parity, and Block Compositions

Proves:
1. `symmetric_negBudget_formulaSize_eq`: For every symmetric `f(x) = w(|x|)`,
     `L^(d(f))(f) = ∑_{r ∈ Trans(f)} L_m(T_r^n)`.
2. `parity_negBudget_formulaSize_eq` & `xnor_negBudget_formulaSize_eq`:
     `L^(⌊n/2⌋)(XOR_n) = L^(⌈n/2⌉)(XNOR_n) = ∑_{r=1}^n L_m(T_r^n)`.
3. `parity_negBudget_cubic_lower` & `xnor_negBudget_cubic_lower`:
     `n * (n + 1) * (n + 2) ≤ 6 * L^(⌊n/2⌋)(XOR_n)` (and same for `XNOR_n`).
4. `exactWeight_negBudget_formulaSize_eq`:
     `L^(1)(E_r^n) = L_m(T_r^n) + L_m(T_{r+1}^n)` (`1 ≤ r < n`).
5. `blockComp_negBudget_formulaSize_eq`: Exact negation-optimal identity for block
   compositions `g ◇ (M_1, ..., M_m)` with non-constant monotone `M_j` on disjoint blocks.
-/

namespace NegationTightFormulas

/-- Number of `1 → 0` drops of weight spectrum `w : Nat → Bool` on `0, 1, ..., m`. -/
def prefixDrops (w : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => prefixDrops w m + dropStep (w m) (w (m + 1))

theorem prefixDrops_mono (w : Nat → Bool) : ∀ {a b : Nat}, a ≤ b → prefixDrops w a ≤ prefixDrops w b := by
  intro a b hab
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact Nat.le_refl 0
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; exact Nat.le_refl _
    · have h1 := ih (by omega)
      simp only [prefixDrops]
      omega

theorem prefixDrops_eq_imp_mono (w : Nat → Bool) {a b : Nat} (hab : a ≤ b)
    (heq : prefixDrops w a = prefixDrops w b) (ha : w a = true) : w b = true := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact ha
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h; exact ha
    · have h1 := prefixDrops_mono w (a := a) (b := b) (by omega)
      have hstep : prefixDrops w (b + 1) = prefixDrops w b + dropStep (w b) (w (b + 1)) := rfl
      have heqb : prefixDrops w a = prefixDrops w b := by omega
      have hwb : w b = true := ih (by omega) heqb
      have hds0 : dropStep (w b) (w (b + 1)) = 0 := by omega
      cases hwb1 : w (b + 1)
      · rw [hwb, hwb1] at hds0; simp [dropStep] at hds0
      · rfl

/-- Sum of `L_m(T_r^n)` over all transition indices `r ∈ {1, ..., m}` where `w (r - 1) ≠ w r`. -/
noncomputable def transCost (n : Nat) (w : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => transCost n w m + (if w m != w (m + 1) then monoFormulaSize (threshold n (m + 1)) else 0)

/-- List of transition weights `Trans(w) = {r ∈ {1, ..., n} : w (r - 1) ≠ w r}`. -/
def transList (n : Nat) (w : Nat → Bool) : List Nat :=
  ((List.range n).map (· + 1)).filter (fun r => w (r - 1) != w r)

theorem transCost_eq_list_sum (n : Nat) (w : Nat → Bool) (m : Nat) :
    transCost n w m = (((List.range m).map (· + 1) |>.filter (fun r => w (r - 1) != w r)).map
      (fun r => monoFormulaSize (threshold n r))).sum := by
  induction m with
  | zero => simp [transCost]
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.filter_append, List.map_append, List.sum_append]
    simp only [transCost, ih, List.map_singleton]
    cases h : (w m != w (m + 1)) <;> simp [List.filter, h]

/-- Every symmetric Boolean function `f(x) = w(|x|)` is chain-tight with decrease count `prefixDrops w n`. -/
theorem symmetric_chainTight {n : Nat} {f : Vert n → Bool} {w : Nat → Bool}
    (hsym : ∀ x : Vert n, f x = w (weight x)) :
    ChainTight f (prefixDrops w n) := by
  have hpath : ∀ {u v : Vert n} (p : MPath u v),
      p.drops f + prefixDrops w (weight u) = prefixDrops w (weight v) := by
    intro u v p
    induction p with
    | nil _ => simp [MPath.drops]
    | @cons a b c hcov p ih =>
      simp only [MPath.drops]
      have hw := cover_weight hcov
      have hpd : prefixDrops w (weight b) = prefixDrops w (weight a) + dropStep (w (weight a)) (w (weight b)) := by
        rw [hw]; rfl
      rw [hsym a, hsym b]
      omega
  intro C
  have h := hpath C
  rw [weight_zeroVert, weight_oneVert] at h
  simp only [prefixDrops, Nat.add_zero] at h
  exact h

theorem symmetric_potential {n : Nat} {f : Vert n → Bool} {w : Nat → Bool}
    (hsym : ∀ x : Vert n, f x = w (weight x)) (x : Vert n) :
    potential f (symmetric_chainTight hsym) x = prefixDrops w (weight x) := by
  have hpath : ∀ {u v : Vert n} (p : MPath u v),
      p.drops f + prefixDrops w (weight u) = prefixDrops w (weight v) := by
    intro u v p
    induction p with
    | nil _ => simp [MPath.drops]
    | @cons a b c hcov p ih =>
      simp only [MPath.drops]
      have hw := cover_weight hcov
      have hpd : prefixDrops w (weight b) = prefixDrops w (weight a) + dropStep (w (weight a)) (w (weight b)) := by
        rw [hw]; rfl
      rw [hsym a, hsym b]
      omega
  rcases exists_mpath_from_zero x with ⟨p⟩
  rw [← potential_eq_drops (symmetric_chainTight hsym) p]
  have h := hpath p
  rw [weight_zeroVert] at h
  simp only [prefixDrops, Nat.add_zero] at h
  exact h

/-- **Theorem 3 Part 1 (Exact Negation-Optimal Formula Size for All Symmetric Functions)**:
    For every symmetric Boolean function `f(x) = w(|x|)` with decrease count `d = prefixDrops w n`,
      `L^(d)(f) = ∑_{r ∈ Trans(f)} L_m(T_r^n)`. -/
theorem symmetric_negBudget_formulaSize_eq {n : Nat} {f : Vert n → Bool} {w : Nat → Bool}
    (hsym : ∀ x : Vert n, f x = w (weight x)) :
    formulaSizeNegBudget f (prefixDrops w n) =
    ((transList n w).map (fun r => monoFormulaSize (threshold n r))).sum := by
  let hf := symmetric_chainTight hsym
  rw [chainTight_negBudget_formulaSize_eq hf]
  unfold transList
  rw [← transCost_eq_list_sum n w n]
  have hphi : ∀ x : Vert n, potential f hf x = prefixDrops w (weight x) :=
    symmetric_potential hsym
  -- Main invariant on m ≤ n:
  -- transCost n w m = sumRange (prefixDrops w m) (delta) + sumRange (prefixDrops w m + [w m]) (rho)
  have hinv : ∀ m ≤ n,
      transCost n w m =
      sumRange (prefixDrops w m) (fun i => monoFormulaSize (deltaFn f hf (i + 1))) +
      sumRange (prefixDrops w m + (if w m then 1 else 0)) (fun j => monoFormulaSize (rhoFn f hf j)) := by
    intro m hm
    induction m with
    | zero =>
      cases hw0 : w 0
      · simp [transCost, prefixDrops, sumRange]
      · simp only [transCost, prefixDrops, ↓reduceIte, Nat.zero_add, sumRange]
        have hr0 : rhoFn f hf 0 = fun _ => true := by
          funext x
          simp only [rhoFn, hphi x, hsym x]
          by_cases h0 : 0 < prefixDrops w (weight x)
          · exact decide_eq_true (Or.inl h0)
          · have heq0 : prefixDrops w 0 = prefixDrops w (weight x) := by simp [prefixDrops]; omega
            have hwx := prefixDrops_eq_imp_mono w (Nat.zero_le _) heq0 hw0
            exact decide_eq_true (Or.inr ⟨by omega, hwx⟩)
        rw [hr0, monoFormulaSize_const]
    | succ m ih =>
      have ihm := ih (by omega)
      have hpd : prefixDrops w (m + 1) = prefixDrops w m + dropStep (w m) (w (m + 1)) := rfl
      cases hwm : w m <;> cases hwm1 : w (m + 1)
      · -- (false, false): no transition
        rw [hwm] at ihm
        simp only [transCost, hwm, hwm1, hpd, dropStep] at ihm ⊢
        simpa using ihm
      · -- (false, true): RISE at r = m + 1 => rhoFn (prefixDrops w m) = threshold n (m + 1)
        have hrho : rhoFn f hf (prefixDrops w m) = threshold n (m + 1) := by
          funext x
          simp only [rhoFn, threshold, hphi x, hsym x]
          by_cases hge : m + 1 ≤ weight x
          · rw [decide_eq_true hge]
            have hpm := prefixDrops_mono w hge
            have hpd0 : prefixDrops w (m + 1) = prefixDrops w m := by
              rw [hpd, hwm, hwm1]; rfl
            by_cases hgt : prefixDrops w m < prefixDrops w (weight x)
            · exact decide_eq_true (Or.inl hgt)
            · have heq : prefixDrops w (m + 1) = prefixDrops w (weight x) := by omega
              have hwx := prefixDrops_eq_imp_mono w hge heq hwm1
              exact decide_eq_true (Or.inr ⟨by omega, hwx⟩)
          · rw [decide_eq_false hge]
            have hle : weight x ≤ m := by omega
            have hpm := prefixDrops_mono w hle
            by_cases heq : prefixDrops w (weight x) = prefixDrops w m
            · have hwx : w (weight x) = false := by
                cases h : w (weight x)
                · rfl
                · have := prefixDrops_eq_imp_mono w hle heq h
                  rw [hwm] at this; contradiction
              rw [decide_eq_false (by simp [hwx]; omega)]
            · rw [decide_eq_false (by omega)]
        rw [hwm] at ihm
        simp only [transCost, hwm, hwm1, hpd, dropStep, Nat.add_zero, ↓reduceIte,
                   Bool.false_eq_true, bne_iff_ne, ne_eq, not_false_eq_true, sumRange, hrho] at ihm ⊢
        omega
      · -- (true, false): DROP at r = m + 1 => deltaFn (prefixDrops w m + 1) = threshold n (m + 1)
        have hdel : deltaFn f hf (prefixDrops w m + 1) = threshold n (m + 1) := by
          funext x
          simp only [deltaFn, threshold, hphi x]
          have hpd1 : prefixDrops w (m + 1) = prefixDrops w m + 1 := by
            rw [hpd, hwm, hwm1]; rfl
          by_cases hge : m + 1 ≤ weight x
          · have hpm := prefixDrops_mono w hge
            rw [decide_eq_true hge, decide_eq_true (by omega)]
          · have hle : weight x ≤ m := by omega
            have hpm := prefixDrops_mono w hle
            rw [decide_eq_false hge, decide_eq_false (by omega)]
        rw [hwm] at ihm
        simp only [transCost, hwm, hwm1, hpd, dropStep, Nat.add_zero, ↓reduceIte,
                   Bool.false_eq_true, bne_iff_ne, ne_eq, Bool.true_eq_false, not_false_eq_true,
                   sumRange, hdel] at ihm ⊢
        omega
      · -- (true, true): no transition
        rw [hwm] at ihm
        simp only [transCost, hwm, hwm1, hpd, dropStep] at ihm ⊢
        simpa using ihm
  have hn := hinv n (Nat.le_refl n)
  rw [hn]
  unfold canonCost
  cases hwn : w n
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hrn : rhoFn f hf (prefixDrops w n) = fun _ => false := by
      funext x
      simp only [rhoFn, hphi x, hsym x]
      have hle := prefixDrops_mono w (weight_le x)
      by_cases heq : prefixDrops w (weight x) = prefixDrops w n
      · have hwx : w (weight x) = false := by
          cases h : w (weight x)
          · rfl
          · have := prefixDrops_eq_imp_mono w (weight_le x) heq h
            rw [hwn] at this; contradiction
        rw [decide_eq_false (by simp [hwx]; omega)]
      · rw [decide_eq_false (by omega)]
    have hsum : sumRange (prefixDrops w n + 1) (fun j => monoFormulaSize (rhoFn f hf j)) =
                sumRange (prefixDrops w n) (fun j => monoFormulaSize (rhoFn f hf j)) +
                monoFormulaSize (rhoFn f hf (prefixDrops w n)) := rfl
    rw [hsum, hrn, monoFormulaSize_const]
    omega
  · simp only [↓reduceIte]
    omega

/-! ### Exact Parity (`XOR_n`), `XNOR_n`, Exact-Weight `E_r^n`, and Cubic Lower Bound -/

/-- `n`-variable Parity function `XOR_n(x) = [weight x is odd]`. -/
def xorN (n : Nat) (x : Vert n) : Bool :=
  decide (weight x % 2 = 1)

/-- `n`-variable XNOR function `XNOR_n(x) = [weight x is even]`. -/
def xnorN (n : Nat) (x : Vert n) : Bool :=
  decide (weight x % 2 = 0)

/-- Exact-weight function `E_r^n(x) = [weight x = r]`. -/
def exactWeight (n r : Nat) (x : Vert n) : Bool :=
  decide (weight x = r)

theorem prefixDrops_xor (m : Nat) :
    prefixDrops (fun k => decide (k % 2 = 1)) m = m / 2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [prefixDrops, ih]
    have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · have h1' : (m + 1) % 2 = 1 := by omega
      simp [h0, h1', dropStep]; omega
    · have h0' : (m + 1) % 2 = 0 := by omega
      simp [h1, h0', dropStep]; omega

theorem prefixDrops_xnor (m : Nat) :
    prefixDrops (fun k => decide (k % 2 = 0)) m = (m + 1) / 2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [prefixDrops, ih]
    have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · have h1' : (m + 1) % 2 = 1 := by omega
      simp [h0, h1', dropStep]; omega
    · have h0' : (m + 1) % 2 = 0 := by omega
      simp [h1, h0', dropStep]; omega

theorem transList_xor (n : Nat) :
    transList n (fun k => decide (k % 2 = 1)) = (List.range n).map (· + 1) := by
  unfold transList
  apply List.filter_eq_self.mpr
  intro r hr
  rw [List.mem_map] at hr
  rcases hr with ⟨i, _, rfl⟩
  have hmod : i % 2 = 0 ∨ i % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · have h1' : (i + 1) % 2 = 1 := by omega
    simp [h0, h1']
  · have h0' : (i + 1) % 2 = 0 := by omega
    simp [h1, h0']

theorem transList_xnor (n : Nat) :
    transList n (fun k => decide (k % 2 = 0)) = (List.range n).map (· + 1) := by
  unfold transList
  apply List.filter_eq_self.mpr
  intro r hr
  rw [List.mem_map] at hr
  rcases hr with ⟨i, _, rfl⟩
  have hmod : i % 2 = 0 ∨ i % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · have h1' : (i + 1) % 2 = 1 := by omega
    simp [h0, h1']
  · have h0' : (i + 1) % 2 = 0 := by omega
    simp [h1, h0']

/-- **Theorem 3 Part 2a (Exact Negation-Optimal Parity Identity)**:
    `L^(⌊n/2⌋)(XOR_n) = ∑_{r=1}^n L_m(T_r^n)`. -/
theorem parity_negBudget_formulaSize_eq (n : Nat) :
    formulaSizeNegBudget (xorN n) (n / 2) =
    sumRange n (fun r => monoFormulaSize (threshold n (r + 1))) := by
  have hsym : ∀ x : Vert n, xorN n x = (fun k => decide (k % 2 = 1)) (weight x) := fun _ => rfl
  have h := symmetric_negBudget_formulaSize_eq (w := fun k => decide (k % 2 = 1)) hsym
  rw [prefixDrops_xor, transList_xor] at h
  rw [h, sumRange_eq_list_sum, List.map_map]
  rfl

/-- **Theorem 3 Part 2b (Exact Negation-Optimal XNOR Identity)**:
    `L^(⌈n/2⌉)(XNOR_n) = ∑_{r=1}^n L_m(T_r^n)`. -/
theorem xnor_negBudget_formulaSize_eq (n : Nat) :
    formulaSizeNegBudget (xnorN n) ((n + 1) / 2) =
    sumRange n (fun r => monoFormulaSize (threshold n (r + 1))) := by
  have hsym : ∀ x : Vert n, xnorN n x = (fun k => decide (k % 2 = 0)) (weight x) := fun _ => rfl
  have h := symmetric_negBudget_formulaSize_eq (w := fun k => decide (k % 2 = 0)) hsym
  rw [prefixDrops_xnor, transList_xnor] at h
  rw [h, sumRange_eq_list_sum, List.map_map]
  rfl

/-- Algebraic summation identity: `6 * ∑_{r=0}^{n-1} (r + 1) * (n - r) = n * (n + 1) * (n + 2)`. -/
theorem sum_khrapchenko_cubic (n : Nat) :
    6 * sumRange n (fun r => (r + 1) * (n - r)) = n * (n + 1) * (n + 2) := by
  have htri : ∀ m : Nat, 2 * sumRange m (fun r => r + 1) = m * (m + 1) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [sumRange, Nat.mul_add, ih]
      simp only [Nat.add_mul]
      omega
  induction n with
  | zero => rfl
  | succ n ih =>
    have hsplit : sumRange (n + 1) (fun r => (r + 1) * (n + 1 - r)) =
                  sumRange n (fun r => (r + 1) * (n - r)) + sumRange (n + 1) (fun r => r + 1) := by
      simp only [sumRange]
      have hsub1 : n + 1 - n = 1 := by omega
      rw [hsub1, Nat.mul_one]
      have hdiff : sumRange n (fun r => (r + 1) * (n + 1 - r)) =
                   sumRange n (fun r => (r + 1) * (n - r)) + sumRange n (fun r => r + 1) := by
        have hgen : ∀ m ≤ n,
            sumRange m (fun r => (r + 1) * (n + 1 - r)) =
            sumRange m (fun r => (r + 1) * (n - r)) + sumRange m (fun r => r + 1) := by
          intro m hm
          induction m with
          | zero => rfl
          | succ m ihm =>
            simp only [sumRange, ihm (by omega)]
            have hsub : n + 1 - m = (n - m) + 1 := by omega
            rw [hsub, Nat.mul_add, Nat.mul_one]
            omega
        exact hgen n (Nat.le_refl n)
      rw [hdiff]
      omega
    rw [hsplit, Nat.mul_add, ih]
    have ht := htri (n + 1)
    have h6 : 6 * sumRange (n + 1) (fun r => r + 1) = 3 * (2 * sumRange (n + 1) (fun r => r + 1)) := by omega
    rw [h6, ht]
    have hfact : n * (n + 1) * (n + 2) + 3 * ((n + 1) * (n + 2)) = (n + 1) * (n + 2) * (n + 3) := by
      have h1 : n * (n + 1) * (n + 2) = n * ((n + 1) * (n + 2)) := Nat.mul_assoc ..
      rw [h1, ← Nat.add_mul, Nat.mul_comm (n + 3)]
    exact hfact

/-- **Theorem 3 Part 2c (Unconditional Cubic Lower Bound for Negation-Optimal Parity Formulas)**:
    For every `n : Nat`,
      `n * (n + 1) * (n + 2) ≤ 6 * L^(⌊n/2⌋)(XOR_n)`. -/
theorem parity_negBudget_cubic_lower (n : Nat) :
    n * (n + 1) * (n + 2) ≤ 6 * formulaSizeNegBudget (xorN n) (n / 2) := by
  rw [parity_negBudget_formulaSize_eq, ← sum_khrapchenko_cubic n]
  apply Nat.mul_le_mul_left 6
  apply sumRange_le
  intro r hr
  have hk := khrapchenko_threshold_mono n (r + 1) (by omega) (by omega)
  have hsub : n - (r + 1) + 1 = n - r := by omega
  rwa [hsub] at hk

/-- **Theorem 3 Part 2d (Unconditional Cubic Lower Bound for Negation-Optimal XNOR Formulas)**:
    For every `n : Nat`,
      `n * (n + 1) * (n + 2) ≤ 6 * L^(⌈n/2⌉)(XNOR_n)`. -/
theorem xnor_negBudget_cubic_lower (n : Nat) :
    n * (n + 1) * (n + 2) ≤ 6 * formulaSizeNegBudget (xnorN n) ((n + 1) / 2) := by
  rw [xnor_negBudget_formulaSize_eq, ← sum_khrapchenko_cubic n]
  apply Nat.mul_le_mul_left 6
  apply sumRange_le
  intro r hr
  have hk := khrapchenko_threshold_mono n (r + 1) (by omega) (by omega)
  have hsub : n - (r + 1) + 1 = n - r := by omega
  rwa [hsub] at hk

/-- **Exact-Weight Corollary**: For `1 ≤ r < n`, `L^(1)(E_r^n) = L_m(T_r^n) + L_m(T_{r+1}^n)`. -/
theorem exactWeight_negBudget_formulaSize_eq (n r : Nat) (hr1 : 1 ≤ r) (hrn : r < n) :
    formulaSizeNegBudget (exactWeight n r) 1 =
    monoFormulaSize (threshold n r) + monoFormulaSize (threshold n (r + 1)) := by
  have hsym : ∀ x : Vert n, exactWeight n r x = (fun k => decide (k = r)) (weight x) := fun _ => rfl
  have h := symmetric_negBudget_formulaSize_eq (w := fun k => decide (k = r)) hsym
  have hpd : ∀ m : Nat, prefixDrops (fun k => decide (k = r)) m = if r < m then 1 else 0 := by
    intro m
    induction m with
    | zero => simp [prefixDrops]
    | succ m ih =>
      simp only [prefixDrops, ih]
      by_cases hm : m = r
      · subst hm; simp [dropStep]
      · by_cases hlt : r < m
        · have h1 : decide (m = r) = false := decide_eq_false hm
          have h2 : decide (m + 1 = r) = false := decide_eq_false (by omega)
          simp [h1, h2, dropStep, hlt, show r < m + 1 by omega]
        · have h1 : decide (m = r) = false := decide_eq_false hm
          have h2 : ¬ (r < m + 1) := by omega
          simp [h1, dropStep, hlt, h2]
  have htc : ∀ m : Nat, transCost n (fun k => decide (k = r)) m =
      (if r ≤ m then monoFormulaSize (threshold n r) else 0) +
      (if r + 1 ≤ m then monoFormulaSize (threshold n (r + 1)) else 0) := by
    intro m
    induction m with
    | zero => simp [transCost]; omega
    | succ m ih =>
      simp only [transCost, ih]
      by_cases hmr : m + 1 = r
      · subst hmr
        have h2 : ¬ (m + 1 ≤ m) := by omega
        have h3 : ¬ (m + 2 ≤ m) := by omega
        have h4 : ¬ (m + 2 ≤ m + 1) := by omega
        simp [h2, h3, h4]
      · by_cases hmr1 : m = r
        · subst hmr1
          have h2 : ¬ (m + 1 ≤ m) := by omega
          simp [h2]
        · have h1 : decide (m = r) = false := decide_eq_false hmr1
          have h2 : decide (m + 1 = r) = false := decide_eq_false hmr
          have hiff1 : (r ≤ m + 1) ↔ (r ≤ m) := by omega
          have hiff2 : (r + 1 ≤ m + 1) ↔ (r + 1 ≤ m) := by omega
          simp [h1, h2, hiff1, hiff2]
  unfold transList at h
  have htc_eq := transCost_eq_list_sum n (fun k => decide (k = r)) n
  rw [hpd n, ite_eq_left hrn, ← htc_eq, htc n] at h
  simp only [show r ≤ n by omega, show r + 1 ≤ n by omega, ↓reduceIte] at h
  exact h

/-! ### Block Composition `g ◇ (M_1, ..., M_m)` on Disjoint Variable Blocks -/

/-- Block-composed Boolean function `f(x) = g(M_0(block_0(x)), ..., M_{m-1}(block_{m-1}(x)))`
    on `m * b` variables partitioned into `m` disjoint blocks of size `b`. -/
def blockSlice {m b : Nat} (x : Vert (m * b)) (j : Fin m) : Vert b :=
  fun t => x ⟨j.val * b + t.val, by
    have hj := j.isLt
    have ht := t.isLt
    have hmul : (j.val + 1) * b ≤ m * b := Nat.mul_le_mul_right b hj
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega⟩

def blockEval {m b : Nat} (Ms : Fin m → Vert b → Bool) (x : Vert (m * b)) : Vert m :=
  fun j => Ms j (blockSlice x j)

def blockComp {m b : Nat} (g : Vert m → Bool) (Ms : Fin m → Vert b → Bool) (x : Vert (m * b)) : Bool :=
  g (blockEval Ms x)

theorem blockSlice_zeroVert (m b : Nat) (j : Fin m) :
    blockSlice (zeroVert (m * b)) j = zeroVert b := rfl

theorem blockSlice_oneVert (m b : Nat) (j : Fin m) :
    blockSlice (oneVert (m * b)) j = oneVert b := rfl

def MPath.cast {n : Nat} {u u' v v' : Vert n} (hu : u = u') (hv : v = v')
    (p : MPath u v) : MPath u' v' :=
  hu ▸ hv ▸ p

theorem MPath.drops_cast {n : Nat} (g : Vert n → Bool) {u u' v v' : Vert n}
    (hu : u = u') (hv : v = v') (p : MPath u v) :
    (p.cast hu hv).drops g = p.drops g := by
  subst hu; subst hv; rfl

theorem blockComp_lift_path {m b : Nat} (g : Vert m → Bool)
    {Ms : Fin m → Vert b → Bool} (hmono : ∀ j, IsMonotone (Ms j))
    {u v : Vert (m * b)} (p : MPath u v) :
    ∃ q : MPath (blockEval Ms u) (blockEval Ms v), p.drops (blockComp g Ms) = q.drops g := by
  have hcover_block : ∀ {x y : Vert (m * b)}, Cover x y →
      blockEval Ms x = blockEval Ms y ∨ Cover (blockEval Ms x) (blockEval Ms y) := by
    intro x y hcov
    rcases hcov with ⟨idx, _, rfl⟩
    have hbpos : 0 < b := by
      cases b with
      | zero => exact absurd idx.isLt (by simp)
      | succ _ => omega
    have hlt_bm : idx.val < b * m := by
      have hmul : b * m = m * b := Nat.mul_comm b m
      rw [hmul]; exact idx.isLt
    let j0 : Fin m := ⟨idx.val / b, Nat.div_lt_of_lt_mul hlt_bm⟩
    have hother : ∀ j : Fin m, j ≠ j0 → blockSlice (setBit x idx true) j = blockSlice x j := by
      intro j hne
      funext t
      simp only [blockSlice]
      have hlt_jt : j.val * b + t.val < m * b := by
        have hmul : (j.val + 1) * b ≤ m * b := Nat.mul_le_mul_right b j.isLt
        rw [Nat.add_mul, Nat.one_mul] at hmul
        have ht := t.isLt
        omega
      have hneq_idx : (⟨j.val * b + t.val, hlt_jt⟩ : Fin (m * b)) ≠ idx := by
        intro heq
        have hv : j.val * b + t.val = idx.val := congrArg Fin.val heq
        have hdiv : (j.val * b + t.val) / b = j.val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hbpos, Nat.div_eq_of_lt t.isLt, Nat.zero_add]
        apply hne; ext; simp only [j0, ← hv, hdiv]
      exact setBit_ne x true hneq_idx
    have hble_j0 : Ble (blockSlice x j0) (blockSlice (setBit x idx true) j0) :=
      fun t ht => ble_setBit_true x idx _ ht
    cases hx0 : Ms j0 (blockSlice x j0)
    · cases hy0 : Ms j0 (blockSlice (setBit x idx true) j0)
      · left; funext j; by_cases hj : j = j0
        · subst hj; simp [blockEval, hx0, hy0]
        · simp [blockEval, hother j hj]
      · right; refine ⟨j0, by simp [blockEval, hx0], ?_⟩
        funext j; by_cases hj : j = j0
        · subst hj; simp [blockEval, hy0]
        · simp [blockEval, setBit, hj, hother j hj]
    · have hy0 := hmono j0 _ _ hble_j0 hx0
      left; funext j; by_cases hj : j = j0
      · subst hj; simp [blockEval, hx0, hy0]
      · simp [blockEval, hother j hj]
  induction p with
  | nil _ => exact ⟨MPath.nil _, rfl⟩
  | @cons x y z hcov p ih =>
    rcases ih with ⟨q, hq⟩
    rcases hcover_block hcov with heq | hcov'
    · refine ⟨q.cast heq.symm rfl, ?_⟩
      simp only [MPath.drops, blockComp, heq]
      have hds0 : dropStep (g (blockEval Ms y)) (g (blockEval Ms y)) = 0 := by
        cases g (blockEval Ms y) <;> rfl
      rw [hds0, Nat.zero_add, hq, MPath.drops_cast]
    · exact ⟨MPath.cons hcov' q, by simp only [MPath.drops, blockComp, hq]⟩

theorem blockComp_chainTight {m b k : Nat} {g : Vert m → Bool} (hg : ChainTight g k)
    {Ms : Fin m → Vert b → Bool}
    (hmono : ∀ j, IsMonotone (Ms j))
    (h0 : ∀ j, Ms j (zeroVert b) = false)
    (h1 : ∀ j, Ms j (oneVert b) = true) :
    ChainTight (blockComp g Ms) k := by
  intro C
  rcases blockComp_lift_path g hmono C with ⟨q, hq⟩
  have hbe0 : blockEval Ms (zeroVert (m * b)) = zeroVert m := by
    funext j; simp [blockEval, blockSlice_zeroVert, h0 j, zeroVert]
  have hbe1 : blockEval Ms (oneVert (m * b)) = oneVert m := by
    funext j; simp [blockEval, blockSlice_oneVert, h1 j, oneVert]
  rw [hq, ← MPath.drops_cast g hbe0 hbe1 q]
  exact hg (q.cast hbe0 hbe1)

/-- **Theorem 3 Part 3 (Exact Formula Size for Block Compositions `g ◇ (M_1, ..., M_m)`)**: -/
theorem blockComp_negBudget_formulaSize_eq {m b k : Nat} {g : Vert m → Bool} (hg : ChainTight g k)
    {Ms : Fin m → Vert b → Bool}
    (hmono : ∀ j, IsMonotone (Ms j))
    (h0 : ∀ j, Ms j (zeroVert b) = false)
    (h1 : ∀ j, Ms j (oneVert b) = true) :
    formulaSizeNegBudget (blockComp g Ms) k =
    sumRange (k + 1) (fun j => monoFormulaSize (blockComp (rhoFn g hg j) Ms)) +
    sumRange k (fun i => monoFormulaSize (blockComp (deltaFn g hg (i + 1)) Ms)) := by
  let hf := blockComp_chainTight hg hmono h0 h1
  rw [chainTight_negBudget_formulaSize_eq hf]
  have hphi : ∀ x : Vert (m * b), potential (blockComp g Ms) hf x = potential g hg (blockEval Ms x) := by
    intro x
    rcases exists_mpath_from_zero x with ⟨p⟩
    rcases blockComp_lift_path g hmono p with ⟨q, hq⟩
    have hbe0 : blockEval Ms (zeroVert (m * b)) = zeroVert m := by
      funext j; simp [blockEval, blockSlice_zeroVert, h0 j, zeroVert]
    rw [← potential_eq_drops hf p, hq, ← MPath.drops_cast g hbe0 rfl q]
    exact potential_eq_drops hg (q.cast hbe0 rfl)
  unfold canonCost
  congr 1
  · apply sumRange_congr; intro j _
    congr 1; funext x; simp [rhoFn, blockComp, hphi x]
  · apply sumRange_congr; intro i _
    congr 1; funext x; simp [deltaFn, blockComp, hphi x]

end NegationTightFormulas
