module

public import Maj3FormulaSize.Defs

@[expose] public section

namespace Maj3FormulaSize



theorem list_nodup_map {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, hnd'⟩
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd'⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfab⟩
    exact ha ((hinj b a hfab) ▸ hb)

theorem list_nodup_append {α : Type} {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hdisj : ∀ x, x ∈ l₁ → x ∉ l₂) :
    (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => simpa using h₂
  | cons a as ih =>
    rcases List.nodup_cons.mp h₁ with ⟨ha, h₁'⟩
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih h₁' (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
    intro hmem
    rcases List.mem_append.mp hmem with h | h
    · exact ha h
    · exact hdisj a (List.mem_cons_self ..) h

theorem list_nodup_flatMap {α β : Type} {f : α → List β} {l : List α}
    (hnd : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a b, a ∈ l → b ∈ l → a ≠ b → ∀ x, x ∈ f a → x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, hnd'⟩
    rw [List.flatMap_cons]
    refine list_nodup_append (hf a (List.mem_cons_self ..)) ?_ ?_
    · exact ih hnd' (fun b hb => hf b (List.mem_cons_of_mem a hb))
        (fun b c hb hc hne => hdisj b c (List.mem_cons_of_mem a hb) (List.mem_cons_of_mem a hc) hne)
    · intro x hxa hxas
      rcases List.mem_flatMap.mp hxas with ⟨b, hb, hxb⟩
      have hne : a ≠ b := fun heq => ha (heq ▸ hb)
      exact hdisj a b (List.mem_cons_self ..) (List.mem_cons_of_mem a hb) hne x hxa hxb

theorem list_sum_flatMap {α : Type} (l : List α) (f : α → List Nat) :
    (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp [List.flatMap_cons, List.sum_append, ih]




theorem formulaSizeStar_op_le {α : Type} (op : GateOp)
    (u v : (α → Bool) → Bool) (hu : HasFormula u) (hv : HasFormula v) :
    formulaSizeStar (fun env => op.eval (u env) (v env)) ≤
      formulaSizeStar u + formulaSizeStar v := by
  by_cases hcu : IsConstant u
  · rcases hcu with ⟨bu, hbu⟩
    rw [formulaSizeStar_eq_zero_of_const ⟨bu, hbu⟩, Nat.zero_add]
    by_cases hba : bu = op.absorb
    · subst hba
      have hc : IsConstant (fun env => op.eval (u env) (v env)) :=
        ⟨op.absorb, fun env => by dsimp only; rw [hbu env]; exact op.eval_absorb_left _⟩
      rw [formulaSizeStar_eq_zero_of_const hc]; exact Nat.zero_le _
    · have hbn : bu = op.neutral := by
        cases op <;> cases bu <;> simp_all [GateOp.absorb, GateOp.neutral]
      subst hbn
      have heq : (fun env => op.eval (u env) (v env)) = v := funext fun env => by
        change op.eval (u env) (v env) = v env
        rw [hbu env]; exact op.eval_neutral_left _
      rw [heq]; exact Nat.le_refl _
  · by_cases hcv : IsConstant v
    · rcases hcv with ⟨bv, hbv⟩
      rw [formulaSizeStar_eq_zero_of_const ⟨bv, hbv⟩, Nat.add_zero]
      by_cases hba : bv = op.absorb
      · subst hba
        have hc : IsConstant (fun env => op.eval (u env) (v env)) :=
          ⟨op.absorb, fun env => by dsimp only; rw [hbv env]; exact op.eval_absorb_right _⟩
        rw [formulaSizeStar_eq_zero_of_const hc]; exact Nat.zero_le _
      · have hbn : bv = op.neutral := by
          cases op <;> cases bv <;> simp_all [GateOp.absorb, GateOp.neutral]
        subst hbn
        have heq : (fun env => op.eval (u env) (v env)) = u := funext fun env => by
          change op.eval (u env) (v env) = u env
          rw [hbv env]; exact op.eval_neutral_right _
        rw [heq]; exact Nat.le_refl _
    · rw [formulaSizeStar_eq_of_not_const hcu, formulaSizeStar_eq_of_not_const hcv]
      rcases exists_min_formula hu with ⟨Tu, hTu, hsu⟩
      rcases exists_min_formula hv with ⟨Tv, hTv, hsv⟩
      have hev : (Formula.node op Tu Tv).eval = fun env => op.eval (u env) (v env) := by
        funext env; simp [Formula.eval, hTu, hTv]
      have hle := formulaSizeStar_le (Formula.node op Tu Tv) hev
      simp only [Formula.size, hsu, hsv] at hle
      exact hle


theorem hasFormula_fnNeg {α : Type} {f : (α → Bool) → Bool} (hf : HasFormula f) :
    HasFormula (fnNeg f) := by
  rcases hf with ⟨T, hT⟩
  exact ⟨T.neg, funext fun env => by simp [fnNeg, hT]⟩

theorem formulaSize_fnNeg {α : Type} (f : (α → Bool) → Bool) :
    formulaSize (fnNeg f) = formulaSize f := by
  by_cases hf : HasFormula f
  · have hfn : HasFormula (fnNeg f) := hasFormula_fnNeg hf
    apply Nat.le_antisymm
    · rcases exists_min_formula hf with ⟨T, hT, hsz⟩
      have hle : formulaSize (fnNeg f) ≤ T.neg.size :=
        formulaSize_le T.neg (funext fun env => by simp [fnNeg, hT])
      simpa [hsz] using hle
    · rcases exists_min_formula hfn with ⟨T, hT, hsz⟩
      have hle : formulaSize f ≤ T.neg.size :=
        formulaSize_le T.neg (funext fun env => by
          have := congrFun hT env; simp [fnNeg] at this ⊢; simp [this])
      simpa [hsz] using hle
  · have hfn : ¬ HasFormula (fnNeg f) := fun ⟨T, hT⟩ => hf ⟨T.neg, funext fun env => by
      have := congrFun hT env; simp [fnNeg] at this ⊢; simp [this]⟩
    simp [formulaSize, hf, hfn]


theorem hasFormula_fnDual {α : Type} {f : (α → Bool) → Bool} (hf : HasFormula f) :
    HasFormula (fnDual f) := by
  rcases hf with ⟨T, hT⟩
  exact ⟨T.dual, funext fun env => by simp [fnDual, hT]⟩

theorem fnDual_fnDual {α : Type} (f : (α → Bool) → Bool) : fnDual (fnDual f) = f := by
  funext env; simp [fnDual]

theorem formulaSize_fnDual {α : Type} (f : (α → Bool) → Bool) :
    formulaSize (fnDual f) = formulaSize f := by
  by_cases hf : HasFormula f
  · have hfd : HasFormula (fnDual f) := hasFormula_fnDual hf
    apply Nat.le_antisymm
    · rcases exists_min_formula hf with ⟨T, hT, hsz⟩
      have hle : formulaSize (fnDual f) ≤ T.dual.size :=
        formulaSize_le T.dual (funext fun env => by simp [fnDual, hT])
      simpa [hsz] using hle
    · rcases exists_min_formula hfd with ⟨T, hT, hsz⟩
      have hle : formulaSize f ≤ T.dual.size :=
        formulaSize_le T.dual (funext fun env => by
          have := congrFun hT (fun v => !(env v))
          simp [fnDual] at this ⊢; exact this)
      simpa [hsz] using hle
  · have hfd : ¬ HasFormula (fnDual f) := fun h => hf (by rw [← fnDual_fnDual f]; exact hasFormula_fnDual h)
    simp [formulaSize, hf, hfd]


theorem formulaSize_le_of_mapVars {α β : Type} (φ : α → β) (flip : α → Bool)
    {f : (α → Bool) → Bool} {g : (β → Bool) → Bool}
    (hf : HasFormula f)
    (heq : ∀ env : β → Bool, g env = f (fun v => if flip v then !(env (φ v)) else env (φ v))) :
    formulaSize g ≤ formulaSize f := by
  rcases exists_min_formula hf with ⟨T, hT, hsz⟩
  have hle : formulaSize g ≤ (T.mapVars φ flip).size :=
    formulaSize_le (T.mapVars φ flip) (funext fun env => by
      rw [Formula.eval_mapVars, hT, heq])
  simpa [hsz] using hle

theorem formulaSize_eq_of_npn {α β : Type} (φ : α → β) (ψ : β → α)
    (hψφ : ∀ a, ψ (φ a) = a)
    (flip : α → Bool)
    {f : (α → Bool) → Bool} {g : (β → Bool) → Bool}
    (hf : HasFormula f)
    (heq : ∀ env : β → Bool, g env = f (fun v => if flip v then !(env (φ v)) else env (φ v))) :
    formulaSize g = formulaSize f := by
  have hg : HasFormula g := by
    rcases hf with ⟨T, hT⟩
    exact ⟨T.mapVars φ flip, funext fun env => by rw [Formula.eval_mapVars, hT, heq]⟩
  apply Nat.le_antisymm
  · exact formulaSize_le_of_mapVars φ flip hf heq
  · refine formulaSize_le_of_mapVars ψ (fun b => flip (ψ b)) hg (fun env => ?_)
    rw [heq]
    congr 1; funext a
    simp only [hψφ]
    cases flip a <;> simp


theorem eval_updateEnv_of_varCount_zero {α : Type} [DecidableEq α]
    (i : α) (T : Formula α) (hzero : T.varCount i = 0) (env : α → Bool) :
    T.eval (Formula.updateEnv env i false) = T.eval (Formula.updateEnv env i true) := by
  induction T with
  | lit v pol =>
    simp only [Formula.varCount] at hzero
    have hne : v ≠ i := by intro h; simp [h] at hzero
    simp [Formula.eval, Formula.updateEnv, hne]
  | node op l r ihl ihr =>
    simp only [Formula.varCount] at hzero
    have hl : l.varCount i = 0 := by omega
    have hr : r.varCount i = 0 := by omega
    simp [Formula.eval, ihl hl, ihr hr]


theorem varCount_pos_of_dependsOn {α : Type} [DecidableEq α] {f : (α → Bool) → Bool}
    {i : α} (hdep : DependsOn f i) (T : Formula α) (hT : T.eval = f) :
    1 ≤ T.varCount i := by
  cases Nat.eq_zero_or_pos (T.varCount i) with
  | inr hpos => exact hpos
  | inl hzero =>
    exfalso
    rcases hdep with ⟨env, hne⟩
    rw [← hT] at hne
    exact hne (eval_updateEnv_of_varCount_zero i T hzero env)


theorem restrict_eq_inr_of_not_const {α : Type} {f : (α → Bool) → Bool}
    (assign : α → Option Bool) (T : Formula α) (hT : T.eval = f)
    (hnc : ¬ IsConstant (fnRestrict assign f)) :
    ∃ T', T.restrict assign = .inr T' ∧ T'.eval = fnRestrict assign f := by
  cases h : T.restrict assign with
  | inl b =>
    exfalso; apply hnc; refine ⟨b, fun env => ?_⟩
    have := T.eval_restrict assign env
    rw [h, hT] at this
    exact this.symm
  | inr T' =>
    refine ⟨T', rfl, funext fun env => ?_⟩
    have := T.eval_restrict assign env
    rw [h, hT] at this
    exact this


theorem formulaSize_comp_le {n m : Nat}
    {f : (Fin n → Bool) → Bool} {g : (Fin m → Bool) → Bool}
    (hf : HasFormula f) (hg : HasFormula g) :
    formulaSize (comp f g) ≤ formulaSize f * formulaSize g := by
  rcases exists_min_formula hf with ⟨Tf, hTf, hsf⟩
  rcases exists_min_formula hg with ⟨Tg, hTg, hsg⟩
  let sub : Fin n → Formula (Fin (n * m)) :=
    fun i => Tg.mapVars (fun j => blockIdx i j) (fun _ => false)
  let T := Tf.subst sub
  have hT : T.eval = comp f g := by
    funext env
    simp only [T, Formula.eval_subst, hTf, comp, sub, Formula.eval_mapVars, hTg]
    simp
  have hle : formulaSize (comp f g) ≤ T.size := formulaSize_le T hT
  have hsz : T.size ≤ Tf.size * formulaSize g :=
    Formula.size_subst_le sub (formulaSize g) (fun i => by simp [sub, hsg]) Tf
  rw [hsf] at hsz
  exact Nat.le_trans hle hsz


theorem formulaDepth_comp_le {n m : Nat}
    {f : (Fin n → Bool) → Bool} {g : (Fin m → Bool) → Bool}
    (hf : HasFormula f) (hg : HasFormula g) :
    formulaDepth (comp f g) ≤ formulaDepth f + formulaDepth g := by
  rcases exists_min_depth_formula hf with ⟨Tf, hTf, hdf⟩
  rcases exists_min_depth_formula hg with ⟨Tg, hTg, hdg⟩
  let sub : Fin n → Formula (Fin (n * m)) :=
    fun i => Tg.mapVars (fun j => blockIdx i j) (fun _ => false)
  let T := Tf.subst sub
  have hT : T.eval = comp f g := by
    funext env
    simp only [T, Formula.eval_subst, hTf, comp, sub, Formula.eval_mapVars, hTg]
    simp
  have hle : formulaDepth (comp f g) ≤ T.depth := formulaDepth_le T hT
  have hd : T.depth ≤ Tf.depth + formulaDepth g :=
    Formula.depth_subst_le sub (formulaDepth g) (fun i => by simp [sub, hdg]) Tf
  rw [hdf] at hd
  exact Nat.le_trans hle hd



theorem varCountSum_ge_of_projection {α β : Type} [DecidableEq α] [DecidableEq β]
    {F : (α → Bool) → Bool} {f₁ : (β → Bool) → Bool}
    (T : Formula α) (hT : T.eval = F)
    (U : List α) (hU : U.Nodup)
    (assign : α → Option Bool) (hassign : ∀ x, x ∉ U → (assign x).isSome)
    (π : α → β)
    (hnc : ¬ IsConstant f₁)
    (hmatch : ∀ env : β → Bool,
      F (Formula.applyAssign assign (fun x => env (π x))) = f₁ env) :
    formulaSize f₁ ≤ T.varCountSum U := by
  have hnc' : ¬ IsConstant (fnRestrict assign F) := by
    rintro ⟨b, hb⟩; apply hnc; refine ⟨b, fun env => ?_⟩
    rw [← hmatch env]; exact hb (fun x => env (π x))
  obtain ⟨T', hres, hT'⟩ := restrict_eq_inr_of_not_const assign T hT hnc'
  have hmemU : ∀ x, T'.varCount x ≠ 0 → x ∈ U := by
    intro x hne
    exact Classical.byContradiction fun hnot => by
      have hsome := hassign x hnot
      cases ha : assign x with
      | none => simp [ha] at hsome
      | some b => exact hne (Formula.varCount_restrict_eq_zero_of_some assign x b ha T T' hres)
  have hsz_eq : T'.varCountSum U = T'.size := by
    have aux : ∀ (S : Formula α), (∀ x, S.varCount x ≠ 0 → x ∈ U) → S.varCountSum U = S.size := by
      intro S
      induction S with
      | lit v pol =>
        intro hv
        rw [Formula.varCountSum_lit_of_nodup hU]
        have hvU : v ∈ U := hv v (by simp [Formula.varCount])
        simp [hvU, Formula.size]
      | node op l r ihl ihr =>
        intro hlr
        rw [Formula.varCountSum_node]
        have hl := ihl (fun x hx => hlr x (by simp [Formula.varCount]; omega))
        have hr := ihr (fun x hx => hlr x (by simp [Formula.varCount]; omega))
        simp [Formula.size, hl, hr]
    exact aux T' hmemU
  have hsum_le : T'.varCountSum U ≤ T.varCountSum U := by
    have aux : ∀ (xs : List α), T'.varCountSum xs ≤ T.varCountSum xs := by
      intro xs
      induction xs with
      | nil => simp [Formula.varCountSum]
      | cons x xs ih =>
        simp only [Formula.varCountSum_cons]
        have := Formula.varCount_restrict_le assign x T T' hres
        omega
    exact aux U
  let Tβ := T'.mapVars π (fun _ => false)
  have hTβ : Tβ.eval = f₁ := by
    funext env
    simp only [Tβ, Formula.eval_mapVars]
    have hev : T'.eval (fun x => env (π x)) = fnRestrict assign F (fun x => env (π x)) :=
      congrFun hT' _
    simpa [fnRestrict, hmatch env] using hev
  have hle : formulaSize f₁ ≤ Tβ.size := formulaSize_le Tβ hTβ
  simp only [Tβ, Formula.size_mapVars] at hle
  omega


theorem exists_min_in_fin {m : Nat} (hm : 0 < m) (w : Fin m → Nat) :
    ∃ j₀ : Fin m, m * w j₀ ≤ ((List.finRange m).map w).sum := by
  have aux : ∀ (k : Nat) (hk : k ≤ m) (hkpos : 0 < k),
      ∃ j₀ : Fin m, j₀.val < k ∧
        k * w j₀ ≤ ((List.finRange k).map (fun j => w ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)).sum := by
    intro k
    induction k with
    | zero => intro _ h0; omega
    | succ k ih =>
      intro hk _
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨⟨0, hk⟩, by omega, ?_⟩
        simp [List.finRange]
      · obtain ⟨j₁, hj₁lt, hj₁le⟩ := ih (Nat.le_of_succ_le hk) (by omega)
        let jlast : Fin m := ⟨k, hk⟩
        have hsum : ((List.finRange (k + 1)).map (fun j => w ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)).sum =
            ((List.finRange k).map (fun j => w ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hk)⟩)).sum + w jlast := by
          rw [List.finRange_succ_last, List.map_append, List.sum_append]
          simp [jlast, List.map_map]
          rfl
        rw [hsum]
        by_cases hcmp : w j₁ ≤ w jlast
        · refine ⟨j₁, by omega, ?_⟩
          have : (k + 1) * w j₁ = k * w j₁ + w j₁ := by rw [Nat.add_mul, Nat.one_mul]
          omega
        · refine ⟨jlast, by simp [jlast], ?_⟩
          have h1 : k * w jlast ≤ k * w j₁ := Nat.mul_le_mul_left k (by omega)
          have : (k + 1) * w jlast = k * w jlast + w jlast := by rw [Nat.add_mul, Nat.one_mul]
          omega
  obtain ⟨j₀, _, hle⟩ := aux m (Nat.le_refl m) hm
  exact ⟨j₀, hle⟩



theorem lemma2_comp_lower {n m : Nat} (hn : 0 < n) (hm : 0 < m)
    (f : (Fin n → Bool) → Bool) (hnc : ¬ IsConstant f)
    (g : (Fin m → Bool) → Bool) (hdep : DependsOnAll g) :
    m * formulaSize f ≤ formulaSize (comp f g) := by
  have hfg : HasFormula (comp f g) := hasFormula_fin (Nat.mul_pos hn hm) (comp f g)
  rcases exists_min_formula hfg with ⟨T, hT, hsz⟩
  rw [← hsz]
  have hmin : ∀ i : Fin n, ∃ j₀ : Fin m,
      m * T.varCount (blockIdx i j₀) ≤
        ((List.finRange m).map (fun j => T.varCount (blockIdx i j))).sum :=
    fun i => exists_min_in_fin hm (fun j => T.varCount (blockIdx i j))
  let j₀ : Fin n → Fin m := fun i => Classical.choose (hmin i)
  have hj₀ : ∀ i : Fin n,
      m * T.varCount (blockIdx i (j₀ i)) ≤
        ((List.finRange m).map (fun j => T.varCount (blockIdx i j))).sum :=
    fun i => Classical.choose_spec (hmin i)
  let w : Fin n → (Fin m → Bool) := fun i => Classical.choose (hdep (j₀ i))
  have hw : ∀ i : Fin n,
      g (Formula.updateEnv (w i) (j₀ i) false) ≠ g (Formula.updateEnv (w i) (j₀ i) true) :=
    fun i => Classical.choose_spec (hdep (j₀ i))
  let flip : Fin n → Bool := fun i => g (Formula.updateEnv (w i) (j₀ i) false)
  have hblock_val : ∀ (i : Fin n) (b : Bool),
      g (Formula.updateEnv (w i) (j₀ i) b) = (if flip i then !b else b) := by
    intro i b
    have hne := hw i
    cases h0 : g (Formula.updateEnv (w i) (j₀ i) false) <;>
    cases h1 : g (Formula.updateEnv (w i) (j₀ i) true) <;>
    cases b <;> simp_all [flip]
  let decodeI : Fin (n * m) → Fin n := fun p =>
    ⟨p.val / m, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.isLt (Nat.mul_comm n m))⟩
  let decodeJ : Fin (n * m) → Fin m := fun p => ⟨p.val % m, Nat.mod_lt _ hm⟩
  have hdec_block : ∀ (i : Fin n) (j : Fin m),
      decodeI (blockIdx i j) = i ∧ decodeJ (blockIdx i j) = j := by
    intro i j
    constructor
    · apply Fin.ext; dsimp only [decodeI, blockIdx]
      rw [Nat.mul_comm i.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    · apply Fin.ext; dsimp only [decodeJ, blockIdx]
      rw [Nat.mul_comm i.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have hblock_dec : ∀ p : Fin (n * m), blockIdx (decodeI p) (decodeJ p) = p := by
    intro p; apply Fin.ext; dsimp only [blockIdx, decodeI, decodeJ]
    rw [Nat.mul_comm, Nat.div_add_mod]
  let assign : Fin (n * m) → Option Bool := fun p =>
    if decodeJ p = j₀ (decodeI p) then none else some (w (decodeI p) (decodeJ p))
  let U : List (Fin (n * m)) := (List.finRange n).map (fun i => blockIdx i (j₀ i))
  have hU_inj : ∀ i₁ i₂ : Fin n, blockIdx i₁ (j₀ i₁) = blockIdx i₂ (j₀ i₂) → i₁ = i₂ := by
    intro i₁ i₂ h
    have := congrArg decodeI h
    simpa [(hdec_block i₁ (j₀ i₁)).1, (hdec_block i₂ (j₀ i₂)).1] using this
  have hU_nodup : U.Nodup :=
    list_nodup_map hU_inj (List.nodup_finRange n)
  let fFlip : (Fin n → Bool) → Bool := fun env => f (fun i => if flip i then !(env i) else env i)
  have hnc_flip : ¬ IsConstant fFlip := by
    rintro ⟨b, hb⟩; apply hnc; refine ⟨b, fun env => ?_⟩
    have := hb (fun i => if flip i then !(env i) else env i)
    simp only [fFlip] at this
    have heq : (fun i => if flip i then !(if flip i then !(env i) else env i) else if flip i then !(env i) else env i) = env := by
      funext i; cases flip i <;> simp
    rwa [heq] at this
  have hproj : formulaSize fFlip ≤ T.varCountSum U := by
    refine varCountSum_ge_of_projection T hT U hU_nodup assign ?_ decodeI hnc_flip ?_
    · intro p hp
      simp only [assign]
      split
      · rename_i heq
        exfalso; apply hp
        rw [← hblock_dec p, heq]
        exact List.mem_map.mpr ⟨decodeI p, List.mem_finRange _, rfl⟩
      · rfl
    · intro env
      simp only [comp, fFlip]
      congr 1; funext i
      rw [← hblock_val i (env i)]
      congr 1; funext j
      simp only [Formula.applyAssign, assign, (hdec_block i j).1, (hdec_block i j).2, Formula.updateEnv]
      split <;> simp
  have hsz_flip : formulaSize fFlip = formulaSize f :=
    formulaSize_eq_of_npn id id (fun _ => rfl) flip (hasFormula_fin hn f) (fun _ => rfl)
  rw [hsz_flip] at hproj
  have hsum_U : T.varCountSum U = ((List.finRange n).map (fun i => T.varCount (blockIdx i (j₀ i)))).sum := by
    simp [Formula.varCountSum, U, List.map_map]
    rfl
  have hmul_sum : ∀ (L : List (Fin n)) (g1 g2 : Fin n → Nat),
      (∀ i, m * g1 i ≤ g2 i) → m * (L.map g1).sum ≤ (L.map g2).sum := by
    intro L g1 g2 hle
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      have := hle a; omega
  have h1 : m * T.varCountSum U ≤
      ((List.finRange n).map (fun i => ((List.finRange m).map (fun j => T.varCount (blockIdx i j))).sum)).sum := by
    rw [hsum_U]
    exact hmul_sum _ _ _ hj₀
  let allBlocks : List (Fin (n * m)) :=
    (List.finRange n).flatMap (fun i => (List.finRange m).map (fun j => blockIdx i j))
  have hall_nodup : allBlocks.Nodup := by
    refine list_nodup_flatMap (List.nodup_finRange n) ?_ ?_
    · intro i _
      exact list_nodup_map (fun j₁ j₂ h => by
        have := congrArg decodeJ h
        simpa [(hdec_block i j₁).2, (hdec_block i j₂).2] using this) (List.nodup_finRange m)
    · intro i₁ i₂ _ _ hne p hp₁ hp₂
      rcases List.mem_map.mp hp₁ with ⟨j₁, _, rfl⟩
      rcases List.mem_map.mp hp₂ with ⟨j₂, _, heq⟩
      have := congrArg decodeI heq
      rw [(hdec_block i₁ j₁).1, (hdec_block i₂ j₂).1] at this
      exact hne this.symm
  have hall_sum :
      ((List.finRange n).map (fun i => ((List.finRange m).map (fun j => T.varCount (blockIdx i j))).sum)).sum =
      T.varCountSum allBlocks := by
    simp only [Formula.varCountSum, allBlocks, List.map_flatMap, list_sum_flatMap, List.map_map]
    rfl
  have hle_size : T.varCountSum allBlocks ≤ T.size :=
    Formula.varCountSum_le_size_of_nodup hall_nodup T
  have h2 : m * formulaSize f ≤ m * T.varCountSum U := Nat.mul_le_mul_left m hproj
  omega



theorem comp_readOnce_formula_size {n m : Nat} (hn : 0 < n) (hm : 0 < m)
    (f : (Fin n → Bool) → Bool) (hnc : ¬ IsConstant f)
    (h : (Fin m → Bool) → Bool) (hdep : DependsOnAll h) (hro : formulaSize h = m) :
    formulaSize (comp f h) = m * formulaSize f := by
  apply Nat.le_antisymm
  · have hup := formulaSize_comp_le (hasFormula_fin hn f) (hasFormula_fin hm h)
    rw [hro] at hup
    exact Nat.le_trans hup (by rw [Nat.mul_comm]; exact Nat.le_refl _)
  · exact lemma2_comp_lower hn hm f hnc h hdep

end Maj3FormulaSize
