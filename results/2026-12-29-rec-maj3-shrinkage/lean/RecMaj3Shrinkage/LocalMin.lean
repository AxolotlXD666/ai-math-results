module

public import RecMaj3Shrinkage.Defs

@[expose] public section

namespace RecMaj3Shrinkage

/-- Local minimality: no leaf's variable appears in its sibling subtree. -/
def LocalMin {α : Type} [DecidableEq α] : Formula α → Prop
  | .lit _ _ => True
  | .node _ l r =>
    LocalMin l ∧ LocalMin r ∧
    (∀ v pol, l = .lit v pol → r.varCount v = 0) ∧
    (∀ v pol, r = .lit v pol → l.varCount v = 0)

theorem localMin_mapVars_of_inj {α β : Type} [DecidableEq α] [DecidableEq β]
    {φ : α → β} (hinj : ∀ a₁ a₂, φ a₁ = φ a₂ → a₁ = a₂)
    {T : Formula α} (hmin : LocalMin T) : LocalMin (T.mapVars φ) := by
  induction T with
  | lit _ _ => trivial
  | node op l r ihl ihr =>
    rcases hmin with ⟨hl, hr, hlr, hrl⟩
    refine ⟨ihl hl, ihr hr, ?_, ?_⟩
    · intro v pol hl_eq
      cases l with
      | lit v₀ pol₀ =>
        simp only [Formula.mapVars] at hl_eq
        injection hl_eq with hv hpol
        subst hv
        rw [Formula.varCount_mapVars_of_inj hinj v₀ r]
        exact hlr v₀ pol₀ rfl
      | node _ _ _ => simp [Formula.mapVars] at hl_eq
    · intro v pol hr_eq
      cases r with
      | lit v₀ pol₀ =>
        simp only [Formula.mapVars] at hr_eq
        injection hr_eq with hv hpol
        subst hv
        rw [Formula.varCount_mapVars_of_inj hinj v₀ l]
        exact hrl v₀ pol₀ rfl
      | node _ _ _ => simp [Formula.mapVars] at hr_eq

/-- Subbotovskaya sibling elimination: if `T` is not locally minimal, it can be replaced
    by a semantically equivalent constant or strictly smaller formula (preserving monotonicity). -/
theorem shrink_of_not_localMin {α : Type} [DecidableEq α] (T : Formula α)
    (hnot : ¬ LocalMin T) :
    ∃ res : Sum Bool (Formula α),
      (∀ env, (match res with | .inl b => b | .inr T' => T'.eval env) = T.eval env) ∧
      (match res with | .inl _ => True | .inr T' => T'.size < T.size ∧ (T.IsMonotone → T'.IsMonotone)) := by
  induction T with
  | lit _ _ => exact absurd trivial hnot
  | node op l r ihl ihr =>
    by_cases hml : LocalMin l
    · by_cases hmr : LocalMin r
      · by_cases hlr : ∀ v pol, l = .lit v pol → r.varCount v = 0
        · -- Then `r = .lit v pol` and `0 < l.varCount v`
          have hrl_ex : ∃ v pol, r = .lit v pol ∧ 0 < l.varCount v := by
            apply Classical.byContradiction
            intro hnone
            apply hnot
            refine ⟨hml, hmr, hlr, fun v pol hr_eq => ?_⟩
            apply Classical.byContradiction
            intro hne
            exact hnone ⟨v, pol, hr_eq, Nat.pos_of_ne_zero hne⟩
          rcases hrl_ex with ⟨v, pol, rfl, hpos⟩
          let neutVal : Bool := if pol then op.neutral else !op.neutral
          have hlit_abs : Formula.evalLit pol (!neutVal) = op.absorb := by
            cases op <;> cases pol <;> rfl
          have hsem : ∀ env,
              op.eval (l.eval (Formula.updateEnv env v neutVal)) (Formula.evalLit pol (env v)) =
              op.eval (l.eval env) (Formula.evalLit pol (env v)) := by
            intro env
            by_cases hv : env v = neutVal
            · have hupd : Formula.updateEnv env v neutVal = env := by
                funext x; simp only [Formula.updateEnv]; split
                · rename_i hx; subst hx; exact hv.symm
                · rfl
              rw [hupd]
            · have hv2 : env v = !neutVal := by cases h1 : env v <;> cases h2 : neutVal <;> simp_all
              rw [hv2, hlit_abs, GateOp.eval_absorb_right, GateOp.eval_absorb_right]
          cases hres : l.restrict (Formula.singleAssign v neutVal) with
          | inl b =>
            have hev_b : ∀ env, b = l.eval (Formula.updateEnv env v neutVal) := fun env => by
              have := Formula.eval_restrict (Formula.singleAssign v neutVal) l env
              rw [hres, Formula.applyAssign_singleAssign] at this
              exact this
            by_cases hba : b = op.absorb
            · subst hba
              refine ⟨.inl op.absorb, fun env => ?_, trivial⟩
              simp only [Formula.eval]
              rw [← hsem env, ← hev_b env, GateOp.eval_absorb_left]
            · have hbn : b = op.neutral := by
                cases op <;> cases b <;> simp_all [GateOp.absorb, GateOp.neutral]
              subst hbn
              refine ⟨.inr (.lit v pol), fun env => ?_, ?_, ?_⟩
              · simp only [Formula.eval]
                rw [← hsem env, ← hev_b env, GateOp.eval_neutral_left]
              · have := l.size_pos; simp [Formula.size]; omega
              · intro hm; exact hm.2
          | inr l' =>
            have hev_l' : ∀ env, l'.eval env = l.eval (Formula.updateEnv env v neutVal) := fun env => by
              have := Formula.eval_restrict (Formula.singleAssign v neutVal) l env
              rw [hres, Formula.applyAssign_singleAssign] at this
              exact this
            have hlt : l'.size < l.size :=
              Formula.size_restrict_lt_of_varCount_pos (Formula.singleAssign v neutVal) v neutVal
                (by simp [Formula.singleAssign]) hpos hres
            refine ⟨.inr (.node op l' (.lit v pol)), fun env => ?_, ?_, ?_⟩
            · simp only [Formula.eval]
              rw [hev_l' env, hsem env]
            · simp [Formula.size]; omega
            · intro hm
              exact ⟨Formula.isMonotone_restrict _ hm.1 hres, hm.2⟩
        · -- `l = .lit v pol` and `0 < r.varCount v`
          have hlr_ex : ∃ v pol, l = .lit v pol ∧ 0 < r.varCount v := by
            apply Classical.byContradiction
            intro hnone
            apply hlr
            intro v pol hl_eq
            apply Classical.byContradiction
            intro hne
            exact hnone ⟨v, pol, hl_eq, Nat.pos_of_ne_zero hne⟩
          rcases hlr_ex with ⟨v, pol, rfl, hpos⟩
          let neutVal : Bool := if pol then op.neutral else !op.neutral
          have hlit_abs : Formula.evalLit pol (!neutVal) = op.absorb := by
            cases op <;> cases pol <;> rfl
          have hsem : ∀ env,
              op.eval (Formula.evalLit pol (env v)) (r.eval (Formula.updateEnv env v neutVal)) =
              op.eval (Formula.evalLit pol (env v)) (r.eval env) := by
            intro env
            by_cases hv : env v = neutVal
            · have hupd : Formula.updateEnv env v neutVal = env := by
                funext x; simp only [Formula.updateEnv]; split
                · rename_i hx; subst hx; exact hv.symm
                · rfl
              rw [hupd]
            · have hv2 : env v = !neutVal := by cases h1 : env v <;> cases h2 : neutVal <;> simp_all
              rw [hv2, hlit_abs, GateOp.eval_absorb_left, GateOp.eval_absorb_left]
          cases hres : r.restrict (Formula.singleAssign v neutVal) with
          | inl b =>
            have hev_b : ∀ env, b = r.eval (Formula.updateEnv env v neutVal) := fun env => by
              have := Formula.eval_restrict (Formula.singleAssign v neutVal) r env
              rw [hres, Formula.applyAssign_singleAssign] at this
              exact this
            by_cases hba : b = op.absorb
            · subst hba
              refine ⟨.inl op.absorb, fun env => ?_, trivial⟩
              simp only [Formula.eval]
              rw [← hsem env, ← hev_b env, GateOp.eval_absorb_right]
            · have hbn : b = op.neutral := by
                cases op <;> cases b <;> simp_all [GateOp.absorb, GateOp.neutral]
              subst hbn
              refine ⟨.inr (.lit v pol), fun env => ?_, ?_, ?_⟩
              · simp only [Formula.eval]
                rw [← hsem env, ← hev_b env, GateOp.eval_neutral_right]
              · have := r.size_pos; simp [Formula.size]; omega
              · intro hm; exact hm.1
          | inr r' =>
            have hev_r' : ∀ env, r'.eval env = r.eval (Formula.updateEnv env v neutVal) := fun env => by
              have := Formula.eval_restrict (Formula.singleAssign v neutVal) r env
              rw [hres, Formula.applyAssign_singleAssign] at this
              exact this
            have hlt : r'.size < r.size :=
              Formula.size_restrict_lt_of_varCount_pos (Formula.singleAssign v neutVal) v neutVal
                (by simp [Formula.singleAssign]) hpos hres
            refine ⟨.inr (.node op (.lit v pol) r'), fun env => ?_, ?_, ?_⟩
            · simp only [Formula.eval]
              rw [hev_r' env, hsem env]
            · simp [Formula.size]; omega
            · intro hm
              exact ⟨hm.1, Formula.isMonotone_restrict _ hm.2 hres⟩
      · -- `¬ LocalMin r`
        obtain ⟨res, hev, hprop⟩ := ihr hmr
        cases res with
        | inl b =>
          by_cases hba : b = op.absorb
          · subst hba
            refine ⟨.inl op.absorb, fun env => ?_, trivial⟩
            simp only [Formula.eval, ← hev env, GateOp.eval_absorb_right]
          · have hbn : b = op.neutral := by
              cases op <;> cases b <;> simp_all [GateOp.absorb, GateOp.neutral]
            subst hbn
            refine ⟨.inr l, fun env => ?_, ?_, ?_⟩
            · simp only [Formula.eval, ← hev env, GateOp.eval_neutral_right]
            · have := r.size_pos; simp [Formula.size]; omega
            · intro hm; exact hm.1
        | inr r' =>
          refine ⟨.inr (.node op l r'), fun env => ?_, ?_, ?_⟩
          · simp only [Formula.eval, hev env]
          · simp [Formula.size]; omega
          · intro hm; exact ⟨hm.1, hprop.2 hm.2⟩
    · -- `¬ LocalMin l`
      obtain ⟨res, hev, hprop⟩ := ihl hml
      cases res with
      | inl b =>
        by_cases hba : b = op.absorb
        · subst hba
          refine ⟨.inl op.absorb, fun env => ?_, trivial⟩
          simp only [Formula.eval, ← hev env, GateOp.eval_absorb_left]
        · have hbn : b = op.neutral := by
            cases op <;> cases b <;> simp_all [GateOp.absorb, GateOp.neutral]
          subst hbn
          refine ⟨.inr r, fun env => ?_, ?_, ?_⟩
          · simp only [Formula.eval, ← hev env, GateOp.eval_neutral_left]
          · have := l.size_pos; simp [Formula.size]; omega
          · intro hm; exact hm.2
      | inr l' =>
        refine ⟨.inr (.node op l' r), fun env => ?_, ?_, ?_⟩
        · simp only [Formula.eval, hev env]
        · simp [Formula.size]; omega
        · intro hm; exact ⟨hprop.2 hm.1, hm.2⟩

/-- Every minimum-size standard De Morgan formula computing a non-constant function is locally minimal. -/
theorem localMin_of_min_formula {α : Type} [DecidableEq α] {f : (α → Bool) → Bool}
    (hnc : ¬ IsConstant f) {T : Formula α} (hT : T.eval = f) (hmin : T.size = formulaSize f) :
    LocalMin T := by
  apply Classical.byContradiction
  intro hnot
  obtain ⟨res, hev, hprop⟩ := shrink_of_not_localMin T hnot
  cases res with
  | inl b =>
    apply hnc
    refine ⟨b, fun env => ?_⟩
    rw [← hT, ← hev env]
  | inr T' =>
    have hT' : T'.eval = f := funext fun env => (hev env).trans (congrFun hT env)
    have hle := formulaSize_le T' hT'
    omega

/-- Every minimum-size monotone formula computing a non-constant function is locally minimal. -/
theorem localMin_of_min_mono_formula {α : Type} [DecidableEq α] {f : (α → Bool) → Bool}
    (hnc : ¬ IsConstant f) {T : Formula α} (hmono : T.IsMonotone)
    (hT : T.eval = f) (hmin : T.size = monoFormulaSize f) :
    LocalMin T := by
  apply Classical.byContradiction
  intro hnot
  obtain ⟨res, hev, hprop⟩ := shrink_of_not_localMin T hnot
  cases res with
  | inl b =>
    apply hnc
    refine ⟨b, fun env => ?_⟩
    rw [← hT, ← hev env]
  | inr T' =>
    have hT' : T'.eval = f := funext fun env => (hev env).trans (congrFun hT env)
    have hle := monoFormulaSize_le T' (hprop.2 hmono) hT'
    omega

end RecMaj3Shrinkage
