module

public import KrwPolarityDepth.Symmetry

@[expose] public section

namespace KrwPolarityDepth

open Formula

/-!
# One-Sided Positive-Leaf Ancestor Chain Lemma, Exact `L^+`, and Polarity-Split XOR Composition

Zero external dependencies (pure Lean 4 `v4.37.0-rc1`).
-/

/-- Fold a non-empty list of formulas with gate `op`. -/
def foldGate {α : Type} (op : GateOp) : List (Formula α) → Option (Formula α)
  | []      => none
  | [T]     => some T
  | T :: Ts =>
    match foldGate op Ts with
    | none   => some T
    | some R => some (.node op T R)

theorem foldGate_some_of_ne_nil {α : Type} (op : GateOp) :
    ∀ {ls : List (Formula α)}, ls ≠ [] →
      ∃ F : Formula α, foldGate op ls = some F ∧
        F.posCount = (ls.map Formula.posCount).sum ∧
        (∀ env, F.eval env = match op with
          | .and => ls.all (fun S => S.eval env)
          | .or  => ls.any (fun S => S.eval env))
  | [], h => absurd rfl h
  | [T], _ =>
    ⟨T, rfl, by simp, fun env => by cases op <;> simp⟩
  | T :: T' :: Ts, _ => by
    obtain ⟨R, hR, hpR, hevR⟩ := foldGate_some_of_ne_nil op (ls := T' :: Ts) (by simp)
    refine ⟨.node op T R, ?_, ?_, ?_⟩
    · simp only [foldGate, hR]
    · simp only [Formula.posCount, hpR, List.map_cons, List.sum_cons]
    · intro env
      simp only [Formula.eval, hevR env]
      cases op <;> simp [GateOp.eval]

/-- **One-Sided Positive-Leaf Ancestor Chain Lemma (List Form)**:
    If `T.posCountVar w = 1` (with arbitrarily many negative leaves `¬w`),
    the `∧`-siblings `andLs` and `∨`-siblings `orLs` along the path from the unique `+w` leaf
    to the root contain no `+w` leaves, satisfy
    `1 + ∑_{G ∈ andLs} posCount(G) + ∑_{G ∈ orLs} posCount(G) ≤ T.posCount`,
    and separate `D` from `Z₁` (via `andLs` at `w := true`) and `O₀` (via `orLs` at `w := false`). -/
theorem positive_leaf_ancestor_chain_list {α : Type} [DecidableEq α]
    (w : α) (T : Formula α) (hpos : T.posCountVar w = 1) :
    ∃ (andLs orLs : List (Formula α)),
      (∀ G ∈ andLs, G.posCountVar w = 0) ∧
      (∀ G ∈ orLs, G.posCountVar w = 0) ∧
      1 + (andLs.map Formula.posCount).sum + (orLs.map Formula.posCount).sum ≤ T.posCount ∧
      (∀ env : α → Bool,
        (T.eval (updateEnv env w false) = false → T.eval (updateEnv env w true) = true →
          andLs.all (fun G => G.eval (updateEnv env w true)) = true ∧
          orLs.any (fun G => G.eval (updateEnv env w false)) = false) ∧
        (andLs.all (fun G => G.eval (updateEnv env w true)) = true →
          T.eval (updateEnv env w true) = true) ∧
        (orLs.any (fun G => G.eval (updateEnv env w false)) = false →
          T.eval (updateEnv env w false) = false)) := by
  induction T with
  | lit v pol =>
    simp only [Formula.posCountVar] at hpos
    by_cases h : v = w ∧ pol = true
    · rcases h with ⟨rfl, rfl⟩
      refine ⟨[], [], by simp, by simp, by simp [Formula.posCount], fun env => ?_⟩
      simp [Formula.eval, updateEnv]
    · simp [h] at hpos
  | node op l r ihl ihr =>
    simp only [Formula.posCountVar] at hpos
    have hcases : (l.posCountVar w = 1 ∧ r.posCountVar w = 0) ∨
                  (l.posCountVar w = 0 ∧ r.posCountVar w = 1) := by omega
    rcases hcases with ⟨hl1, hr0⟩ | ⟨hl0, hr1⟩
    · obtain ⟨andLs, orLs, hA0, hO0, hsum, hsep⟩ := ihl hl1
      have hrmono : ∀ env, r.eval (updateEnv env w true) = true →
          r.eval (updateEnv env w false) = true :=
        eval_antimono_of_posCountVar_zero w r hr0
      cases op
      · refine ⟨r :: andLs, orLs, ?_, hO0, ?_, ?_⟩
        · intro G hG; simp at hG; rcases hG with rfl | hG
          · exact hr0
          · exact hA0 G hG
        · simp only [List.map_cons, List.sum_cons, Formula.posCount]; omega
        · intro env
          obtain ⟨hD, hZ, hO⟩ := hsep env
          refine ⟨?_, ?_, ?_⟩
          · intro h0 h1
            simp only [Formula.eval, GateOp.eval, Bool.and_eq_true] at h1
            have hr_f : r.eval (updateEnv env w false) = true := hrmono env h1.2
            simp only [Formula.eval, GateOp.eval, hr_f, Bool.and_true] at h0
            obtain ⟨ha, hb⟩ := hD h0 h1.1
            simp [h1.2, ha, hb]
          · intro hα
            simp only [List.all_cons, Bool.and_eq_true] at hα
            simp [Formula.eval, GateOp.eval, hZ hα.2, hα.1]
          · intro hβ
            simp [Formula.eval, GateOp.eval, hO hβ]
      · refine ⟨andLs, r :: orLs, hA0, ?_, ?_, ?_⟩
        · intro G hG; simp at hG; rcases hG with rfl | hG
          · exact hr0
          · exact hO0 G hG
        · simp only [List.map_cons, List.sum_cons, Formula.posCount]; omega
        · intro env
          obtain ⟨hD, hZ, hO⟩ := hsep env
          refine ⟨?_, ?_, ?_⟩
          · intro h0 h1
            simp only [Formula.eval, GateOp.eval, Bool.or_eq_false_iff] at h0
            have hr_t : r.eval (updateEnv env w true) = false := by
              cases hr : r.eval (updateEnv env w true)
              · rfl
              · have := hrmono env hr; rw [h0.2] at this; cases this
            simp only [Formula.eval, GateOp.eval, hr_t, Bool.or_false] at h1
            obtain ⟨ha, hb⟩ := hD h0.1 h1
            simp [h0.2, ha, hb]
          · intro hα
            simp [Formula.eval, GateOp.eval, hZ hα]
          · intro hβ
            simp only [List.any_cons, Bool.or_eq_false_iff] at hβ
            simp [Formula.eval, GateOp.eval, hO hβ.2, hβ.1]
    · obtain ⟨andLs, orLs, hA0, hO0, hsum, hsep⟩ := ihr hr1
      have hlmono : ∀ env, l.eval (updateEnv env w true) = true →
          l.eval (updateEnv env w false) = true :=
        eval_antimono_of_posCountVar_zero w l hl0
      cases op
      · refine ⟨l :: andLs, orLs, ?_, hO0, ?_, ?_⟩
        · intro G hG; simp at hG; rcases hG with rfl | hG
          · exact hl0
          · exact hA0 G hG
        · simp only [List.map_cons, List.sum_cons, Formula.posCount]; omega
        · intro env
          obtain ⟨hD, hZ, hO⟩ := hsep env
          refine ⟨?_, ?_, ?_⟩
          · intro h0 h1
            simp only [Formula.eval, GateOp.eval, Bool.and_eq_true] at h1
            have hl_f : l.eval (updateEnv env w false) = true := hlmono env h1.1
            simp only [Formula.eval, GateOp.eval, hl_f, Bool.true_and] at h0
            obtain ⟨ha, hb⟩ := hD h0 h1.2
            simp [h1.1, ha, hb]
          · intro hα
            simp only [List.all_cons, Bool.and_eq_true] at hα
            simp [Formula.eval, GateOp.eval, hZ hα.2, hα.1]
          · intro hβ
            simp [Formula.eval, GateOp.eval, hO hβ]
      · refine ⟨andLs, l :: orLs, hA0, ?_, ?_, ?_⟩
        · intro G hG; simp at hG; rcases hG with rfl | hG
          · exact hl0
          · exact hO0 G hG
        · simp only [List.map_cons, List.sum_cons, Formula.posCount]; omega
        · intro env
          obtain ⟨hD, hZ, hO⟩ := hsep env
          refine ⟨?_, ?_, ?_⟩
          · intro h0 h1
            simp only [Formula.eval, GateOp.eval, Bool.or_eq_false_iff] at h0
            have hl_t : l.eval (updateEnv env w true) = false := by
              cases hl : l.eval (updateEnv env w true)
              · rfl
              · have := hlmono env hl; rw [h0.1] at this; cases this
            simp only [Formula.eval, GateOp.eval, hl_t, Bool.false_or] at h1
            obtain ⟨ha, hb⟩ := hD h0.2 h1
            simp [h0.1, ha, hb]
          · intro hα
            simp [Formula.eval, GateOp.eval, hZ hα]
          · intro hβ
            simp only [List.any_cons, Bool.or_eq_false_iff] at hβ
            simp [Formula.eval, GateOp.eval, hO hβ.2, hβ.1]

/-- **One-Sided Positive-Leaf Ancestor Chain Lemma (`positive_leaf_ancestor_chain`)**. -/
theorem positive_leaf_ancestor_chain {α : Type} [DecidableEq α]
    {f : (α → Bool) → Bool} (w : α) (T : Formula α) (hT : T.eval = f)
    (hpos : T.posCountVar w = 1) :
    ∃ (αFn βFn : (α → Bool) → Bool),
      (∀ env, f (updateEnv env w false) = false → f (updateEnv env w true) = true →
        αFn env = true ∧ βFn env = false) ∧
      (∀ env, f (updateEnv env w true) = false → αFn env = false) ∧
      (∀ env, f (updateEnv env w false) = true → βFn env = true) ∧
      1 + L_plus_star αFn + L_plus_star βFn ≤ T.posCount := by
  obtain ⟨andLs, orLs, _, _, hsum, hsep⟩ := positive_leaf_ancestor_chain_list w T hpos
  let αFn : (α → Bool) → Bool := fun env => andLs.all (fun G => G.eval (updateEnv env w true))
  let βFn : (α → Bool) → Bool := fun env => orLs.any (fun G => G.eval (updateEnv env w false))
  have hα_le : L_plus_star αFn ≤ (andLs.map Formula.posCount).sum := by
    by_cases hne : andLs = []
    · subst hne
      have hc : IsConstant αFn := ⟨true, fun _ => rfl⟩
      rw [L_plus_star_eq_zero_of_const hc]; exact Nat.zero_le _
    · obtain ⟨F, _, hpF, hevF⟩ := foldGate_some_of_ne_nil .and hne
      by_cases hc : IsConstant αFn
      · rw [L_plus_star_eq_zero_of_const hc]; exact Nat.zero_le _
      · have hncF : ¬ IsConstant (fnRestrict (singleAssign w true) F.eval) := by
          intro hcf; apply hc
          rcases hcf with ⟨b, hb⟩
          refine ⟨b, fun env => ?_⟩
          have := hb env
          simp only [fnRestrict, applyAssign_singleAssign] at this
          simpa [αFn, hevF (updateEnv env w true)] using this
        obtain ⟨F', hres, hF'⟩ := restrict_eq_inr_of_not_const (singleAssign w true) F rfl hncF
        have hEq : F'.eval = αFn := funext fun env => by
          have := congrFun hF' env
          simpa [fnRestrict, applyAssign_singleAssign, αFn, hevF (updateEnv env w true)] using this
        have hle := L_plus_star_le F' hEq
        have hple := Formula.posCount_restrict_le (singleAssign w true) F F' hres
        omega
  have hβ_le : L_plus_star βFn ≤ (orLs.map Formula.posCount).sum := by
    by_cases hne : orLs = []
    · subst hne
      have hc : IsConstant βFn := ⟨false, fun _ => rfl⟩
      rw [L_plus_star_eq_zero_of_const hc]; exact Nat.zero_le _
    · obtain ⟨F, _, hpF, hevF⟩ := foldGate_some_of_ne_nil .or hne
      by_cases hc : IsConstant βFn
      · rw [L_plus_star_eq_zero_of_const hc]; exact Nat.zero_le _
      · have hncF : ¬ IsConstant (fnRestrict (singleAssign w false) F.eval) := by
          intro hcf; apply hc
          rcases hcf with ⟨b, hb⟩
          refine ⟨b, fun env => ?_⟩
          have := hb env
          simp only [fnRestrict, applyAssign_singleAssign] at this
          simpa [βFn, hevF (updateEnv env w false)] using this
        obtain ⟨F', hres, hF'⟩ := restrict_eq_inr_of_not_const (singleAssign w false) F rfl hncF
        have hEq : F'.eval = βFn := funext fun env => by
          have := congrFun hF' env
          simpa [fnRestrict, applyAssign_singleAssign, βFn, hevF (updateEnv env w false)] using this
        have hle := L_plus_star_le F' hEq
        have hple := Formula.posCount_restrict_le (singleAssign w false) F F' hres
        omega
  refine ⟨αFn, βFn, ?_, ?_, ?_, by omega⟩
  · intro env h0 h1; rw [← hT] at h0 h1; exact (hsep env).1 h0 h1
  · intro env h1; rw [← hT] at h1
    cases hα : αFn env
    · rfl
    · have := (hsep env).2.1 hα; rw [h1] at this; cases this
  · intro env h0; rw [← hT] at h0
    cases hβ : βFn env
    · have := (hsep env).2.2 hβ; rw [h0] at this; cases this
    · rfl

/-! ## Exact Positive-Leaf Complexities: `MAJ_3`, `T_3^4`, `T_2^4`, and Monotone Read-Once Composition -/

theorem L_plus_star_ge_of_rising_list {α : Type} [DecidableEq α]
    {f : (α → Bool) → Bool} (hf : HasFormula f)
    (xs : List α) (hnd : xs.Nodup)
    (hrise : ∀ x ∈ xs, ∃ env, f (updateEnv env x false) = false ∧ f (updateEnv env x true) = true) :
    xs.length ≤ L_plus_star f := by
  cases xs with
  | nil => simp
  | cons x₀ xs' =>
    have hnc : ¬ IsConstant f := by
      rintro ⟨b, hb⟩
      rcases hrise x₀ (List.mem_cons_self ..) with ⟨env, h0, h1⟩
      rw [hb] at h0 h1; rw [h0] at h1; cases h1
    rw [L_plus_star_eq_of_not_const hnc]
    rcases exists_min_posCount_formula hf with ⟨T, hT, hp⟩
    rw [← hp]
    have hsum_le := Formula.posCountSum_le_posCount_of_nodup hnd T
    have hlen : (x₀ :: xs').length ≤ T.posCountSum (x₀ :: xs') := by
      have aux : ∀ (l : List α),
          (∀ x ∈ l, ∃ env, f (updateEnv env x false) = false ∧ f (updateEnv env x true) = true) →
          l.length ≤ T.posCountSum l := by
        intro l hl
        induction l with
        | nil => simp [Formula.posCountSum]
        | cons a as ih =>
          simp only [List.length_cons, Formula.posCountSum_cons]
          have h1 := posCountVar_pos_of_rising (hl a (List.mem_cons_self ..)) T hT
          have h2 := ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
          omega
      exact aux (x₀ :: xs') hrise
    omega

/-- Small helper for rewriting function evaluation at equal environments. -/
private theorem fn_eq_of_env_eq {α : Type} {f : (α → Bool) → Bool} {e₁ e₂ : α → Bool} {b : Bool}
    (heq : ∀ i, e₁ i = e₂ i) (hb : f e₂ = b) : f e₁ = b :=
  (congrArg f (funext heq)).trans hb

/-- **Generalized `MAJ_3` Positive-Leaf Lower Bound**:
    Any 3-var function equal to `1` on all weight-2 inputs and `0` on all weight-1 inputs
    satisfies `L^+(g) ≥ 5`. -/
theorem L_plus_ge_five_of_maj3_core {g : (Fin 3 → Bool) → Bool}
    (h110 : g (fin3Env true true false) = true)
    (h101 : g (fin3Env true false true) = true)
    (h011 : g (fin3Env false true true) = true)
    (h100 : g (fin3Env true false false) = false)
    (h010 : g (fin3Env false true false) = false)
    (h001 : g (fin3Env false false true) = false) :
    5 ≤ L_plus g := by
  rcases exists_min_posCount_formula (hasFormula_fin (by omega) g) with ⟨T, hT, hp⟩
  rw [← hp]
  have hp0 : 1 ≤ T.posCountVar 0 :=
    posCountVar_pos_of_rising (w := 0) ⟨fin3Env false true false,
      fn_eq_of_env_eq (fun i => by fin_cases i <;> rfl) h010,
      fn_eq_of_env_eq (fun i => by fin_cases i <;> rfl) h110⟩ T hT
  have hp1 : 1 ≤ T.posCountVar 1 :=
    posCountVar_pos_of_rising (w := 1) ⟨fin3Env true false false,
      fn_eq_of_env_eq (fun i => by fin_cases i <;> rfl) h100,
      fn_eq_of_env_eq (fun i => by fin_cases i <;> rfl) h110⟩ T hT
  have hp2 : 1 ≤ T.posCountVar 2 :=
    posCountVar_pos_of_rising (w := 2) ⟨fin3Env true false false,
      fn_eq_of_env_eq (fun i => by fin_cases i <;> rfl) h100,
      fn_eq_of_env_eq (fun i => by fin_cases i <;> rfl) h101⟩ T hT
  have hsum := Formula.posCountSum_finRange T
  simp [Formula.posCountSum, List.finRange] at hsum
  by_cases hall2 : 2 ≤ T.posCountVar 0 ∧ 2 ≤ T.posCountVar 1 ∧ 2 ≤ T.posCountVar 2
  · omega
  · have hone : T.posCountVar 0 = 1 ∨ T.posCountVar 1 = 1 ∨ T.posCountVar 2 = 1 := by omega
    have handle : ∀ (w u v : Fin 3), w ≠ u → w ≠ v → u ≠ v → T.posCountVar w = 1 →
        (g (fun i => if i = u then true else false) = false) →
        (g (fun i => if i = v then true else false) = false) →
        (g (fun i => if i = w then true else false) = false) →
        (g (fun i => if i = w || i = u then true else false) = true) →
        (g (fun i => if i = w || i = v then true else false) = true) →
        (g (fun i => if i = u || i = v then true else false) = true) →
        5 ≤ T.posCount := by
      intro w u v hwu hwv huv h1 gu gv gw gwu gwv guv
      obtain ⟨αFn, βFn, hD, hZ, hO, hbd⟩ := positive_leaf_ancestor_chain w T hT h1
      have hα_u : αFn (fun i => if i = u then true else false) = true ∧
                  βFn (fun i => if i = u then true else false) = false := by
        refine hD _ (fn_eq_of_env_eq (fun i => ?_) gu) (fn_eq_of_env_eq (fun i => ?_) gwu)
        · simp only [updateEnv]; split
          · rename_i h; subst h; simp [hwu]
          · rfl
        · simp only [updateEnv]; split
          · rename_i h; subst h; simp
          · rename_i h; simp [h]
      have hα_v : αFn (fun i => if i = v then true else false) = true ∧
                  βFn (fun i => if i = v then true else false) = false := by
        refine hD _ (fn_eq_of_env_eq (fun i => ?_) gv) (fn_eq_of_env_eq (fun i => ?_) gwv)
        · simp only [updateEnv]; split
          · rename_i h; subst h; simp [hwv]
          · rfl
        · simp only [updateEnv]; split
          · rename_i h; subst h; simp
          · rename_i h; simp [h]
      have hα_0 : αFn (fun _ => false) = false :=
        hZ _ (fn_eq_of_env_eq (fun i => by simp [updateEnv]) gw)
      have hβ_uv : βFn (fun i => if i = u || i = v then true else false) = true :=
        hO _ (fn_eq_of_env_eq (fun i => by
          simp only [updateEnv]; split
          · rename_i h; subst h; simp [hwu, hwv]
          · rfl) guv)
      have hα_ge2 : 2 ≤ L_plus_star αFn := by
        have h := L_plus_star_ge_of_rising_list (hasFormula_fin (by omega) αFn) [u, v] (by simp [huv]) ?_
        · simpa using h
        · intro x hx; simp at hx; rcases hx with rfl | rfl
          · exact ⟨fun _ => false,
              fn_eq_of_env_eq (fun i => by simp [updateEnv]) hα_0,
              fn_eq_of_env_eq (fun i => by simp [updateEnv]) hα_u.1⟩
          · exact ⟨fun _ => false,
              fn_eq_of_env_eq (fun i => by simp [updateEnv]) hα_0,
              fn_eq_of_env_eq (fun i => by simp [updateEnv]) hα_v.1⟩
      have hβ_ge2 : 2 ≤ L_plus_star βFn := by
        have h := L_plus_star_ge_of_rising_list (hasFormula_fin (by omega) βFn) [u, v] (by simp [huv]) ?_
        · simpa using h
        · intro x hx; simp at hx; rcases hx with rfl | rfl
          · refine ⟨fun i => if i = v then true else false,
              fn_eq_of_env_eq (fun i => ?_) hα_v.2,
              fn_eq_of_env_eq (fun i => ?_) hβ_uv⟩
            · simp only [updateEnv]; split
              · rename_i h; subst h; simp [huv]
              · rfl
            · simp only [updateEnv]; split
              · rename_i h; subst h; simp
              · rename_i h; simp [h]
          · refine ⟨fun i => if i = u then true else false,
              fn_eq_of_env_eq (fun i => ?_) hα_u.2,
              fn_eq_of_env_eq (fun i => ?_) hβ_uv⟩
            · simp only [updateEnv]; split
              · rename_i h; subst h; simp [huv.symm]
              · rfl
            · simp only [updateEnv]; split
              · rename_i h; subst h; simp
              · rename_i h; simp [h]
      omega
    rcases hone with h0 | h1 | h2
    · exact handle 0 1 2 (by decide) (by decide) (by decide) h0
        (fn_eq_of_env_eq (fun i => by fin_cases i <;> rfl) h010)
        (fn_eq_of_env_eq (fun i => by fin_cases i <;> rfl) h001)
        (fn_eq_of_env_eq (fun i => by fin_cases i <;> rfl) h100)
        (fn_eq_of_env_eq (fun i => by fin_cases i <;> rfl) h110)
        (fn_eq_of_env_eq (fun i => by fin_cases i <;> rfl) h101)
        (fn_eq_of_env_eq (fun i => by fin_cases i <;> rfl) h011)
    · exact handle 1 0 2 (by decide) (by decide) (by decide) h1
        (fn_eq_of_env_eq (fun i => by fin_cases i <;> rfl) h100)
        (fn_eq_of_env_eq (fun i => by fin_cases i <;> rfl) h001)
        (fn_eq_of_env_eq (fun i => by fin_cases i <;> rfl) h010)
        (fn_eq_of_env_eq (fun i => by fin_cases i <;> rfl) h110)
        (fn_eq_of_env_eq (fun i => by fin_cases i <;> rfl) h011)
        (fn_eq_of_env_eq (fun i => by fin_cases i <;> rfl) h101)
    · exact handle 2 0 1 (by decide) (by decide) (by decide) h2
        (fn_eq_of_env_eq (fun i => by fin_cases i <;> rfl) h100)
        (fn_eq_of_env_eq (fun i => by fin_cases i <;> rfl) h010)
        (fn_eq_of_env_eq (fun i => by fin_cases i <;> rfl) h001)
        (fn_eq_of_env_eq (fun i => by fin_cases i <;> rfl) h101)
        (fn_eq_of_env_eq (fun i => by fin_cases i <;> rfl) h011)
        (fn_eq_of_env_eq (fun i => by fin_cases i <;> rfl) h110)

/-- Optimal 5-leaf, depth-3 monotone formula for `MAJ_3`. -/
def maj3Formula : Formula (Fin 3) :=
  .node .or (.node .and (.lit 0 true) (.lit 1 true))
            (.node .and (.lit 2 true) (.node .or (.lit 0 true) (.lit 1 true)))

theorem eval_maj3Formula : maj3Formula.eval = maj3 := by
  funext env; simp [maj3Formula, Formula.eval, GateOp.eval, maj3, maj3Val]

theorem L_plus_maj3 : L_plus maj3 = 5 := by
  apply Nat.le_antisymm
  · exact L_plus_le maj3Formula eval_maj3Formula
  · exact L_plus_ge_five_of_maj3_core (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)

theorem maj3_formula_size : formulaSize maj3 = 5 := by
  apply Nat.le_antisymm
  · exact formulaSize_le maj3Formula eval_maj3Formula
  · have h1 := L_plus_le_formulaSize (hasFormula_fin (by omega) maj3)
    rw [L_plus_maj3] at h1; exact h1

theorem maj3_formula_depth : formulaDepth maj3 = 3 := by
  apply Nat.le_antisymm
  · exact formulaDepth_le maj3Formula eval_maj3Formula
  · have h1 := formulaSize_le_two_pow_depth (hasFormula_fin (by omega) maj3)
    rw [maj3_formula_size] at h1
    exact Classical.byContradiction fun hlt => by
      have hd : formulaDepth maj3 ≤ 2 := by omega
      have hpow : 2 ^ formulaDepth maj3 ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hd
      omega

/-- Optimal 8-leaf, depth-3 monotone formula for `T_3^4`. -/
def thr3_4Formula : Formula (Fin 4) :=
  .node .or
    (.node .and (.node .and (.lit 0 true) (.lit 1 true)) (.node .or (.lit 2 true) (.lit 3 true)))
    (.node .and (.node .and (.lit 2 true) (.lit 3 true)) (.node .or (.lit 0 true) (.lit 1 true)))

theorem eval_thr3_4Formula : thr3_4Formula.eval = thr3_4 := by
  funext env; simp [thr3_4Formula, Formula.eval, GateOp.eval, thr3_4]

/-- Optimal 8-leaf, depth-3 monotone formula for `T_2^4`. -/
def thr2_4Formula : Formula (Fin 4) :=
  .node .or
    (.node .and (.node .or (.lit 0 true) (.lit 1 true)) (.node .or (.lit 2 true) (.lit 3 true)))
    (.node .or (.node .and (.lit 0 true) (.lit 1 true)) (.node .and (.lit 2 true) (.lit 3 true)))

theorem eval_thr2_4Formula : thr2_4Formula.eval = thr2_4 := by
  funext env; simp [thr2_4Formula, Formula.eval, GateOp.eval, thr2_4]

private def swap0Fin4 (w i : Fin 4) : Fin 4 :=
  if i = 0 then w else if i = w then 0 else i

private theorem swap0Fin4_invol (w i : Fin 4) : swap0Fin4 w (swap0Fin4 w i) = i := by
  fin_cases w <;> fin_cases i <;> rfl

private theorem posCountVar_mapVars_invol {α : Type} [DecidableEq α]
    (φ : α → α) (hinv : ∀ a, φ (φ a) = a) (x : α) (T : Formula α) :
    (T.mapVars φ (fun _ => false)).posCountVar x = T.posCountVar (φ x) := by
  induction T with
  | lit v pol =>
    simp only [Formula.mapVars, Formula.posCountVar, Bool.false_eq_true, ↓reduceIte]
    have hiff : (φ v = x) ↔ (v = φ x) :=
      ⟨fun h => by rw [← h, hinv v], fun h => by rw [h, hinv x]⟩
    by_cases hv : v = φ x <;> cases pol <;> simp [hiff, hv, hinv]
  | node op l r ihl ihr =>
    simp [Formula.mapVars, Formula.posCountVar, ihl, ihr]

private theorem thr3_4_swap0 (w : Fin 4) (env : Fin 4 → Bool) :
    thr3_4 (fun i => env (swap0Fin4 w i)) = thr3_4 env := by
  fin_cases w <;> simp [thr3_4, swap0Fin4] <;>
    cases env 0 <;> cases env 1 <;> cases env 2 <;> cases env 3 <;> rfl

private theorem thr2_4_swap0 (w : Fin 4) (env : Fin 4 → Bool) :
    thr2_4 (fun i => env (swap0Fin4 w i)) = thr2_4 env := by
  fin_cases w <;> simp [thr2_4, swap0Fin4] <;>
    cases env 0 <;> cases env 1 <;> cases env 2 <;> cases env 3 <;> rfl

private theorem L_plus_star_ge_five_of_3slice0 (αFn : (Fin 4 → Bool) → Bool) (bw : Bool)
    (h110 : αFn (fin4Env bw true true false) = true)
    (h101 : αFn (fin4Env bw true false true) = true)
    (h011 : αFn (fin4Env bw false true true) = true)
    (h100 : αFn (fin4Env bw true false false) = false)
    (h010 : αFn (fin4Env bw false true false) = false)
    (h001 : αFn (fin4Env bw false false true) = false) :
    5 ≤ L_plus_star αFn := by
  let g : (Fin 3 → Bool) → Bool := fun e => αFn (fin4Env bw (e 0) (e 1) (e 2))
  have hg5 : 5 ≤ L_plus g := L_plus_ge_five_of_maj3_core h110 h101 h011 h100 h010 h001
  have hnc_g : ¬ IsConstant g := by
    rintro ⟨b, hb⟩
    have ha := hb (fin3Env true true false)
    have hc := hb (fin3Env true false false)
    simp only [g, fin3Env, fin_val_0, fin_val_1, fin_val_2] at ha hc
    rw [h110] at ha; rw [h100] at hc; rw [← ha] at hc; cases hc
  have hnc_α : ¬ IsConstant αFn := by
    rintro ⟨b, hb⟩; apply hnc_g; exact ⟨b, fun e => hb _⟩
  rw [L_plus_star_eq_of_not_const hnc_α]
  rcases exists_min_posCount_formula (hasFormula_fin (by omega) αFn) with ⟨Tα, hTα, hpα⟩
  rw [← hpα]
  have hproj : L_plus g ≤ Tα.posCountSum [(1 : Fin 4), 2, 3] := by
    refine posCountSum_ge_of_projection Tα hTα [(1 : Fin 4), 2, 3] (by decide)
      (singleAssign (0 : Fin 4) bw) ?_
      (fun i => if i = 1 then 0 else if i = 2 then 1 else 2) hnc_g ?_
    · intro x hx; fin_cases x
      · rfl
      · simp at hx
      · simp at hx
      · simp at hx
    · intro env; dsimp only [g]; congr 1; funext i; fin_cases i <;> rfl
  have hle := Formula.posCountSum_le_posCount_of_nodup (xs := [(1 : Fin 4), 2, 3]) (by decide) Tα
  omega

/-- Exact positive-leaf complexity `L^+(T_3^4) = 8`. -/
theorem L_plus_t34 : L_plus thr3_4 = 8 := by
  apply Nat.le_antisymm
  · exact L_plus_le thr3_4Formula eval_thr3_4Formula
  · rcases exists_min_posCount_formula (hasFormula_fin (by omega) thr3_4) with ⟨T, hT, hp⟩
    rw [← hp]
    have hsum := Formula.posCountSum_finRange T
    simp [Formula.posCountSum, List.finRange] at hsum
    have hpos : ∀ i : Fin 4, 1 ≤ T.posCountVar i := by
      intro i; fin_cases i
      · exact posCountVar_pos_of_rising ⟨fin4Env false true true false, by decide, by decide⟩ T hT
      · exact posCountVar_pos_of_rising ⟨fin4Env true false true false, by decide, by decide⟩ T hT
      · exact posCountVar_pos_of_rising ⟨fin4Env true true false false, by decide, by decide⟩ T hT
      · exact posCountVar_pos_of_rising ⟨fin4Env true true false false, by decide, by decide⟩ T hT
    by_cases hall2 : ∀ i : Fin 4, 2 ≤ T.posCountVar i
    · have := hall2 0; have := hall2 1; have := hall2 2; have := hall2 3; omega
    · have hone : ∃ w : Fin 4, T.posCountVar w = 1 :=
        Classical.byContradiction fun hno => hall2 fun i => by
          have := hpos i
          have hne : T.posCountVar i ≠ 1 := fun h => hno ⟨i, h⟩
          omega
      rcases hone with ⟨w, hw1⟩
      let T' := T.mapVars (swap0Fin4 w) (fun _ => false)
      have hT' : T'.eval = thr3_4 := funext fun env => by
        simp [T', Formula.eval_mapVars, hT, thr3_4_swap0]
      have hT'0 : T'.posCountVar 0 = 1 := by
        have h := posCountVar_mapVars_invol (swap0Fin4 w) (swap0Fin4_invol w) 0 T
        simpa [T', swap0Fin4, hw1] using h
      have hT'p : T'.posCount = T.posCount := Formula.posCount_mapVars_noFlip _ T
      rw [← hT'p]
      obtain ⟨αFn, βFn, hD, hZ, hO, hbd⟩ := positive_leaf_ancestor_chain (0 : Fin 4) T' hT' hT'0
      have hα_ge5 : 5 ≤ L_plus_star αFn :=
        L_plus_star_ge_five_of_3slice0 αFn false
          (hD (fin4Env false true true false) (by decide) (by decide)).1
          (hD (fin4Env false true false true) (by decide) (by decide)).1
          (hD (fin4Env false false true true) (by decide) (by decide)).1
          (hZ (fin4Env false true false false) (by decide))
          (hZ (fin4Env false false true false) (by decide))
          (hZ (fin4Env false false false true) (by decide))
      have hβ_ge3 : 3 ≤ L_plus_star βFn := by
        have h := L_plus_star_ge_of_rising_list (hasFormula_fin (by omega) βFn) [(1 : Fin 4), 2, 3]
          (by decide) ?_
        · simpa using h
        · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
          · exact ⟨fin4Env false false true true,
              fn_eq_of_env_eq (fun i => by fin_cases i <;> rfl)
                (hD (fin4Env false false true true) (by decide) (by decide)).2,
              fn_eq_of_env_eq (fun i => by fin_cases i <;> rfl)
                (hO (fin4Env false true true true) (by decide))⟩
          · exact ⟨fin4Env false true false true,
              fn_eq_of_env_eq (fun i => by fin_cases i <;> rfl)
                (hD (fin4Env false true false true) (by decide) (by decide)).2,
              fn_eq_of_env_eq (fun i => by fin_cases i <;> rfl)
                (hO (fin4Env false true true true) (by decide))⟩
          · exact ⟨fin4Env false true true false,
              fn_eq_of_env_eq (fun i => by fin_cases i <;> rfl)
                (hD (fin4Env false true true false) (by decide) (by decide)).2,
              fn_eq_of_env_eq (fun i => by fin_cases i <;> rfl)
                (hO (fin4Env false true true true) (by decide))⟩
      omega

/-- Exact positive-leaf complexity `L^+(T_2^4) = 8`. -/
theorem L_plus_t24 : L_plus thr2_4 = 8 := by
  apply Nat.le_antisymm
  · exact L_plus_le thr2_4Formula eval_thr2_4Formula
  · rcases exists_min_posCount_formula (hasFormula_fin (by omega) thr2_4) with ⟨T, hT, hp⟩
    rw [← hp]
    have hsum := Formula.posCountSum_finRange T
    simp [Formula.posCountSum, List.finRange] at hsum
    have hpos : ∀ i : Fin 4, 1 ≤ T.posCountVar i := by
      intro i; fin_cases i
      · exact posCountVar_pos_of_rising ⟨fin4Env false true false false, by decide, by decide⟩ T hT
      · exact posCountVar_pos_of_rising ⟨fin4Env true false false false, by decide, by decide⟩ T hT
      · exact posCountVar_pos_of_rising ⟨fin4Env true false false false, by decide, by decide⟩ T hT
      · exact posCountVar_pos_of_rising ⟨fin4Env true false false false, by decide, by decide⟩ T hT
    by_cases hall2 : ∀ i : Fin 4, 2 ≤ T.posCountVar i
    · have := hall2 0; have := hall2 1; have := hall2 2; have := hall2 3; omega
    · have hone : ∃ w : Fin 4, T.posCountVar w = 1 :=
        Classical.byContradiction fun hno => hall2 fun i => by
          have := hpos i
          have hne : T.posCountVar i ≠ 1 := fun h => hno ⟨i, h⟩
          omega
      rcases hone with ⟨w, hw1⟩
      let T' := T.mapVars (swap0Fin4 w) (fun _ => false)
      have hT' : T'.eval = thr2_4 := funext fun env => by
        simp [T', Formula.eval_mapVars, hT, thr2_4_swap0]
      have hT'0 : T'.posCountVar 0 = 1 := by
        have h := posCountVar_mapVars_invol (swap0Fin4 w) (swap0Fin4_invol w) 0 T
        simpa [T', swap0Fin4, hw1] using h
      have hT'p : T'.posCount = T.posCount := Formula.posCount_mapVars_noFlip _ T
      rw [← hT'p]
      obtain ⟨αFn, βFn, hD, hZ, hO, hbd⟩ := positive_leaf_ancestor_chain (0 : Fin 4) T' hT' hT'0
      have hα_ge3 : 3 ≤ L_plus_star αFn := by
        have h := L_plus_star_ge_of_rising_list (hasFormula_fin (by omega) αFn) [(1 : Fin 4), 2, 3]
          (by decide) ?_
        · simpa using h
        · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
          · exact ⟨fin4Env false false false false,
              fn_eq_of_env_eq (fun i => by fin_cases i <;> rfl)
                (hZ (fin4Env false false false false) (by decide)),
              fn_eq_of_env_eq (fun i => by fin_cases i <;> rfl)
                (hD (fin4Env false true false false) (by decide) (by decide)).1⟩
          · exact ⟨fin4Env false false false false,
              fn_eq_of_env_eq (fun i => by fin_cases i <;> rfl)
                (hZ (fin4Env false false false false) (by decide)),
              fn_eq_of_env_eq (fun i => by fin_cases i <;> rfl)
                (hD (fin4Env false false true false) (by decide) (by decide)).1⟩
          · exact ⟨fin4Env false false false false,
              fn_eq_of_env_eq (fun i => by fin_cases i <;> rfl)
                (hZ (fin4Env false false false false) (by decide)),
              fn_eq_of_env_eq (fun i => by fin_cases i <;> rfl)
                (hD (fin4Env false false false true) (by decide) (by decide)).1⟩
      have hβ_ge5 : 5 ≤ L_plus_star βFn :=
        L_plus_star_ge_five_of_3slice0 βFn false
          (hO (fin4Env false true true false) (by decide))
          (hO (fin4Env false true false true) (by decide))
          (hO (fin4Env false false true true) (by decide))
          (hD (fin4Env false true false false) (by decide) (by decide)).2
          (hD (fin4Env false false true false) (by decide) (by decide)).2
          (hD (fin4Env false false false true) (by decide) (by decide)).2
      omega

theorem thr3_4_formula_size : formulaSize thr3_4 = 8 := by
  apply Nat.le_antisymm
  · exact formulaSize_le thr3_4Formula eval_thr3_4Formula
  · have h := L_plus_le_formulaSize (hasFormula_fin (by omega) thr3_4)
    rw [L_plus_t34] at h; exact h

theorem thr3_4_formula_depth : formulaDepth thr3_4 = 3 := by
  apply Nat.le_antisymm
  · exact formulaDepth_le thr3_4Formula eval_thr3_4Formula
  · have h := formulaSize_le_two_pow_depth (hasFormula_fin (by omega) thr3_4)
    rw [thr3_4_formula_size] at h
    exact Classical.byContradiction fun hlt => by
      have hd : formulaDepth thr3_4 ≤ 2 := by omega
      have hpow : 2 ^ formulaDepth thr3_4 ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hd
      omega

/-- **Exact Positive-Leaf Composition with Monotone Read-Once Outer Functions**:
    `L^+(h_m ◇ g) = m * L^+(g)`. -/
theorem L_plus_comp_monoReadOnce {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (h : (Fin m → Bool) → Bool) (hro : IsMonoReadOnce h)
    (g : (Fin n → Bool) → Bool) (hnc : ¬ IsConstant g) :
    L_plus (comp h g) = m * L_plus g := by
  rcases hro with ⟨hdep, Th, hTh_mono, hTh_sz, hTh_ev⟩
  apply Nat.le_antisymm
  · rcases exists_min_posCount_formula (hasFormula_fin hn g) with ⟨Tg, hTg, hpg⟩
    let sub : Fin m → Formula (Fin (m * n)) :=
      fun i => Tg.mapVars (fun j => blockIdx i j) (fun _ => false)
    let T := Th.subst sub
    have hT : T.eval = comp h g := by
      funext env
      simp only [T, Formula.eval_subst, hTh_ev, comp, sub, Formula.eval_mapVars, hTg]; simp
    have hle := L_plus_le T hT
    have hp := Formula.posCount_subst_le_of_isMonotone sub (L_plus g)
      (fun i => by simp [sub, hpg]) Th hTh_mono
    rw [hTh_sz] at hp
    exact Nat.le_trans hle hp
  · rcases exists_false_true_of_not_const hnc with ⟨x₀, x₁, hx₀, hx₁⟩
    rcases exists_min_posCount_formula (hasFormula_fin (Nat.mul_pos hm hn) (comp h g)) with ⟨T, hT, hp⟩
    rw [← hp]
    let decodeI : Fin (m * n) → Fin m := fun p =>
      ⟨p.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.isLt (Nat.mul_comm m n))⟩
    let decodeJ : Fin (m * n) → Fin n := fun p => ⟨p.val % n, Nat.mod_lt _ hn⟩
    have hdec_block : ∀ (i : Fin m) (j : Fin n),
        decodeI (blockIdx i j) = i ∧ decodeJ (blockIdx i j) = j := by
      intro i j; constructor
      · apply Fin.ext; dsimp only [decodeI, blockIdx]
        rw [Nat.mul_comm i.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      · apply Fin.ext; dsimp only [decodeJ, blockIdx]
        rw [Nat.mul_comm i.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have hblock_ge : ∀ i : Fin m,
        L_plus g ≤ T.posCountSum ((List.finRange n).map (fun j => blockIdx i j)) := by
      intro i
      rcases hdep i with ⟨w, hwne⟩
      have hw01 : h (updateEnv w i false) = false ∧ h (updateEnv w i true) = true := by
        have hmono : h (updateEnv w i false) = true → h (updateEnv w i true) = true := by
          rw [← hTh_ev]
          refine Formula.eval_mono_of_isMonotone Th hTh_mono (fun v hv => ?_)
          by_cases hvi : v = i
          · simp [updateEnv, hvi]
          · simpa [updateEnv, hvi] using hv
        cases h0 : h (updateEnv w i false) <;> cases h1 : h (updateEnv w i true)
        · exact absurd (h0.trans h1.symm) hwne
        · exact ⟨rfl, rfl⟩
        · have := hmono h0; rw [h1] at this; cases this
        · exact absurd (h0.trans h1.symm) hwne
      let U : List (Fin (m * n)) := (List.finRange n).map (fun j => blockIdx i j)
      have hU_nd : U.Nodup := list_nodup_map (fun j₁ j₂ h => by
        have := congrArg decodeJ h
        simpa [(hdec_block i j₁).2, (hdec_block i j₂).2] using this) (List.nodup_finRange n)
      let assign : Fin (m * n) → Option Bool := fun p =>
        if decodeI p = i then none else some (if w (decodeI p) then x₁ (decodeJ p) else x₀ (decodeJ p))
      refine posCountSum_ge_of_projection T hT U hU_nd assign ?_ decodeJ hnc ?_
      · intro p hp; simp only [assign]
        split
        · rename_i heq; exfalso; apply hp
          refine List.mem_map.mpr ⟨decodeJ p, List.mem_finRange _, ?_⟩
          apply Fin.ext; dsimp only [blockIdx, decodeJ]; rw [← heq]
          dsimp only [decodeI]; rw [Nat.mul_comm, Nat.div_add_mod]
        · rfl
      · intro env
        simp only [comp]
        have harg : (fun i' => g (fun j => applyAssign assign (fun x => env (decodeJ x)) (blockIdx i' j))) =
            updateEnv w i (g env) := by
          funext i'
          by_cases hii : i' = i
          · subst hii
            simp only [updateEnv, ↓reduceIte]
            congr 1; funext j
            simp [applyAssign, assign, (hdec_block i' j).1, (hdec_block i' j).2]
          · simp only [updateEnv, hii, ↓reduceIte]
            have hfun : (fun j => applyAssign assign (fun x => env (decodeJ x)) (blockIdx i' j)) =
                (if w i' then x₁ else x₀) := by
              funext j
              simp only [applyAssign, assign, (hdec_block i' j).1, (hdec_block i' j).2, hii, ↓reduceIte]
              cases w i' <;> rfl
            rw [hfun]; cases w i' <;> simp [hx₀, hx₁]
        rw [harg]
        cases g env
        · exact hw01.1
        · exact hw01.2
    let allBlocks : List (Fin (m * n)) :=
      (List.finRange m).flatMap (fun i => (List.finRange n).map (fun j => blockIdx i j))
    have hall_nd : allBlocks.Nodup := by
      refine list_nodup_flatMap (List.nodup_finRange m) ?_ ?_
      · intro i _
        exact list_nodup_map (fun j₁ j₂ h => by
          have := congrArg decodeJ h
          simpa [(hdec_block i j₁).2, (hdec_block i j₂).2] using this) (List.nodup_finRange n)
      · intro i₁ i₂ _ _ hne p hp₁ hp₂
        rcases List.mem_map.mp hp₁ with ⟨j₁, _, rfl⟩
        rcases List.mem_map.mp hp₂ with ⟨j₂, _, heq⟩
        have := congrArg decodeI heq
        rw [(hdec_block i₁ j₁).1, (hdec_block i₂ j₂).1] at this
        exact hne this.symm
    have hsum_all : T.posCountSum allBlocks =
        ((List.finRange m).map (fun i => T.posCountSum ((List.finRange n).map (fun j => blockIdx i j)))).sum := by
      simp only [Formula.posCountSum, allBlocks, List.map_flatMap, list_sum_flatMap, List.map_map]
    have hsum_ge : m * L_plus g ≤
        ((List.finRange m).map (fun i => T.posCountSum ((List.finRange n).map (fun j => blockIdx i j)))).sum := by
      have aux : ∀ (l : List (Fin m)), l.length * L_plus g ≤
          (l.map (fun i => T.posCountSum ((List.finRange n).map (fun j => blockIdx i j)))).sum := by
        intro l
        induction l with
        | nil => simp
        | cons a as ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
          have := hblock_ge a; omega
      simpa [List.length_finRange] using aux (List.finRange m)
    have hle := Formula.posCountSum_le_posCount_of_nodup hall_nd T
    omega

/-! ## General Polarity-Split XOR Composition Theorem -/

/-- **General Polarity-Split XOR Lower Bound (`formulaSize_xor_ge_two_L_plus`)**:
    `2 * L^+(f) + 2 * L^+(g) ≤ L(f ⊕ g)`. -/
theorem formulaSize_xor_ge_two_L_plus {n m : Nat} (hn : 0 < n) (hm : 0 < m)
    (f : (Fin n → Bool) → Bool) (hncf : ¬ IsConstant f)
    (g : (Fin m → Bool) → Bool) (hncg : ¬ IsConstant g) :
    2 * L_plus f + 2 * L_plus g ≤ formulaSize (xorComp f g) := by
  rcases exists_false_true_of_not_const hncf with ⟨x₀, x₁, hx₀, hx₁⟩
  rcases exists_false_true_of_not_const hncg with ⟨y₀, y₁, hy₀, hy₁⟩
  rcases exists_min_formula (hasFormula_fin (by omega) (xorComp f g)) with ⟨T, hT, hsz⟩
  rw [← hsz]
  let UX : List (Fin (n + m)) :=
    (List.finRange n).map (fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n m)⟩)
  let UY : List (Fin (n + m)) :=
    (List.finRange m).map (fun j => ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩)
  have hUX_nd : UX.Nodup :=
    list_nodup_map (f := fun i : Fin n => (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n m)⟩ : Fin (n + m)))
      (fun i₁ i₂ h => Fin.ext (by have := congrArg Fin.val h; exact this)) (List.nodup_finRange n)
  have hUY_nd : UY.Nodup :=
    list_nodup_map (f := fun j : Fin m => (⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩ : Fin (n + m)))
      (fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)) (List.nodup_finRange m)
  have hdisj : ∀ p, p ∈ UX → p ∉ UY := by
    intro p hpX hpY
    rcases List.mem_map.mp hpX with ⟨i, _, rfl⟩
    rcases List.mem_map.mp hpY with ⟨j, _, heq⟩
    have := congrArg Fin.val heq; dsimp at this; omega
  let πX : Fin (n + m) → Fin n := fun p => if h : p.val < n then ⟨p.val, h⟩ else ⟨0, hn⟩
  let πY : Fin (n + m) → Fin m := fun p => if h : n ≤ p.val then ⟨p.val - n, by omega⟩ else ⟨0, hm⟩
  let assignY (y : Fin m → Bool) : Fin (n + m) → Option Bool :=
    fun p => if h : p.val < n then none else some (y ⟨p.val - n, by omega⟩)
  let assignX (x : Fin n → Bool) : Fin (n + m) → Option Bool :=
    fun p => if h : p.val < n then some (x ⟨p.val, h⟩) else none
  have hposX : L_plus f ≤ T.posCountSum UX := by
    refine posCountSum_ge_of_projection T hT UX hUX_nd (assignY y₀) ?_ πX hncf ?_
    · intro p hp; simp only [assignY]; split
      · rename_i hlt; exfalso; apply hp
        exact List.mem_map.mpr ⟨⟨p.val, hlt⟩, List.mem_finRange _, Fin.ext rfl⟩
      · rfl
    · intro env; simp only [xorComp]
      have h1 : (fun i : Fin n => applyAssign (assignY y₀) (fun p => env (πX p))
          ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n m)⟩) = env := by
        funext i; simp [applyAssign, assignY, πX, i.isLt]
      have h2 : (fun j : Fin m => applyAssign (assignY y₀) (fun p => env (πX p))
          ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩) = y₀ := by
        funext j
        have hnot : ¬ (n + j.val < n) := by omega
        simp [applyAssign, assignY, hnot]
      rw [h1, h2, hy₀]; cases f env <;> rfl
  have hnegX : L_plus f ≤ T.negCountSum UX := by
    refine negCountSum_ge_of_neg_projection T hT UX hUX_nd (assignY y₁) ?_ πX hncf ?_
    · intro p hp; simp only [assignY]; split
      · rename_i hlt; exfalso; apply hp
        exact List.mem_map.mpr ⟨⟨p.val, hlt⟩, List.mem_finRange _, Fin.ext rfl⟩
      · rfl
    · intro env; simp only [xorComp]
      have h1 : (fun i : Fin n => applyAssign (assignY y₁) (fun p => env (πX p))
          ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n m)⟩) = env := by
        funext i; simp [applyAssign, assignY, πX, i.isLt]
      have h2 : (fun j : Fin m => applyAssign (assignY y₁) (fun p => env (πX p))
          ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩) = y₁ := by
        funext j
        have hnot : ¬ (n + j.val < n) := by omega
        simp [applyAssign, assignY, hnot]
      rw [h1, h2, hy₁]; cases f env <;> rfl
  have hposY : L_plus g ≤ T.posCountSum UY := by
    refine posCountSum_ge_of_projection T hT UY hUY_nd (assignX x₀) ?_ πY hncg ?_
    · intro p hp; simp only [assignX]; split
      · rfl
      · rename_i hnot; exfalso; apply hp
        refine List.mem_map.mpr ⟨⟨p.val - n, by omega⟩, List.mem_finRange _, Fin.ext ?_⟩
        dsimp; omega
    · intro env; simp only [xorComp]
      have h1 : (fun i : Fin n => applyAssign (assignX x₀) (fun p => env (πY p))
          ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n m)⟩) = x₀ := by
        funext i; simp [applyAssign, assignX, i.isLt]
      have h2 : (fun j : Fin m => applyAssign (assignX x₀) (fun p => env (πY p))
          ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩) = env := by
        funext j
        have hnot : ¬ (n + j.val < n) := by omega
        have hge : n ≤ n + j.val := by omega
        simp [applyAssign, assignX, πY, hnot, hge]
      rw [h1, h2, hx₀]; cases g env <;> rfl
  have hnegY : L_plus g ≤ T.negCountSum UY := by
    refine negCountSum_ge_of_neg_projection T hT UY hUY_nd (assignX x₁) ?_ πY hncg ?_
    · intro p hp; simp only [assignX]; split
      · rfl
      · rename_i hnot; exfalso; apply hp
        refine List.mem_map.mpr ⟨⟨p.val - n, by omega⟩, List.mem_finRange _, Fin.ext ?_⟩
        dsimp; omega
    · intro env; simp only [xorComp]
      have h1 : (fun i : Fin n => applyAssign (assignX x₁) (fun p => env (πY p))
          ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n m)⟩) = x₁ := by
        funext i; simp [applyAssign, assignX, i.isLt]
      have h2 : (fun j : Fin m => applyAssign (assignX x₁) (fun p => env (πY p))
          ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩) = env := by
        funext j
        have hnot : ¬ (n + j.val < n) := by omega
        have hge : n ≤ n + j.val := by omega
        simp [applyAssign, assignX, πY, hnot, hge]
      rw [h1, h2, hx₁]; cases g env <;> rfl
  have hndXY : (UX ++ UY).Nodup := list_nodup_append hUX_nd hUY_nd hdisj
  have htot : T.varCountSum (UX ++ UY) ≤ T.size := Formula.varCountSum_le_size_of_nodup hndXY T
  rw [Formula.varCountSum_append] at htot
  have hX := Formula.posCountSum_add_negCountSum UX T
  have hY := Formula.posCountSum_add_negCountSum UY T
  omega

/-- **Exact Polarity-Split XOR Composition Theorem (`formulaSize_xor_eq`)**. -/
theorem formulaSize_xor_eq {n m : Nat} (hn : 0 < n) (hm : 0 < m)
    (f : (Fin n → Bool) → Bool) (hncf : ¬ IsConstant f) (hpf : L_plus f = formulaSize f)
    (g : (Fin m → Bool) → Bool) (hncg : ¬ IsConstant g) (hpg : L_plus g = formulaSize g) :
    formulaSize (xorComp f g) = 2 * formulaSize f + 2 * formulaSize g := by
  apply Nat.le_antisymm
  · rcases exists_min_formula (hasFormula_fin hn f) with ⟨Tf, hTf, hsf⟩
    rcases exists_min_formula (hasFormula_fin hm g) with ⟨Tg, hTg, hsg⟩
    let Tf' := Tf.mapVars (fun i : Fin n => (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n m)⟩ : Fin (n + m))) (fun _ => false)
    let Tg' := Tg.mapVars (fun j : Fin m => (⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩ : Fin (n + m))) (fun _ => false)
    let T : Formula (Fin (n + m)) := .node .and (.node .or Tf' Tg') (.node .or Tf'.neg Tg'.neg)
    have hT : T.eval = xorComp f g := by
      funext env
      simp only [T, Tf', Tg', Formula.eval, Formula.eval_neg, Formula.eval_mapVars, hTf, hTg, xorComp, GateOp.eval]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases f (fun i => env ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n m)⟩) <;>
      cases g (fun j => env ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩) <;> rfl
    have hle := formulaSize_le T hT
    simp only [T, Tf', Tg', Formula.size, Formula.size_neg, Formula.size_mapVars, hsf, hsg] at hle
    omega
  · have h := formulaSize_xor_ge_two_L_plus hn hm f hncf g hncg
    rw [hpf, hpg] at h; exact h

/-- Symmetric corollary for `comp xor2 f`: `L(XOR_2 ◇ f) = 4 * L(f)` whenever `L^+(f) = L(f)`. -/
theorem formulaSize_comp_xor2_eq {n : Nat} (hn : 0 < n)
    (f : (Fin n → Bool) → Bool) (hnc : ¬ IsConstant f) (hpf : L_plus f = formulaSize f) :
    formulaSize (comp xor2 f) = 4 * formulaSize f := by
  have heq_sz : formulaSize (comp xor2 f) = formulaSize (xorComp f f) := by
    refine formulaSize_eq_of_npn
      (φ := fun p : Fin (n + n) => (⟨p.val, by omega⟩ : Fin (2 * n)))
      (ψ := fun p : Fin (2 * n) => (⟨p.val, by omega⟩ : Fin (n + n)))
      (fun a => Fin.ext rfl) (fun _ => false) (hasFormula_fin (by omega) (xorComp f f)) ?_
    intro env
    simp only [comp, xor2, xorComp, Bool.false_eq_true, ↓reduceIte]
    congr 1
    · congr 1; funext i; congr 1; apply Fin.ext; simp [blockIdx]
    · congr 1; funext j; congr 1; apply Fin.ext; simp [blockIdx]
  rw [heq_sz, formulaSize_xor_eq hn hn f hnc hpf f hnc hpf]
  omega

end KrwPolarityDepth
