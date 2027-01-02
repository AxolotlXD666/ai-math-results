module

public import KrwPolarityDepth.PositiveLeaves

@[expose] public section

namespace KrwPolarityDepth

open Formula

/-!
# Exact Reverse Parity–Majority & Parity–Threshold Families and Exact KRW Depth Additivity

Pure combinatorial proofs of:
1. `L(a ⊕ MAJ_3) = 12` and `d(a ⊕ MAJ_3) = 4`,
2. `L(h_m ⊕ MAJ_3) = 10 + 2 * m` for any read-once `h_m`,
3. `L(XOR_2 ◇ MAJ_3) = 20` and `d(XOR_2 ◇ MAJ_3) = 5` (exact commutativity with `MAJ_3 ◇ XOR_2`),
4. `L(IP_4 ◇ MAJ_3) = 40` and `d(IP_4 ◇ MAJ_3) = 6` (exact commutativity with `MAJ_3 ◇ IP_4`),
5. Bi-parametric infinite families `L((XOR_2 ◇ h_m ◇ MAJ_3) ◇ h'_r) = 20 * m * r` and
   `L((XOR_2 ◇ h_m ◇ T_3^4) ◇ h'_r) = 32 * m * r` (superspectral ratio `4/3 > 5/4`),
6. Exact KRW depth additivity `d = 5 + k + l` on balanced binary read-once trees `h_{2^k}, h'_{2^l}`.
-/

/-! ## Non-constancy & base read-once helpers -/

theorem id1_not_const : ¬ IsConstant id1 := by
  rintro ⟨b, hb⟩
  have h0 := hb (fun _ => false); have h1 := hb (fun _ => true)
  simp [id1] at h0 h1; simp_all

theorem maj3_not_const : ¬ IsConstant maj3 := by
  rintro ⟨b, hb⟩
  have h0 := hb (fin3Env false false false); have h1 := hb (fin3Env true true true)
  simp [maj3, maj3Val, fin3Env] at h0 h1; simp_all

theorem thr3_4_not_const : ¬ IsConstant thr3_4 := by
  rintro ⟨b, hb⟩
  have h0 := hb (fin4Env false false false false); have h1 := hb (fin4Env true true true true)
  simp [thr3_4, fin4Env] at h0 h1; simp_all

theorem and2_isMonoReadOnce : IsMonoReadOnce and2 := by
  refine ⟨?_, .node .and (.lit 0 true) (.lit 1 true), rfl, rfl,
    funext fun env => by simp [Formula.eval, GateOp.eval, and2]⟩
  intro i; fin_cases i
  · exact ⟨fin2Env false true, by decide⟩
  · exact ⟨fin2Env true false, by decide⟩

theorem isMonoReadOnce_formulaSize {m : Nat} (hm : 0 < m)
    {h : (Fin m → Bool) → Bool} (hro : IsMonoReadOnce h) :
    formulaSize h = m := by
  rcases hro with ⟨hdep, Th, _, hsz, hev⟩
  apply Nat.le_antisymm
  · have := formulaSize_le Th hev; omega
  · rcases exists_min_formula (hasFormula_fin hm h) with ⟨T, hT, hTsz⟩
    rw [← hTsz, ← Formula.varCountSum_finRange T]
    have aux : ∀ (l : List (Fin m)), l.length ≤ T.varCountSum l := by
      intro l; induction l with
      | nil => simp [Formula.varCountSum]
      | cons a as ih =>
        simp only [List.length_cons, Formula.varCountSum_cons]
        have := varCount_pos_of_dependsOn (hdep a) T hT; omega
    simpa [List.length_finRange] using aux (List.finRange m)

theorem isMonoReadOnce_not_const {m : Nat} (hm : 0 < m)
    {h : (Fin m → Bool) → Bool} (hro : IsMonoReadOnce h) :
    ¬ IsConstant h := by
  rintro ⟨b, hb⟩
  rcases hro.1 ⟨0, hm⟩ with ⟨env, hne⟩
  rw [hb, hb] at hne; exact hne rfl

theorem isReadOnce_not_const {m : Nat} (hm : 0 < m)
    {h : (Fin m → Bool) → Bool} (hro : IsReadOnce h) :
    ¬ IsConstant h := by
  rintro ⟨b, hb⟩
  rcases hro.1 ⟨0, hm⟩ with ⟨env, hne⟩
  rw [hb, hb] at hne; exact hne rfl

theorem comp_not_const {n m : Nat} (hn : 0 < n)
    {f : (Fin n → Bool) → Bool} (hncf : ¬ IsConstant f)
    {g : (Fin m → Bool) → Bool} (hncg : ¬ IsConstant g) :
    ¬ IsConstant (comp f g) := by
  rcases exists_false_true_of_not_const hncf with ⟨x₀, x₁, hx₀, hx₁⟩
  rcases exists_false_true_of_not_const hncg with ⟨y₀, y₁, hy₀, hy₁⟩
  let _ := hn
  rintro ⟨b, hb⟩
  have hm : 0 < m :=
    Classical.byContradiction fun hm0 => by
      have hmz : m = 0 := by omega
      subst hmz
      apply hncg; refine ⟨g (fun j => Fin.elim0 j), fun y => ?_⟩
      congr 1; funext j; exact Fin.elim0 j
  let decodeI : Fin (n * m) → Fin n := fun p =>
    ⟨p.val / m, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.isLt (Nat.mul_comm n m))⟩
  let decodeJ : Fin (n * m) → Fin m := fun p => ⟨p.val % m, Nat.mod_lt _ hm⟩
  have hdec : ∀ (i : Fin n) (j : Fin m), decodeI (blockIdx i j) = i ∧ decodeJ (blockIdx i j) = j := by
    intro i j; constructor
    · apply Fin.ext; dsimp only [decodeI, blockIdx]
      rw [Nat.mul_comm i.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    · apply Fin.ext; dsimp only [decodeJ, blockIdx]
      rw [Nat.mul_comm i.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have eval_lift : ∀ x : Fin n → Bool,
      comp f g (fun p => if x (decodeI p) then y₁ (decodeJ p) else y₀ (decodeJ p)) = f x := by
    intro x; simp only [comp]; congr 1; funext i
    have hfun : (fun j => if x (decodeI (blockIdx i j)) then y₁ (decodeJ (blockIdx i j))
        else y₀ (decodeJ (blockIdx i j))) = (if x i then y₁ else y₀) := by
      funext j; rw [(hdec i j).1, (hdec i j).2]; cases x i <;> rfl
    rw [hfun]; cases hx : x i <;> simp [hy₀, hy₁]
  have h0 := hb (fun p => if x₀ (decodeI p) then y₁ (decodeJ p) else y₀ (decodeJ p))
  have h1 := hb (fun p => if x₁ (decodeI p) then y₁ (decodeJ p) else y₀ (decodeJ p))
  rw [eval_lift x₀, hx₀] at h0; rw [eval_lift x₁, hx₁] at h1
  rw [← h0] at h1; cases h1

theorem xor2_not_const : ¬ IsConstant xor2 := by
  rintro ⟨b, hb⟩
  have h0 := hb (fin2Env false false); have h1 := hb (fin2Env true false)
  simp [xor2, fin2Env] at h0 h1; simp_all

theorem xor2_formula_depth_le : formulaDepth xor2 ≤ 2 := by
  let T : Formula (Fin 2) :=
    .node .and (.node .or (.lit 0 true) (.lit 1 true))
               (.node .or (.lit 0 false) (.lit 1 false))
  exact formulaDepth_le T (funext fun env => by
    simp [T, Formula.eval, GateOp.eval, xor2]; cases env 0 <;> cases env 1 <;> rfl)

/-- Every read-once function `h_m` on `Fin m` is NPN-equivalent (by per-variable polarity flips)
    to a monotone read-once function, and in particular has a formula where each variable appears
    once; hence `L(h_m ⊕ g) = 2 * m + 2 * L(g)` whenever `L^+(g) = L(g)`. -/
theorem readOnce_exists_flip_mono {m : Nat} (hm : 0 < m)
    {h : (Fin m → Bool) → Bool} (hro : IsReadOnce h) :
    ∃ flip : Fin m → Bool,
      IsMonoReadOnce (fun env => h (fun i => if flip i then !(env i) else env i)) := by
  rcases exists_min_formula (hasFormula_fin hm h) with ⟨T, hT, hsz⟩
  rw [hro.2] at hsz
  have hcnt1 : ∀ i : Fin m, T.varCount i = 1 := by
    have hge1 : ∀ i : Fin m, 1 ≤ T.varCount i := fun i => varCount_pos_of_dependsOn (hro.1 i) T hT
    have hsum := Formula.varCountSum_finRange T
    rw [hsz] at hsum
    have hle : ∀ (l : List (Fin m)), l.length ≤ T.varCountSum l := by
      intro l; induction l with
      | nil => simp [Formula.varCountSum]
      | cons a as ih => simp only [List.length_cons, Formula.varCountSum_cons]; have := hge1 a; omega
    intro i
    exact Classical.byContradiction fun hne => by
      have hge2 : 2 ≤ T.varCount i := by have := hge1 i; omega
      have hsplit : ∀ (l : List (Fin m)), i ∈ l → l.length + 1 ≤ T.varCountSum l := by
        intro l hi
        induction l with
        | nil => cases hi
        | cons a as ih =>
          simp only [List.length_cons, Formula.varCountSum_cons]
          rcases List.mem_cons.mp hi with rfl | has
          · have := hle as; omega
          · have := ih has; have := hge1 a; omega
      have := hsplit (List.finRange m) (List.mem_finRange i)
      simp [List.length_finRange] at this
      omega
  -- Flip variable `i` iff its unique leaf in `T` is negative (`posCountVar i = 0`).
  let flip : Fin m → Bool := fun i => T.posCountVar i == 0
  let Tm := T.mapVars id flip
  have hTm_mono : Tm.isMonotone = true := by
    have aux : ∀ (S : Formula (Fin m)), (∀ i, S.varCount i ≤ T.varCount i) →
        (∀ i, S.posCountVar i ≤ T.posCountVar i) →
        (∀ i, S.negCountVar i ≤ T.negCountVar i) →
        (S.mapVars id flip).isMonotone = true := by
      intro S hvc hpc hnc
      induction S with
      | lit v pol =>
        simp only [Formula.mapVars, Formula.isMonotone, flip]
        have h1 := hcnt1 v
        have hadd := Formula.posCountVar_add_negCountVar v T
        cases pol
        · -- negative leaf in S => negCountVar v T ≥ 1 => posCountVar v T = 0 => flip v = true
          have hnv : 1 ≤ T.negCountVar v := by
            have := hnc v; simp [Formula.negCountVar] at this; exact this
          have hpz : T.posCountVar v = 0 := by omega
          simp [hpz]
        · -- positive leaf in S => posCountVar v T ≥ 1 => flip v = false
          have hpv : 1 ≤ T.posCountVar v := by
            have := hpc v; simp [Formula.posCountVar] at this; exact this
          have hpne : T.posCountVar v ≠ 0 := by omega
          simp [hpne]
      | node op l r ihl ihr =>
        simp only [Formula.mapVars, Formula.isMonotone, Bool.and_eq_true]
        constructor
        · exact ihl (fun i => by have := hvc i; simp [Formula.varCount] at this; omega)
                    (fun i => by have := hpc i; simp [Formula.posCountVar] at this; omega)
                    (fun i => by have := hnc i; simp [Formula.negCountVar] at this; omega)
        · exact ihr (fun i => by have := hvc i; simp [Formula.varCount] at this; omega)
                    (fun i => by have := hpc i; simp [Formula.posCountVar] at this; omega)
                    (fun i => by have := hnc i; simp [Formula.negCountVar] at this; omega)
    exact aux T (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)
  refine ⟨flip, ?_, Tm, hTm_mono, by simp [Tm, hsz], ?_⟩
  · intro i
    rcases hro.1 i with ⟨env, hne⟩
    refine ⟨fun v => if flip v then !(env v) else env v, ?_⟩
    have hEq : ∀ b : Bool,
        (fun v => if flip v then !(updateEnv (fun u => if flip u then !(env u) else env u) i b v)
                  else updateEnv (fun u => if flip u then !(env u) else env u) i b v) =
        updateEnv env i (if flip i then !b else b) := by
      intro b; funext v; simp only [updateEnv]
      by_cases hvi : v = i
      · subst hvi; simp
      · simp only [hvi, ↓reduceIte]; cases flip v <;> simp
    dsimp only
    rw [hEq false, hEq true]
    cases flip i <;> simp [hne, Ne.symm hne]
  · funext env; simp [Tm, Formula.eval_mapVars, hT]

/-! ## Concrete Exact Reverse Parity–Majority Theorems -/

/-- Exact size `L(a ⊕ MAJ_3) = 12` (`litXorMaj3`). -/
theorem litXorMaj3_formula_size : formulaSize litXorMaj3 = 12 := by
  have hid_sz : formulaSize id1 = 1 := by
    apply Nat.le_antisymm
    · exact formulaSize_le (.lit 0 true) (funext fun _ => rfl)
    · rcases exists_min_formula (hasFormula_fin (by omega) id1) with ⟨T, _, hsz⟩
      rw [← hsz]; exact T.size_pos
  have hid_lp : L_plus id1 = 1 := by
    apply Nat.le_antisymm
    · exact L_plus_le (.lit 0 true) (funext fun _ => rfl)
    · rcases exists_min_posCount_formula (hasFormula_fin (by omega) id1) with ⟨T, hT, hp⟩
      rw [← hp]
      have h1 := posCountVar_pos_of_rising (w := 0) ⟨fun _ => false, by decide, by decide⟩ T hT
      have hle := Formula.posCountSum_le_posCount_of_nodup (xs := [(0 : Fin 1)]) (by simp) T
      simp [Formula.posCountSum] at hle; omega
  have h := formulaSize_xor_eq (by omega) (by omega) id1 id1_not_const (by omega)
    maj3 maj3_not_const (by rw [L_plus_maj3, maj3_formula_size])
  simpa [litXorMaj3, hid_sz, maj3_formula_size] using h

/-- Explicit depth-4 formula for `a ⊕ MAJ_3(x₁, x₂, x₃)` (`(a ∨ MAJ_3(X)) ∧ (¬a ∨ ¬MAJ_3(X))`). -/
def litXorMaj3Depth4Formula : Formula (Fin 4) :=
  .node .and
    (.node .or (.node .or (.lit 0 true) (.node .and (.lit 1 true) (.lit 2 true)))
               (.node .and (.lit 3 true) (.node .or (.lit 1 true) (.lit 2 true))))
    (.node .or (.node .or (.lit 0 false) (.node .and (.lit 1 false) (.lit 2 false)))
               (.node .and (.lit 3 false) (.node .or (.lit 1 false) (.lit 2 false))))

theorem eval_litXorMaj3Depth4Formula : litXorMaj3Depth4Formula.eval = litXorMaj3 := by
  funext env
  change (((env 0 || (env 1 && env 2)) || (env 3 && (env 1 || env 2))) &&
          ((!env 0 || (!env 1 && !env 2)) || (!env 3 && (!env 1 || !env 2)))) =
         (env 0 != maj3Val (env 1) (env 2) (env 3))
  simp only [maj3Val]
  cases env 0 <;> cases env 1 <;> cases env 2 <;> cases env 3 <;> rfl

/-- Exact depth `d(a ⊕ MAJ_3) = 4`. -/
theorem litXorMaj3_formula_depth : formulaDepth litXorMaj3 = 4 := by
  apply Nat.le_antisymm
  · exact formulaDepth_le litXorMaj3Depth4Formula eval_litXorMaj3Depth4Formula
  · have h := formulaSize_le_two_pow_depth (hasFormula_fin (by omega) litXorMaj3)
    rw [litXorMaj3_formula_size] at h
    exact Classical.byContradiction fun hlt => by
      have hd : formulaDepth litXorMaj3 ≤ 3 := by omega
      have hpow : 2 ^ formulaDepth litXorMaj3 ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) hd
      omega

/-- Exact size `L(h_m ⊕ MAJ_3) = 10 + 2 * m` for any read-once `h_m` on `Fin m` (`m > 0`). -/
theorem readOnce_xor_maj3_formula_size {m : Nat} (hm : 0 < m)
    (h : (Fin m → Bool) → Bool) (hro : IsReadOnce h) :
    formulaSize (xorComp h maj3) = 10 + 2 * m := by
  obtain ⟨flip, hmono⟩ := readOnce_exists_flip_mono hm hro
  let hmFn : (Fin m → Bool) → Bool := fun env => h (fun i => if flip i then !(env i) else env i)
  have hEq : formulaSize (xorComp h maj3) = formulaSize (xorComp hmFn maj3) := by
    let flipAll : Fin (m + 3) → Bool := fun p => if hp : p.val < m then flip ⟨p.val, hp⟩ else false
    refine formulaSize_eq_of_npn id id (fun _ => rfl) flipAll (hasFormula_fin (by omega) (xorComp hmFn maj3)) ?_
    intro env
    simp only [xorComp, hmFn, id, flipAll]
    congr 1
    · congr 1; funext i; simp only [i.isLt, ↓reduceDIte]
      cases flip i <;> simp
    · congr 1; funext j
      have hnot : ¬ (m + j.val < m) := by omega
      simp [hnot]
  rw [hEq]
  have hsz_hm : formulaSize hmFn = m := isMonoReadOnce_formulaSize hm hmono
  have hlp_hm : L_plus hmFn = m := by
    have hcomp := L_plus_comp_monoReadOnce hm (by omega) hmFn hmono id1 id1_not_const
    have hid_lp : L_plus id1 = 1 := by
      apply Nat.le_antisymm
      · exact L_plus_le (.lit 0 true) (funext fun _ => rfl)
      · rcases exists_min_posCount_formula (hasFormula_fin (by omega) id1) with ⟨T, hT, hp⟩
        rw [← hp]
        have h1 := posCountVar_pos_of_rising (w := 0) ⟨fun _ => false, by decide, by decide⟩ T hT
        have hle := Formula.posCountSum_le_posCount_of_nodup (xs := [(0 : Fin 1)]) (by simp) T
        simp [Formula.posCountSum] at hle; omega
    rw [hid_lp] at hcomp
    have hcomp' : L_plus (comp hmFn id1) = m := by omega
    have hsame : L_plus (comp hmFn id1) = L_plus hmFn := by
      apply Nat.le_antisymm
      · refine L_plus_le_of_mapVars_noFlip (fun i : Fin m => (⟨i.val, by omega⟩ : Fin (m * 1)))
          (hasFormula_fin hm hmFn) (fun env => ?_)
        simp only [comp, id1]; congr 1; funext i; congr 1; apply Fin.ext; simp [blockIdx]
      · refine L_plus_le_of_mapVars_noFlip (fun p : Fin (m * 1) => (⟨p.val, by omega⟩ : Fin m))
          (hasFormula_fin (by omega) (comp hmFn id1)) (fun env => ?_)
        simp only [comp, id1]; congr 1; funext i; congr 1; apply Fin.ext; simp [blockIdx]
    omega
  have hres := formulaSize_xor_eq hm (by omega) hmFn (isMonoReadOnce_not_const hm hmono) (by omega)
    maj3 maj3_not_const (by rw [L_plus_maj3, maj3_formula_size])
  rw [hsz_hm, maj3_formula_size] at hres
  omega

/-- Exact size `L(XOR_2 ◇ MAJ_3) = 20` (commutes with `L(MAJ_3 ◇ XOR_2) = 20`). -/
theorem xor2_comp_maj3_formula_size : formulaSize (comp xor2 maj3) = 20 := by
  have h := formulaSize_comp_xor2_eq (by omega) maj3 maj3_not_const
    (by rw [L_plus_maj3, maj3_formula_size])
  rw [maj3_formula_size] at h; exact h

/-- Exact depth `d(XOR_2 ◇ MAJ_3) = 5` (commutes with `d(MAJ_3 ◇ XOR_2) = 5`). -/
theorem xor2_comp_maj3_formula_depth : formulaDepth (comp xor2 maj3) = 5 := by
  apply Nat.le_antisymm
  · have hup := formulaDepth_comp_le (hasFormula_fin (by omega) xor2) (hasFormula_fin (by omega) maj3)
    have h1 := xor2_formula_depth_le
    rw [maj3_formula_depth] at hup; omega
  · have h := formulaSize_le_two_pow_depth (hasFormula_fin (by omega) (comp xor2 maj3))
    rw [xor2_comp_maj3_formula_size] at h
    exact Classical.byContradiction fun hlt => by
      have hd : formulaDepth (comp xor2 maj3) ≤ 4 := by omega
      have hpow : 2 ^ formulaDepth (comp xor2 maj3) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) hd
      omega

/-! ## Bi-Parametric Infinite Reverse Composition Families & Exact KRW Depth Additivity -/

/-- Bi-parametric reverse family `((XOR_2 ◇ (h_m ◇ g)) ◇ h'_r)` on `Fin ((2 * (m * n)) * r)`. -/
def revFamily {m n r : Nat}
    (h : (Fin m → Bool) → Bool)
    (g : (Fin n → Bool) → Bool)
    (h' : (Fin r → Bool) → Bool) :
    (Fin ((2 * (m * n)) * r) → Bool) → Bool :=
  comp (comp xor2 (comp h g)) h'

/-- General exact size theorem for `XOR_2 ◇ (h_m ◇ g)`: `L = 4 * m * L(g)` whenever `L^+(g) = L(g)`. -/
theorem xor2_comp_monoReadOnce_comp_size {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (h : (Fin m → Bool) → Bool) (hro : IsMonoReadOnce h)
    (g : (Fin n → Bool) → Bool) (hnc : ¬ IsConstant g) (hpg : L_plus g = formulaSize g) :
    formulaSize (comp xor2 (comp h g)) = 4 * m * formulaSize g := by
  have hlp : L_plus (comp h g) = m * formulaSize g := by
    rw [L_plus_comp_monoReadOnce hm hn h hro g hnc, hpg]
  have hsz_hg : formulaSize (comp h g) = m * formulaSize g := by
    apply Nat.le_antisymm
    · have hup := formulaSize_comp_le (hasFormula_fin hm h) (hasFormula_fin hn g)
      rw [isMonoReadOnce_formulaSize hm hro] at hup; exact hup
    · have := L_plus_le_formulaSize (hasFormula_fin (Nat.mul_pos hm hn) (comp h g))
      omega
  have hres := formulaSize_comp_xor2_eq (Nat.mul_pos hm hn) (comp h g)
    (comp_not_const hm (isMonoReadOnce_not_const hm hro) hnc) (by omega)
  rw [hsz_hg] at hres; rw [Nat.mul_assoc]; exact hres

/-- Exact size `L(IP_4 ◇ MAJ_3) = 40` (commutes with `L(MAJ_3 ◇ IP_4) = 40`). -/
theorem ip4_comp_maj3_formula_size : formulaSize (comp ip4 maj3) = 40 := by
  -- `comp ip4 maj3` (`Fin (4 * 3)`) is identical up to index bijection to `comp xor2 (comp and2 maj3)` (`Fin (2 * (2 * 3))`).
  have hbi : formulaSize (comp ip4 maj3) = formulaSize (comp xor2 (comp and2 maj3)) := by
    refine formulaSize_eq_of_npn
      (φ := fun p : Fin (2 * (2 * 3)) => (⟨p.val, by omega⟩ : Fin (4 * 3)))
      (ψ := fun p : Fin (4 * 3) => (⟨p.val, by omega⟩ : Fin (2 * (2 * 3))))
      (fun a => Fin.ext rfl) (fun _ => false)
      (hasFormula_fin (by omega) (comp xor2 (comp and2 maj3))) ?_
    intro env
    simp only [comp, ip4, xor2, and2, maj3, maj3Val, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [hbi, xor2_comp_monoReadOnce_comp_size (by omega) (by omega) and2 and2_isMonoReadOnce
    maj3 maj3_not_const (by rw [L_plus_maj3, maj3_formula_size]), maj3_formula_size]

/-- Exact depth `d(IP_4 ◇ MAJ_3) = 6` (commutes with `d(MAJ_3 ◇ IP_4) = 6`). -/
theorem ip4_comp_maj3_formula_depth : formulaDepth (comp ip4 maj3) = 6 := by
  apply Nat.le_antisymm
  · have hip4 : formulaDepth ip4 ≤ 3 := by
      unfold ip4
      have h1 := formulaDepth_comp_le (hasFormula_fin (by omega) xor2) (hasFormula_fin (by omega) and2)
      have h2 := xor2_formula_depth_le
      have h3 : formulaDepth and2 ≤ 1 :=
        formulaDepth_le (.node .and (.lit 0 true) (.lit 1 true))
          (funext fun env => by simp [Formula.eval, GateOp.eval, and2])
      omega
    have hup := formulaDepth_comp_le (hasFormula_fin (by omega) ip4) (hasFormula_fin (by omega) maj3)
    rw [maj3_formula_depth] at hup; omega
  · have h := formulaSize_le_two_pow_depth (hasFormula_fin (by omega) (comp ip4 maj3))
    rw [ip4_comp_maj3_formula_size] at h
    exact Classical.byContradiction fun hlt => by
      have hd : formulaDepth (comp ip4 maj3) ≤ 5 := by omega
      have hpow : 2 ^ formulaDepth (comp ip4 maj3) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by omega) hd
      omega

/-- **Bi-Parametric Infinite Reverse Parity–Majority Family**:
    `L((XOR_2 ◇ (h_m ◇ MAJ_3)) ◇ h'_r) = 20 * m * r` (superspectral ratio `5/4`). -/
theorem revFamily_maj3_formula_size {m r : Nat} (hm : 0 < m) (hr : 0 < r)
    (h : (Fin m → Bool) → Bool) (hro : IsMonoReadOnce h)
    (h' : (Fin r → Bool) → Bool) (hro' : IsReadOnce h') :
    formulaSize (revFamily h maj3 h') = 20 * m * r := by
  unfold revFamily
  have hnc_inner : ¬ IsConstant (comp xor2 (comp h maj3)) :=
    comp_not_const (by omega) xor2_not_const
      (comp_not_const hm (isMonoReadOnce_not_const hm hro) maj3_not_const)
  rw [comp_readOnce_formula_size (by omega) hr _ hnc_inner h' hro',
      xor2_comp_monoReadOnce_comp_size hm (by omega) h hro maj3 maj3_not_const
        (by rw [L_plus_maj3, maj3_formula_size]),
      maj3_formula_size]
  have hcomm : r * (4 * m * 5) = 20 * m * r := by
    rw [Nat.mul_comm r, Nat.mul_assoc 4 m 5, Nat.mul_comm m 5, ← Nat.mul_assoc 4 5 m]
  exact hcomm

/-- **Bi-Parametric Infinite Reverse Parity–Threshold Family**:
    `L((XOR_2 ◇ (h_m ◇ T_3^4)) ◇ h'_r) = 32 * m * r` (superspectral ratio `4/3 > 5/4`!). -/
theorem revFamily_thr3_4_formula_size {m r : Nat} (hm : 0 < m) (hr : 0 < r)
    (h : (Fin m → Bool) → Bool) (hro : IsMonoReadOnce h)
    (h' : (Fin r → Bool) → Bool) (hro' : IsReadOnce h') :
    formulaSize (revFamily h thr3_4 h') = 32 * m * r := by
  unfold revFamily
  have hnc_inner : ¬ IsConstant (comp xor2 (comp h thr3_4)) :=
    comp_not_const (by omega) xor2_not_const
      (comp_not_const hm (isMonoReadOnce_not_const hm hro) thr3_4_not_const)
  rw [comp_readOnce_formula_size (by omega) hr _ hnc_inner h' hro',
      xor2_comp_monoReadOnce_comp_size hm (by omega) h hro thr3_4 thr3_4_not_const
        (by rw [L_plus_t34, thr3_4_formula_size]),
      thr3_4_formula_size]
  have hcomm : r * (4 * m * 8) = 32 * m * r := by
    rw [Nat.mul_comm r, Nat.mul_assoc 4 m 8, Nat.mul_comm m 8, ← Nat.mul_assoc 4 8 m]
  exact hcomm

/-- **Exact KRW Depth Additivity on Balanced Binary Read-Once Trees (`MAJ_3` family)**:
    When `h` is monotone read-once on `2^k` variables with `d(h) ≤ k` and `h'` is read-once on
    `2^l` variables with `d(h') ≤ l`,
    `d((XOR_2 ◇ (h ◇ MAJ_3)) ◇ h') = 5 + k + l = d(XOR_2) + d(h) + d(MAJ_3) + d(h')`. -/
theorem revFamily_maj3_formula_depth {k l : Nat}
    (h : (Fin (2 ^ k) → Bool) → Bool) (hro : IsMonoReadOnce h) (hd : formulaDepth h ≤ k)
    (h' : (Fin (2 ^ l) → Bool) → Bool) (hro' : IsReadOnce h') (hd' : formulaDepth h' ≤ l) :
    formulaDepth (revFamily h maj3 h') = 5 + k + l := by
  have hkpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hlpos : 0 < 2 ^ l := Nat.two_pow_pos l
  apply Nat.le_antisymm
  · unfold revFamily
    have h1 := formulaDepth_comp_le (hasFormula_fin (by omega) (comp xor2 (comp h maj3)))
      (hasFormula_fin hlpos h')
    have h2 := formulaDepth_comp_le (hasFormula_fin (by omega) xor2)
      (hasFormula_fin (Nat.mul_pos hkpos (by omega)) (comp h maj3))
    have h3 := formulaDepth_comp_le (hasFormula_fin hkpos h) (hasFormula_fin (by omega) maj3)
    have hxor := xor2_formula_depth_le
    rw [maj3_formula_depth] at h3
    omega
  · have hsz := revFamily_maj3_formula_size hkpos hlpos h hro h' hro'
    have hpos_all : 0 < 2 * (2 ^ k * 3) * 2 ^ l :=
      Nat.mul_pos (Nat.mul_pos (by omega) (Nat.mul_pos hkpos (by omega))) hlpos
    have hle := formulaSize_le_two_pow_depth (hasFormula_fin hpos_all (revFamily h maj3 h'))
    rw [hsz] at hle
    exact Classical.byContradiction fun hlt => by
      have hd_le : formulaDepth (revFamily h maj3 h') ≤ 4 + k + l := by omega
      have hpow : 2 ^ formulaDepth (revFamily h maj3 h') ≤ 2 ^ (4 + k + l) :=
        Nat.pow_le_pow_right (by omega) hd_le
      have h16 : 2 ^ (4 + k + l) = 16 * 2 ^ k * 2 ^ l := by
        rw [Nat.pow_add, Nat.pow_add]
      have hgt : 16 * 2 ^ k * 2 ^ l < 20 * 2 ^ k * 2 ^ l := by
        have h1 : 16 * 2 ^ k < 20 * 2 ^ k := Nat.mul_lt_mul_of_pos_right (by omega) hkpos
        exact Nat.mul_lt_mul_of_pos_right h1 hlpos
      omega

/-- **Exact KRW Depth Additivity on Balanced Binary Read-Once Trees (`T_3^4` family)**:
    `d((XOR_2 ◇ (h ◇ T_3^4)) ◇ h') = 5 + k + l`. -/
theorem revFamily_thr3_4_formula_depth {k l : Nat}
    (h : (Fin (2 ^ k) → Bool) → Bool) (hro : IsMonoReadOnce h) (hd : formulaDepth h ≤ k)
    (h' : (Fin (2 ^ l) → Bool) → Bool) (hro' : IsReadOnce h') (hd' : formulaDepth h' ≤ l) :
    formulaDepth (revFamily h thr3_4 h') = 5 + k + l := by
  have hkpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hlpos : 0 < 2 ^ l := Nat.two_pow_pos l
  apply Nat.le_antisymm
  · unfold revFamily
    have h1 := formulaDepth_comp_le (hasFormula_fin (by omega) (comp xor2 (comp h thr3_4)))
      (hasFormula_fin hlpos h')
    have h2 := formulaDepth_comp_le (hasFormula_fin (by omega) xor2)
      (hasFormula_fin (Nat.mul_pos hkpos (by omega)) (comp h thr3_4))
    have h3 := formulaDepth_comp_le (hasFormula_fin hkpos h) (hasFormula_fin (by omega) thr3_4)
    have hxor := xor2_formula_depth_le
    rw [thr3_4_formula_depth] at h3
    omega
  · have hsz := revFamily_thr3_4_formula_size hkpos hlpos h hro h' hro'
    have hpos_all : 0 < 2 * (2 ^ k * 4) * 2 ^ l :=
      Nat.mul_pos (Nat.mul_pos (by omega) (Nat.mul_pos hkpos (by omega))) hlpos
    have hle := formulaSize_le_two_pow_depth (hasFormula_fin hpos_all (revFamily h thr3_4 h'))
    rw [hsz] at hle
    exact Classical.byContradiction fun hlt => by
      have hd_le : formulaDepth (revFamily h thr3_4 h') ≤ 4 + k + l := by omega
      have hpow : 2 ^ formulaDepth (revFamily h thr3_4 h') ≤ 2 ^ (4 + k + l) :=
        Nat.pow_le_pow_right (by omega) hd_le
      have h16 : 2 ^ (4 + k + l) = 16 * 2 ^ k * 2 ^ l := by
        rw [Nat.pow_add, Nat.pow_add]
      have hgt : 16 * 2 ^ k * 2 ^ l < 32 * 2 ^ k * 2 ^ l := by
        have h1 : 16 * 2 ^ k < 32 * 2 ^ k := Nat.mul_lt_mul_of_pos_right (by omega) hkpos
        exact Nat.mul_lt_mul_of_pos_right h1 hlpos
      omega

end KrwPolarityDepth
