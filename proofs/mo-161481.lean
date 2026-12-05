import OMAStatements.S_mo_161481

namespace OMA.S_mo_161481_Proof

open OMA.S_mo_161481
open scoped Matrix

/-! ### Part 1: Solid angle comparison -/

private lemma arg_lt_arg_of_pos {D₁ N₁ D₂ N₂ : ℝ}
    (hD₁ : 0 < D₁) (hN₁ : 0 < N₁) (hD₂ : 0 < D₂) (hN₂ : 0 < N₂)
    (hcross : N₁ * D₂ < N₂ * D₁) :
    Complex.arg ((D₁ : ℂ) + (N₁ : ℂ) * Complex.I) <
      Complex.arg ((D₂ : ℂ) + (N₂ : ℂ) * Complex.I) := by
  have harg : ∀ (D N : ℝ), 0 < D → 0 < N →
      Complex.arg ((D : ℂ) + (N : ℂ) * Complex.I) =
        Real.arcsin (N / Real.sqrt (D ^ 2 + N ^ 2)) := by
    intro D N hD hN
    rw [Complex.arg]
    have hre : 0 ≤ ((D : ℂ) + (N : ℂ) * Complex.I).re := by simp [hD.le]
    rw [if_pos hre]
    have him : ((D : ℂ) + (N : ℂ) * Complex.I).im = N := by simp
    have hnorm : ‖(D : ℂ) + (N : ℂ) * Complex.I‖ = Real.sqrt (D ^ 2 + N ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp [sq]
    rw [him, hnorm]
  rw [harg D₁ N₁ hD₁ hN₁, harg D₂ N₂ hD₂ hN₂]
  have hs1 : 0 < Real.sqrt (D₁ ^ 2 + N₁ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : 0 < Real.sqrt (D₂ ^ 2 + N₂ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hmem : ∀ (D N : ℝ), 0 < D → 0 < N →
      N / Real.sqrt (D ^ 2 + N ^ 2) ∈ Set.Icc (-1 : ℝ) 1 := by
    intro D N hD hN
    have hs : 0 < Real.sqrt (D ^ 2 + N ^ 2) := Real.sqrt_pos.mpr (by positivity)
    constructor
    · have : 0 ≤ N / Real.sqrt (D ^ 2 + N ^ 2) := div_nonneg hN.le hs.le
      linarith
    · rw [div_le_one hs]
      calc N = Real.sqrt (N ^ 2) := (Real.sqrt_sq hN.le).symm
        _ ≤ Real.sqrt (D ^ 2 + N ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  apply Real.strictMonoOn_arcsin (hmem D₁ N₁ hD₁ hN₁) (hmem D₂ N₂ hD₂ hN₂)
  rw [div_lt_div_iff₀ hs1 hs2]
  have hp1 : 0 < N₁ * D₂ := mul_pos hN₁ hD₂
  have hp2 : 0 < N₂ * D₁ := mul_pos hN₂ hD₁
  have hsqc : (N₁ * D₂) ^ 2 < (N₂ * D₁) ^ 2 := by nlinarith
  have hsq : (N₁ * Real.sqrt (D₂ ^ 2 + N₂ ^ 2)) ^ 2 < (N₂ * Real.sqrt (D₁ ^ 2 + N₁ ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith
  nlinarith [mul_nonneg hN₁.le hs2.le, mul_nonneg hN₂.le hs1.le]

private lemma solidAngle_eval {v : Fin 4 → P3} {i : Fin 4} {a b c : P3}
    (ha : v (i.succAbove 0) - v i = a)
    (hb : v (i.succAbove 1) - v i = b)
    (hc : v (i.succAbove 2) - v i = c) :
    solidAngle v i = 2 * Complex.arg
      (((len a * len b * len c + dot a b * len c + dot a c * len b + dot b c * len a : ℝ) : ℂ) +
        ((|triple a b c| : ℝ) : ℂ) * Complex.I) := by
  unfold solidAngle
  rw [ha, hb, hc]

private lemma dot_vec (x0 x1 x2 y0 y1 y2 : ℝ) :
    dot ![x0, x1, x2] ![y0, y1, y2] = x0 * y0 + x1 * y1 + x2 * y2 := by
  simp [dot, Fin.sum_univ_three]

private lemma triple_vec (a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℝ) :
    triple ![a0, a1, a2] ![b0, b1, b2] ![c0, c1, c2] =
      a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0) := by
  simp [triple, Matrix.det_fin_three]
  ring

private lemma quarterOct_solidAngle_0 :
    solidAngle quarterOct 0 =
      2 * Complex.arg (((6 + 4 * Real.sqrt 2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I) := by
  have ha : quarterOct ((0 : Fin 4).succAbove 0) - quarterOct 0 = ![0, 0, -2] := by
    ext r; fin_cases r <;> simp [quarterOct] <;> norm_num
  have hb : quarterOct ((0 : Fin 4).succAbove 1) - quarterOct 0 = ![1, 0, -1] := by
    ext r; fin_cases r <;> simp [quarterOct] <;> norm_num
  have hc : quarterOct ((0 : Fin 4).succAbove 2) - quarterOct 0 = ![0, 1, -1] := by
    ext r; fin_cases r <;> simp [quarterOct] <;> norm_num
  rw [solidAngle_eval ha hb hc]
  have hlen_a : len ![0, 0, -2] = 2 := by
    unfold len; rw [dot_vec]; norm_num
  have hlen_b : len ![1, 0, -1] = Real.sqrt 2 := by
    unfold len; rw [dot_vec]; norm_num
  have hlen_c : len ![0, 1, -1] = Real.sqrt 2 := by
    unfold len; rw [dot_vec]; norm_num
  have hab : dot ![0, 0, -2] ![1, 0, -1] = 2 := by rw [dot_vec]; norm_num
  have hac : dot ![0, 0, -2] ![0, 1, -1] = 2 := by rw [dot_vec]; norm_num
  have hbc : dot ![1, 0, -1] ![0, 1, -1] = 1 := by rw [dot_vec]; norm_num
  have htr : |triple ![0, 0, -2] ![1, 0, -1] ![0, 1, -1]| = 2 := by
    rw [triple_vec]; norm_num
  rw [hlen_a, hlen_b, hlen_c, hab, hac, hbc, htr]
  have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hD : (2 * Real.sqrt 2 * Real.sqrt 2 + 2 * Real.sqrt 2 + 2 * Real.sqrt 2 + 1 * 2 : ℝ) =
      6 + 4 * Real.sqrt 2 := by nlinarith
  rw [hD]

/-! ### Part 2: Reference BCC disphenoid and orthogonal symmetries -/

private def refV : Fin 4 → P3
  | 0 => ![0, 0, 0]
  | 1 => ![2, 0, 0]
  | 2 => ![1, 1, 1]
  | 3 => ![1, 1, -1]

private lemma refV_solidAngle (i : Fin 4) :
    solidAngle refV i =
      2 * Complex.arg (((8 + 4 * Real.sqrt 3 : ℝ) : ℂ) + ((4 : ℝ) : ℂ) * Complex.I) := by
  have h3sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  match i with
  | 0 =>
    have ha : refV ((0 : Fin 4).succAbove 0) - refV 0 = ![2, 0, 0] := by
      have : (0 : Fin 4).succAbove 0 = 1 := by decide
      rw [this]; ext r; fin_cases r <;> simp [refV]
    have hb : refV ((0 : Fin 4).succAbove 1) - refV 0 = ![1, 1, 1] := by
      have : (0 : Fin 4).succAbove 1 = 2 := by decide
      rw [this]; ext r; fin_cases r <;> simp [refV]
    have hc : refV ((0 : Fin 4).succAbove 2) - refV 0 = ![1, 1, -1] := by
      have : (0 : Fin 4).succAbove 2 = 3 := by decide
      rw [this]; ext r; fin_cases r <;> simp [refV]
    rw [solidAngle_eval ha hb hc]
    simp only [len, dot_vec, triple_vec]
    norm_num
    congr 1
    have h6 : (2 * (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)) = 6 := by
      exact_mod_cast (by nlinarith : (2 * Real.sqrt 3 * Real.sqrt 3 : ℝ) = 6)
    rw [h6]; ring
  | 1 =>
    have ha : refV ((1 : Fin 4).succAbove 0) - refV 1 = ![-2, 0, 0] := by
      have : (1 : Fin 4).succAbove 0 = 0 := by decide
      rw [this]; ext r; fin_cases r <;> simp [refV]
    have hb : refV ((1 : Fin 4).succAbove 1) - refV 1 = ![-1, 1, 1] := by
      have : (1 : Fin 4).succAbove 1 = 2 := by decide
      rw [this]; ext r; fin_cases r <;> simp [refV] <;> norm_num
    have hc : refV ((1 : Fin 4).succAbove 2) - refV 1 = ![-1, 1, -1] := by
      have : (1 : Fin 4).succAbove 2 = 3 := by decide
      rw [this]; ext r; fin_cases r <;> simp [refV] <;> norm_num
    rw [solidAngle_eval ha hb hc]
    simp only [len, dot_vec, triple_vec]
    norm_num
    congr 1
    have h6 : (2 * (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)) = 6 := by
      exact_mod_cast (by nlinarith : (2 * Real.sqrt 3 * Real.sqrt 3 : ℝ) = 6)
    rw [h6]; ring
  | 2 =>
    have ha : refV ((2 : Fin 4).succAbove 0) - refV 2 = ![-1, -1, -1] := by
      have : (2 : Fin 4).succAbove 0 = 0 := by decide
      rw [this]; ext r; fin_cases r <;> simp [refV]
    have hb : refV ((2 : Fin 4).succAbove 1) - refV 2 = ![1, -1, -1] := by
      have : (2 : Fin 4).succAbove 1 = 1 := by decide
      rw [this]; ext r; fin_cases r <;> simp [refV] <;> norm_num
    have hc : refV ((2 : Fin 4).succAbove 2) - refV 2 = ![0, 0, -2] := by
      have : (2 : Fin 4).succAbove 2 = 3 := by decide
      rw [this]; ext r; fin_cases r <;> simp [refV] <;> norm_num
    rw [solidAngle_eval ha hb hc]
    simp only [len, dot_vec, triple_vec]
    norm_num
    congr 1; ring
  | 3 =>
    have ha : refV ((3 : Fin 4).succAbove 0) - refV 3 = ![-1, -1, 1] := by
      have : (3 : Fin 4).succAbove 0 = 0 := by decide
      rw [this]; ext r; fin_cases r <;> simp [refV]
    have hb : refV ((3 : Fin 4).succAbove 1) - refV 3 = ![1, -1, 1] := by
      have : (3 : Fin 4).succAbove 1 = 1 := by decide
      rw [this]; ext r; fin_cases r <;> simp [refV] <;> norm_num
    have hc : refV ((3 : Fin 4).succAbove 2) - refV 3 = ![0, 0, 2] := by
      have : (3 : Fin 4).succAbove 2 = 2 := by decide
      rw [this]; ext r; fin_cases r <;> simp [refV] <;> norm_num
    rw [solidAngle_eval ha hb hc]
    simp only [len, dot_vec, triple_vec]
    norm_num
    congr 1; ring

private lemma quarterOctMin_lt_refV (i : Fin 4) :
    quarterOctMin < solidAngle refV i := by
  have hle : quarterOctMin ≤ solidAngle quarterOct 0 :=
    ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) 0
  refine lt_of_le_of_lt hle ?_
  rw [quarterOct_solidAngle_0, refV_solidAngle i]
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  apply arg_lt_arg_of_pos (by positivity) (by norm_num) (by positivity) (by norm_num)
  have h2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3 : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith

/-! ### Part 3: The BCC disphenoid honeycomb -/

private structure BccIdx where
  a : ℤ
  b : ℤ
  c : ℤ
  π : Equiv.Perm (Fin 3)
  s : Bool
  deriving DecidableEq

private def bccOrigin (idx : BccIdx) : P3
  | 0 => (2 * idx.a : ℝ)
  | 1 => (2 * idx.b : ℝ)
  | 2 => (2 * idx.c : ℝ)

private def sgn (s : Bool) : ℝ := if s then 1 else -1

private lemma sgn_mul_self (s : Bool) : sgn s * sgn s = 1 := by cases s <;> simp [sgn]
private lemma sgn_abs (s : Bool) : |sgn s| = 1 := by cases s <;> simp [sgn]

private def applyRot (π : Equiv.Perm (Fin 3)) (s : Bool) (x : P3) : P3 :=
  fun r => (if π r = 1 then sgn s else 1) * x (π r)

private def applyRotInv (π : Equiv.Perm (Fin 3)) (s : Bool) (y : P3) : P3 :=
  fun r => (if r = 1 then sgn s else 1) * y (π.symm r)

private lemma applyRot_leftInv (π : Equiv.Perm (Fin 3)) (s : Bool) (x : P3) :
    applyRotInv π s (applyRot π s x) = x := by
  ext r
  dsimp [applyRotInv, applyRot]
  simp only [Equiv.apply_symm_apply]
  split_ifs
  · rw [← mul_assoc, sgn_mul_self, one_mul]
  · simp

private lemma applyRot_rightInv (π : Equiv.Perm (Fin 3)) (s : Bool) (y : P3) :
    applyRot π s (applyRotInv π s y) = y := by
  ext r
  dsimp [applyRotInv, applyRot]
  simp only [Equiv.symm_apply_apply]
  split_ifs
  · rw [← mul_assoc, sgn_mul_self, one_mul]
  · simp

private lemma applyRot_add (π : Equiv.Perm (Fin 3)) (s : Bool) (x y : P3) :
    applyRot π s (x + y) = applyRot π s x + applyRot π s y := by
  ext r; dsimp [applyRot]; ring

private lemma applyRot_sub (π : Equiv.Perm (Fin 3)) (s : Bool) (x y : P3) :
    applyRot π s (x - y) = applyRot π s x - applyRot π s y := by
  ext r; dsimp [applyRot]; ring

private lemma applyRot_smul (π : Equiv.Perm (Fin 3)) (s : Bool) (c : ℝ) (x : P3) :
    applyRot π s (c • x) = c • applyRot π s x := by
  ext r; dsimp [applyRot]; ring

private lemma dot_applyRot (π : Equiv.Perm (Fin 3)) (s : Bool) (x y : P3) :
    dot (applyRot π s x) (applyRot π s y) = dot x y := by
  unfold dot applyRot
  have hterm : ∀ r : Fin 3,
      ((if π r = 1 then sgn s else 1) * x (π r)) *
        ((if π r = 1 then sgn s else 1) * y (π r)) = x (π r) * y (π r) := by
    intro r
    split_ifs
    · calc (sgn s * x (π r)) * (sgn s * y (π r))
          = (sgn s * sgn s) * (x (π r) * y (π r)) := by ring
        _ = x (π r) * y (π r) := by rw [sgn_mul_self, one_mul]
    · ring
  simp_rw [hterm]
  exact Equiv.sum_comp π (fun r => x r * y r)

private lemma len_applyRot (π : Equiv.Perm (Fin 3)) (s : Bool) (x : P3) :
    len (applyRot π s x) = len x := by
  unfold len
  rw [dot_applyRot]

private lemma abs_triple_applyRot (π : Equiv.Perm (Fin 3)) (s : Bool) (a b c : P3) :
    |triple (applyRot π s a) (applyRot π s b) (applyRot π s c)| = |triple a b c| := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![a, b, c]
  let Q : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j => if π j = i then (if i = 1 then sgn s else 1) else 0
  have hmul : Matrix.of ![applyRot π s a, applyRot π s b, applyRot π s c] = M * Q := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Q, M]
    rw [Finset.sum_eq_single (π j)]
    · fin_cases i <;> simp [applyRot, mul_comm]
    · intro k _ hk
      rw [if_neg hk.symm, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hQQt : Q * Qᵀ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, Q]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single (π.symm i)]
      · simp only [Equiv.apply_symm_apply, ite_true]
        split_ifs
        · exact sgn_mul_self s
        · norm_num
      · intro k _ hk
        have hne : π k ≠ i := fun h => hk (by rw [← h, Equiv.symm_apply_apply])
        rw [if_neg hne, mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · rw [if_neg hij, Finset.sum_eq_zero]
      intro k _
      by_cases hk : π k = i
      · have hne : π k ≠ j := by rw [hk]; exact hij
        rw [if_pos hk, if_neg hne, mul_zero]
      · rw [if_neg hk, zero_mul]
  have hdetQ : |Q.det| = 1 := by
    have h1 : (Q * Qᵀ).det = 1 := by rw [hQQt, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_transpose] at h1
    have hsq : Q.det ^ 2 = 1 := by rw [sq]; exact h1
    rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
  unfold triple
  rw [hmul, Matrix.det_mul, abs_mul, hdetQ, mul_one]

private def bccVerts (idx : BccIdx) (k : Fin 4) : P3 :=
  bccOrigin idx + applyRot idx.π idx.s (refV k)

private lemma bccVerts_solidAngle (idx : BccIdx) (i : Fin 4) :
    solidAngle (bccVerts idx) i = solidAngle refV i := by
  unfold solidAngle
  have hsub : ∀ j : Fin 4, bccVerts idx j - bccVerts idx i =
      applyRot idx.π idx.s (refV j - refV i) := by
    intro j
    dsimp [bccVerts]
    rw [add_sub_add_left_eq_sub, applyRot_sub]
  simp only [hsub, len_applyRot, dot_applyRot, abs_triple_applyRot]

private lemma refV_indep : AffineIndependent ℝ refV := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ refV (0 : Fin 4)]
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 : ∑ j : {x : Fin 4 // x ≠ 0}, g j • (refV j.1 - refV 0) = 0 := hg
  let f : Fin 3 → {x : Fin 4 // x ≠ 0} := fun r => ⟨r.succ, Fin.succ_ne_zero r⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun a b h => Fin.succ_injective _ (congrArg Subtype.val h), fun ⟨x, hx⟩ => ?_⟩
    obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.mpr hx
    exact ⟨r, rfl⟩
  have hsum : ∑ r : Fin 3, g (f r) • (refV r.succ - refV 0) = 0 := by
    rw [← h0]
    exact Fintype.sum_bijective f hbij _ _ (fun _ => rfl)
  have hc0 := congrFun hsum 0
  have hc1 := congrFun hsum 1
  have hc2 := congrFun hsum 2
  have hsucc0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have hsucc1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have hsucc2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  simp only [Finset.sum_apply, Fin.sum_univ_three, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply,
    smul_eq_mul, hsucc0, hsucc1, hsucc2] at hc0 hc1 hc2
  simp only [refV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail] at hc0 hc1 hc2
  simp [Function.comp_apply] at hc2
  have hg0 : g (f 0) = 0 := by linarith
  have hg1 : g (f 1) = 0 := by linarith
  have hg2 : g (f 2) = 0 := by linarith
  obtain ⟨r, rfl⟩ : ∃ r : Fin 3, f r = i := hbij.2 i
  fin_cases r
  · exact hg0
  · exact hg1
  · exact hg2

private lemma bccVerts_indep (idx : BccIdx) : AffineIndependent ℝ (bccVerts idx) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ (bccVerts idx) (0 : Fin 4)]
  have hlin := (affineIndependent_iff_linearIndependent_vsub ℝ refV (0 : Fin 4)).mp refV_indep
  rw [Fintype.linearIndependent_iff] at hlin ⊢
  intro g hg
  change ∑ j : {x : Fin 4 // x ≠ 0}, g j • (bccVerts idx j.1 - bccVerts idx 0) = 0 at hg
  apply hlin g
  change ∑ j : {x : Fin 4 // x ≠ 0}, g j • (refV j.1 - refV 0) = 0
  have hsum : ∀ (S : Finset {x : Fin 4 // x ≠ 0}),
      applyRot idx.π idx.s (∑ j ∈ S, g j • (refV j.1 - refV 0)) =
        ∑ j ∈ S, g j • (bccVerts idx j.1 - bccVerts idx 0) := by
    intro S
    induction S using Finset.cons_induction with
    | empty => ext r; simp [applyRot]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, applyRot_add, ih, applyRot_smul]
      congr 2
      dsimp [bccVerts]
      rw [add_sub_add_left_eq_sub, applyRot_sub]
  have h0 : applyRot idx.π idx.s (∑ j : {x : Fin 4 // x ≠ 0}, g j • (refV j.1 - refV 0)) = 0 := by
    rw [hsum Finset.univ, hg]
  have hinv := congrArg (applyRotInv idx.π idx.s) h0
  rw [applyRot_leftInv] at hinv
  rw [hinv]
  ext r; simp [applyRotInv]

private def bccTetra (idx : BccIdx) : Tetra :=
  ⟨bccVerts idx, bccVerts_indep idx⟩

private def bccTriang : Set Tetra := Set.range bccTetra

/-! ### Part 4: Covering ℝ³ -/

private lemma mem_refV_hull {x : P3}
    (h1 : |x 2| ≤ x 1) (h2 : x 1 ≤ x 0) (h3 : x 0 + x 1 ≤ 2) :
    x ∈ convexHull ℝ (Set.range refV) := by
  let w : Fin 4 → ℝ
    | 0 => (2 - x 0 - x 1) / 2
    | 1 => (x 0 - x 1) / 2
    | 2 => (x 1 + x 2) / 2
    | 3 => (x 1 - x 2) / 2
  have hw0 : ∀ i : Fin 4, 0 ≤ w i := by
    intro i
    have habs := abs_le.mp h1
    fin_cases i <;> dsimp [w] <;> linarith
  have hwsum : ∑ i : Fin 4, w i = 1 := by
    rw [Fin.sum_univ_four]
    dsimp [w]; ring
  have hcomb : Finset.univ.centerMass w refV = x := by
    rw [Finset.centerMass_eq_of_sum_1 _ refV hwsum]
    ext r
    simp only [Finset.sum_apply, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]
    fin_cases r <;> simp [w, refV] <;> ring
  rw [← hcomb]
  exact Finset.centerMass_mem_convexHull _ (fun i _ => hw0 i) (by rw [hwsum]; norm_num)
    (fun i _ => Set.mem_range_self i)

private lemma mem_bccTetra_of_ref {idx : BccIdx} {p : P3}
    (hx : applyRotInv idx.π idx.s (p - bccOrigin idx) ∈ convexHull ℝ (Set.range refV)) :
    p ∈ (bccTetra idx).carrier := by
  unfold Tetra.carrier bccTetra
  let L : P3 →ₗ[ℝ] P3 :=
    { toFun := applyRot idx.π idx.s
      map_add' := applyRot_add idx.π idx.s
      map_smul' := fun c v => applyRot_smul idx.π idx.s c v }
  let f : P3 →ᵃ[ℝ] P3 :=
    { toFun := fun v => bccOrigin idx + applyRot idx.π idx.s v
      linear := L
      map_vadd' := fun v w => by
        show bccOrigin idx + applyRot idx.π idx.s (w + v) =
          applyRot idx.π idx.s w + (bccOrigin idx + applyRot idx.π idx.s v)
        rw [applyRot_add]; abel }
  have hp : p = f (applyRotInv idx.π idx.s (p - bccOrigin idx)) := by
    show p = bccOrigin idx + applyRot idx.π idx.s (applyRotInv idx.π idx.s (p - bccOrigin idx))
    rw [applyRot_rightInv, add_sub_cancel]
  rw [hp]
  have himg : Set.range (bccVerts idx) = f '' Set.range refV := by
    ext y; simp [bccVerts, f]
  rw [himg, ← AffineMap.image_convexHull]
  exact Set.mem_image_of_mem f hx

private lemma exists_sort_fin3 (u : Fin 3 → ℝ) :
    ∃ π : Equiv.Perm (Fin 3), u (π.symm 2) ≤ u (π.symm 1) ∧ u (π.symm 1) ≤ u (π.symm 0) := by
  by_cases h01 : u 1 ≤ u 0
  · by_cases h12 : u 2 ≤ u 1
    · exact ⟨1, h12, h01⟩
    · by_cases h02 : u 2 ≤ u 0
      · refine ⟨Equiv.swap 1 2, ?_, ?_⟩
        · have e2 : (Equiv.swap (1 : Fin 3) 2).symm 2 = 1 := by decide
          have e1 : (Equiv.swap (1 : Fin 3) 2).symm 1 = 2 := by decide
          rw [e2, e1]; linarith
        · have e1 : (Equiv.swap (1 : Fin 3) 2).symm 1 = 2 := by decide
          have e0 : (Equiv.swap (1 : Fin 3) 2).symm 0 = 0 := by decide
          rw [e1, e0]; exact h02
      · refine ⟨Equiv.swap 0 1 * Equiv.swap 1 2, ?_, ?_⟩
        · have e2 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).symm 2 = 1 := by decide
          have e1 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).symm 1 = 0 := by decide
          rw [e2, e1]; exact h01
        · have e1 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).symm 1 = 0 := by decide
          have e0 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).symm 0 = 2 := by decide
          rw [e1, e0]; linarith
  · by_cases h02 : u 2 ≤ u 0
    · refine ⟨Equiv.swap 0 1, ?_, ?_⟩
      · have e2 : (Equiv.swap (0 : Fin 3) 1).symm 2 = 2 := by decide
        have e1 : (Equiv.swap (0 : Fin 3) 1).symm 1 = 0 := by decide
        rw [e2, e1]; exact h02
      · have e1 : (Equiv.swap (0 : Fin 3) 1).symm 1 = 0 := by decide
        have e0 : (Equiv.swap (0 : Fin 3) 1).symm 0 = 1 := by decide
        rw [e1, e0]; linarith
    · by_cases h12 : u 2 ≤ u 1
      · refine ⟨Equiv.swap 1 2 * Equiv.swap 0 1, ?_, ?_⟩
        · have e2 : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1).symm 2 = 0 := by decide
          have e1 : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1).symm 1 = 2 := by decide
          rw [e2, e1]; linarith
        · have e1 : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1).symm 1 = 2 := by decide
          have e0 : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1).symm 0 = 1 := by decide
          rw [e1, e0]; exact h12
      · refine ⟨Equiv.swap 0 2, ?_, ?_⟩
        · have e2 : (Equiv.swap (0 : Fin 3) 2).symm 2 = 0 := by decide
          have e1 : (Equiv.swap (0 : Fin 3) 2).symm 1 = 1 := by decide
          rw [e2, e1]; linarith
        · have e1 : (Equiv.swap (0 : Fin 3) 2).symm 1 = 1 := by decide
          have e0 : (Equiv.swap (0 : Fin 3) 2).symm 0 = 2 := by decide
          rw [e1, e0]; linarith

private lemma bcc_covering : (⋃ t ∈ bccTriang, t.carrier) = Set.univ := by
  ext p
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  let a0 : ℤ := ⌊(p 0 + 1) / 2⌋
  let b0 : ℤ := ⌊(p 1 + 1) / 2⌋
  let c0 : ℤ := ⌊(p 2 + 1) / 2⌋
  let m0 : P3
    | 0 => (2 * a0 : ℝ)
    | 1 => (2 * b0 : ℝ)
    | 2 => (2 * c0 : ℝ)
  let q : P3 := p - m0
  have hq_bound : ∀ r : Fin 3, |q r| ≤ 1 := by
    intro r
    have hfl : ∀ t : ℝ, |t - 2 * (⌊(t + 1) / 2⌋ : ℝ)| ≤ 1 := by
      intro t
      have h1 := Int.floor_le ((t + 1) / 2)
      have h2 := Int.lt_floor_add_one ((t + 1) / 2)
      rw [abs_le]
      constructor <;> linarith
    fin_cases r
    · exact hfl (p 0)
    · exact hfl (p 1)
    · exact hfl (p 2)
  obtain ⟨π, hle21, hle10⟩ := exists_sort_fin3 (fun r => |q r|)
  let s : Bool := decide (0 ≤ q (π.symm 1))
  have hs_abs : sgn s * q (π.symm 1) = |q (π.symm 1)| := by
    dsimp [s, sgn]
    by_cases h : 0 ≤ q (π.symm 1)
    · rw [decide_eq_true h, if_pos rfl, one_mul, abs_of_nonneg h]
    · rw [decide_eq_false h, if_neg (by decide), abs_of_neg (lt_of_not_ge h)]; ring
  by_cases hpos0 : 0 ≤ q (π.symm 0)
  · let idx : BccIdx := ⟨a0, b0, c0, π, s⟩
    have hm0eq : bccOrigin idx = m0 := by
      ext r; fin_cases r <;> rfl
    refine ⟨bccTetra idx, ⟨idx, rfl⟩, mem_bccTetra_of_ref ?_⟩
    rw [hm0eq]
    apply mem_refV_hull
    · dsimp [applyRotInv]
      simp only [if_neg (by decide : (2 : Fin 3) ≠ 1), one_mul, if_pos rfl]
      change |q (π.symm 2)| ≤ sgn s * q (π.symm 1)
      rw [hs_abs]; exact hle21
    · dsimp [applyRotInv]
      simp only [if_neg (by decide : (0 : Fin 3) ≠ 1), one_mul, if_pos rfl]
      change sgn s * q (π.symm 1) ≤ q (π.symm 0)
      rw [hs_abs, ← abs_of_nonneg hpos0]; exact hle10
    · dsimp [applyRotInv]
      simp only [if_neg (by decide : (0 : Fin 3) ≠ 1), one_mul, if_pos rfl]
      change q (π.symm 0) + sgn s * q (π.symm 1) ≤ 2
      rw [hs_abs]
      have hb0 := hq_bound (π.symm 0)
      have hb1 := hq_bound (π.symm 1)
      rw [abs_of_nonneg hpos0] at hb0
      linarith
  · let a1 : ℤ := if π.symm 0 = 0 then a0 - 1 else a0
    let b1 : ℤ := if π.symm 0 = 1 then b0 - 1 else b0
    let c1 : ℤ := if π.symm 0 = 2 then c0 - 1 else c0
    let idx : BccIdx := ⟨a1, b1, c1, π, s⟩
    have hdiff : ∀ r : Fin 3, (p - bccOrigin idx) r = q r + (if r = π.symm 0 then 2 else 0) := by
      intro r
      fin_cases r
      · change p 0 - (2 * a1 : ℝ) = (p 0 - (2 * a0 : ℝ)) + (if (0 : Fin 3) = π.symm 0 then 2 else 0)
        dsimp [a1]
        by_cases h : π.symm 0 = 0
        · rw [if_pos h, if_pos h.symm]; push_cast; ring
        · rw [if_neg h, if_neg (Ne.symm h)]; ring
      · change p 1 - (2 * b1 : ℝ) = (p 1 - (2 * b0 : ℝ)) + (if (1 : Fin 3) = π.symm 0 then 2 else 0)
        dsimp [b1]
        by_cases h : π.symm 0 = 1
        · rw [if_pos h, if_pos h.symm]; push_cast; ring
        · rw [if_neg h, if_neg (Ne.symm h)]; ring
      · change p 2 - (2 * c1 : ℝ) = (p 2 - (2 * c0 : ℝ)) + (if (2 : Fin 3) = π.symm 0 then 2 else 0)
        dsimp [c1]
        by_cases h : π.symm 0 = 2
        · rw [if_pos h, if_pos h.symm]; push_cast; ring
        · rw [if_neg h, if_neg (Ne.symm h)]; ring
    refine ⟨bccTetra idx, ⟨idx, rfl⟩, mem_bccTetra_of_ref ?_⟩
    have hq0_neg : q (π.symm 0) < 0 := lt_of_not_ge hpos0
    have hq0_abs : |q (π.symm 0)| = -q (π.symm 0) := abs_of_neg hq0_neg
    have hne10 : π.symm 1 ≠ π.symm 0 := fun h => absurd (π.symm.injective h) (by decide)
    have hne20 : π.symm 2 ≠ π.symm 0 := fun h => absurd (π.symm.injective h) (by decide)
    have hv0 : applyRotInv π s (p - bccOrigin idx) 0 = q (π.symm 0) + 2 := by
      change (if (0 : Fin 3) = 1 then sgn s else 1) * (p - bccOrigin idx) (π.symm 0) = _
      simp only [if_neg (by decide : (0 : Fin 3) ≠ 1), one_mul]
      rw [hdiff (π.symm 0), if_pos rfl]
    have hv1 : applyRotInv π s (p - bccOrigin idx) 1 = |q (π.symm 1)| := by
      change (if (1 : Fin 3) = 1 then sgn s else 1) * (p - bccOrigin idx) (π.symm 1) = _
      simp only [ite_true]
      rw [hdiff (π.symm 1), if_neg hne10, add_zero, hs_abs]
    have hv2 : applyRotInv π s (p - bccOrigin idx) 2 = q (π.symm 2) := by
      change (if (2 : Fin 3) = 1 then sgn s else 1) * (p - bccOrigin idx) (π.symm 2) = _
      simp only [if_neg (by decide : (2 : Fin 3) ≠ 1), one_mul]
      rw [hdiff (π.symm 2), if_neg hne20, add_zero]
    apply mem_refV_hull
    · rw [hv2, hv1]; exact hle21
    · rw [hv1, hv0]
      have hb0 := hq_bound (π.symm 0)
      rw [hq0_abs] at hb0 hle10
      linarith
    · rw [hv0, hv1]
      rw [hq0_abs] at hle10
      linarith

/-! ### Part 5: Delaunay empty-sphere property and face-to-face intersection -/

private def IsBccPoint (w : P3) : Prop :=
  ∃ x y z : ℤ, w 0 = x ∧ w 1 = y ∧ w 2 = z ∧
    ((Even x ∧ Even y ∧ Even z) ∨ (Odd x ∧ Odd y ∧ Odd z))

private lemma isBccPoint_of_applyRot {idx : BccIdx} {v : P3} (hv : IsBccPoint v) :
    IsBccPoint (bccOrigin idx + applyRot idx.π idx.s v) := by
  obtain ⟨x, y, z, hx, hy, hz, hpar⟩ := hv
  let f : Fin 3 → ℤ
    | 0 => x
    | 1 => y
    | 2 => z
  have hf : ∀ r : Fin 3, v r = (f r : ℝ) := by
    intro r; fin_cases r
    · exact hx
    · exact hy
    · exact hz
  let orig : Fin 3 → ℤ
    | 0 => 2 * idx.a
    | 1 => 2 * idx.b
    | 2 => 2 * idx.c
  have horig : ∀ r : Fin 3, bccOrigin idx r = (orig r : ℝ) := by
    intro r; fin_cases r <;> simp [bccOrigin, orig]
  let sg : ℤ := if idx.s then 1 else -1
  have hsg : (sg : ℝ) = sgn idx.s := by
    rcases Bool.eq_false_or_eq_true idx.s with hs | hs <;> simp [sg, sgn, hs]
  let g : Fin 3 → ℤ := fun r => orig r + (if idx.π r = 1 then sg else 1) * f (idx.π r)
  have hg : ∀ r : Fin 3, (bccOrigin idx + applyRot idx.π idx.s v) r = (g r : ℝ) := by
    intro r
    simp only [Pi.add_apply, horig, applyRot, hf, ← hsg, g]
    split_ifs <;> push_cast <;> ring
  refine ⟨g 0, g 1, g 2, hg 0, hg 1, hg 2, ?_⟩
  have horig_ev : ∀ r : Fin 3, Even (orig r) := by
    intro r; fin_cases r <;> exact even_two_mul _
  have hpar_f : (∀ r : Fin 3, Even (f r)) ∨ (∀ r : Fin 3, Odd (f r)) := by
    rcases hpar with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · left; intro r; fin_cases r <;> assumption
    · right; intro r; fin_cases r <;> assumption
  have hsg_odd : Odd sg := by
    rcases Bool.eq_false_or_eq_true idx.s with hs | hs <;> simp [sg, hs]
  rcases hpar_f with hev | hodd
  · left
    have hge : ∀ r : Fin 3, Even (g r) := fun r => (horig_ev r).add ((hev (idx.π r)).mul_left _)
    exact ⟨hge 0, hge 1, hge 2⟩
  · right
    have hgo : ∀ r : Fin 3, Odd (g r) := fun r => by
      dsimp [g]
      have h2 : Odd ((if idx.π r = 1 then sg else 1) * f (idx.π r)) := by
        split_ifs
        · exact hsg_odd.mul (hodd (idx.π r))
        · rw [one_mul]; exact hodd (idx.π r)
      exact (horig_ev r).add_odd h2
    exact ⟨hgo 0, hgo 1, hgo 2⟩

private lemma bccVerts_isBccPoint (idx : BccIdx) (k : Fin 4) :
    IsBccPoint (bccVerts idx k) := by
  apply isBccPoint_of_applyRot
  fin_cases k
  · exact ⟨0, 0, 0, by simp [refV], by simp [refV], by simp [refV], Or.inl ⟨by decide, by decide, by decide⟩⟩
  · exact ⟨2, 0, 0, by simp [refV], by simp [refV], by simp [refV], Or.inl ⟨by decide, by decide, by decide⟩⟩
  · exact ⟨1, 1, 1, by simp [refV], by simp [refV], by simp [refV], Or.inr ⟨by decide, by decide, by decide⟩⟩
  · exact ⟨1, 1, -1, by simp [refV], by simp [refV], by simp [refV], Or.inr ⟨by decide, by decide, by decide⟩⟩

private lemma isBccPoint_applyRotInv {idx : BccIdx} {w : P3} (hw : IsBccPoint w) :
    IsBccPoint (applyRotInv idx.π idx.s (w - bccOrigin idx)) := by
  obtain ⟨x, y, z, hx, hy, hz, hpar⟩ := hw
  let d : Fin 3 → ℤ
    | 0 => x - 2 * idx.a
    | 1 => y - 2 * idx.b
    | 2 => z - 2 * idx.c
  have hd : ∀ r : Fin 3, (w - bccOrigin idx) r = (d r : ℝ) := by
    intro r; fin_cases r
    · simp [d, bccOrigin, hx]
    · simp [d, bccOrigin, hy]
    · simp [d, bccOrigin, hz]
  let sg : ℤ := if idx.s then 1 else -1
  have hsg : (sg : ℝ) = sgn idx.s := by
    rcases Bool.eq_false_or_eq_true idx.s with hs | hs <;> simp [sg, sgn, hs]
  let g : Fin 3 → ℤ := fun r => (if r = 1 then sg else 1) * d (idx.π.symm r)
  have hg : ∀ r : Fin 3, applyRotInv idx.π idx.s (w - bccOrigin idx) r = (g r : ℝ) := by
    intro r
    simp only [applyRotInv, hd, ← hsg, g]
    split_ifs <;> push_cast <;> ring
  refine ⟨g 0, g 1, g 2, hg 0, hg 1, hg 2, ?_⟩
  have hpar_d : (∀ r : Fin 3, Even (d r)) ∨ (∀ r : Fin 3, Odd (d r)) := by
    rcases hpar with ⟨⟨a', ha'⟩, ⟨b', hb'⟩, ⟨c', hc'⟩⟩ | ⟨⟨a', ha'⟩, ⟨b', hb'⟩, ⟨c', hc'⟩⟩
    · left; intro r
      fin_cases r
      · exact ⟨a' - idx.a, by dsimp [d]; omega⟩
      · exact ⟨b' - idx.b, by dsimp [d]; omega⟩
      · exact ⟨c' - idx.c, by dsimp [d]; omega⟩
    · right; intro r
      fin_cases r
      · exact ⟨a' - idx.a, by dsimp [d]; omega⟩
      · exact ⟨b' - idx.b, by dsimp [d]; omega⟩
      · exact ⟨c' - idx.c, by dsimp [d]; omega⟩
  have hsg_odd : Odd sg := by
    rcases Bool.eq_false_or_eq_true idx.s with hs | hs <;> simp [sg, hs]
  rcases hpar_d with hev | hodd
  · left
    have hge : ∀ r : Fin 3, Even (g r) := fun r => (hev (idx.π.symm r)).mul_left _
    exact ⟨hge 0, hge 1, hge 2⟩
  · right
    have hgo : ∀ r : Fin 3, Odd (g r) := fun r => by
      dsimp [g]; split_ifs
      · exact hsg_odd.mul (hodd (idx.π.symm r))
      · rw [one_mul]; exact hodd (idx.π.symm r)
    exact ⟨hgo 0, hgo 1, hgo 2⟩

private noncomputable def refCenter : P3
  | 0 => 1
  | 1 => (1 : ℝ) / 2
  | 2 => 0

private lemma int_sq_ge_one {t : ℤ} (ht : t ≠ 0) : 1 ≤ t ^ 2 := by
  rcases lt_or_gt_of_ne ht with h | h <;> nlinarith

private lemma ref_empty_sphere {w : P3} (hw : IsBccPoint w) :
    (5 : ℝ) / 4 ≤ dot (w - refCenter) (w - refCenter) ∧
      (dot (w - refCenter) (w - refCenter) = 5 / 4 ↔ w ∈ Set.range refV) := by
  obtain ⟨x, y, z, hx, hy, hz, hpar⟩ := hw
  have hval : 4 * dot (w - refCenter) (w - refCenter) =
      ((4 * (x - 1) ^ 2 + (2 * y - 1) ^ 2 + 4 * z ^ 2 : ℤ) : ℝ) := by
    unfold dot
    rw [Fin.sum_univ_three]
    simp only [Pi.sub_apply, hx, hy, hz, refCenter]
    push_cast
    ring
  have hint : 5 ≤ 4 * (x - 1) ^ 2 + (2 * y - 1) ^ 2 + 4 * z ^ 2 ∧
      (4 * (x - 1) ^ 2 + (2 * y - 1) ^ 2 + 4 * z ^ 2 = 5 ↔
        (x = 0 ∧ y = 0 ∧ z = 0) ∨ (x = 2 ∧ y = 0 ∧ z = 0) ∨
        (x = 1 ∧ y = 1 ∧ z = 1) ∨ (x = 1 ∧ y = 1 ∧ z = -1)) := by
    rcases hpar with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ | ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
    · have ha' : x = 2 * a := by omega
      have hb' : y = 2 * b := by omega
      have hc' : z = 2 * c := by omega
      subst ha'; subst hb'; subst hc'
      have h1 : 1 ≤ (2 * a - 1) ^ 2 := int_sq_ge_one (by omega)
      have h2 : 1 ≤ (4 * b - 1) ^ 2 := int_sq_ge_one (by omega)
      have h3 : 0 ≤ (2 * c) ^ 2 := sq_nonneg _
      constructor
      · nlinarith
      · constructor
        · intro heq
          have hc0 : c = 0 := by nlinarith
          have hb0 : b = 0 := by
            have : (4 * b - 1) ^ 2 = 1 := by nlinarith
            rcases sq_eq_one_iff.mp this with h | h <;> omega
          have ha0 : a = 0 ∨ a = 1 := by
            have : (2 * a - 1) ^ 2 = 1 := by nlinarith
            rcases sq_eq_one_iff.mp this with h | h <;> omega
          rcases ha0 with rfl | rfl
          · left; omega
          · right; left; omega
        · rintro (⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩)
          · have : a = 0 := by omega
            have : b = 0 := by omega
            have : c = 0 := by omega
            subst_vars; norm_num
          · have : a = 1 := by omega
            have : b = 0 := by omega
            have : c = 0 := by omega
            subst_vars; norm_num
          · omega
          · omega
    · subst ha; subst hb; subst hc
      have h1 : 0 ≤ (2 * a) ^ 2 := sq_nonneg _
      have h2 : 1 ≤ (4 * b + 1) ^ 2 := int_sq_ge_one (by omega)
      have h3 : 1 ≤ (2 * c + 1) ^ 2 := int_sq_ge_one (by omega)
      constructor
      · nlinarith
      · constructor
        · intro heq
          have ha0 : a = 0 := by nlinarith
          have hb0 : b = 0 := by
            have : (4 * b + 1) ^ 2 = 1 := by nlinarith
            rcases sq_eq_one_iff.mp this with h | h <;> omega
          have hc0 : c = 0 ∨ c = -1 := by
            have : (2 * c + 1) ^ 2 = 1 := by nlinarith
            rcases sq_eq_one_iff.mp this with h | h <;> omega
          rcases hc0 with rfl | rfl
          · right; right; left; omega
          · right; right; right; omega
        · rintro (⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩)
          · omega
          · omega
          · have : a = 0 := by omega
            have : b = 0 := by omega
            have : c = 0 := by omega
            subst_vars; norm_num
          · have : a = 0 := by omega
            have : b = 0 := by omega
            have : c = -1 := by omega
            subst_vars; norm_num
  constructor
  · have h5 : (5 : ℝ) ≤ ((4 * (x - 1) ^ 2 + (2 * y - 1) ^ 2 + 4 * z ^ 2 : ℤ) : ℝ) := by
      exact_mod_cast hint.1
    linarith
  · constructor
    · intro heq
      have h5 : (4 * (x - 1) ^ 2 + (2 * y - 1) ^ 2 + 4 * z ^ 2 : ℤ) = 5 := by
        have : ((4 * (x - 1) ^ 2 + (2 * y - 1) ^ 2 + 4 * z ^ 2 : ℤ) : ℝ) = 5 := by linarith
        exact_mod_cast this
      rcases hint.2.mp h5 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨0, ?_⟩; ext r; fin_cases r <;> simp [refV, hx, hy, hz]
      · refine ⟨1, ?_⟩; ext r; fin_cases r <;> simp [refV, hx, hy, hz]
      · refine ⟨2, ?_⟩; ext r; fin_cases r <;> simp [refV, hx, hy, hz]
      · refine ⟨3, ?_⟩; ext r; fin_cases r <;> simp [refV, hx, hy, hz]
    · rintro ⟨k, rfl⟩
      fin_cases k <;> {
        unfold dot
        rw [Fin.sum_univ_three]
        simp [refCenter, refV]
        norm_num
      }

private noncomputable def bccCenter (idx : BccIdx) : P3 :=
  bccOrigin idx + applyRot idx.π idx.s refCenter

private lemma bcc_empty_sphere (idx : BccIdx) {w : P3} (hw : IsBccPoint w) :
    (5 : ℝ) / 4 ≤ dot (w - bccCenter idx) (w - bccCenter idx) ∧
      (dot (w - bccCenter idx) (w - bccCenter idx) = 5 / 4 ↔ w ∈ Set.range (bccVerts idx)) := by
  let u := applyRotInv idx.π idx.s (w - bccOrigin idx)
  have hu_bcc : IsBccPoint u := isBccPoint_applyRotInv hw
  have hsub : w - bccCenter idx = applyRot idx.π idx.s (u - refCenter) := by
    dsimp [bccCenter, u]
    rw [applyRot_sub, applyRot_rightInv]
    abel
  rw [hsub, dot_applyRot]
  have hmem : u ∈ Set.range refV ↔ w ∈ Set.range (bccVerts idx) := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      dsimp [bccVerts]
      rw [hk]
      dsimp [u]
      rw [applyRot_rightInv, add_sub_cancel]
    · rintro ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      dsimp [u, bccVerts]
      rw [add_sub_cancel_left, applyRot_leftInv]
  rw [← hmem]
  exact ref_empty_sphere hu_bcc

private noncomputable def liftAff (idx : BccIdx) (p : P3) : ℝ :=
  2 * dot p (bccCenter idx) - dot (bccCenter idx) (bccCenter idx) + 5 / 4

private lemma liftAff_def (idx : BccIdx) (w : P3) :
    dot w w - liftAff idx w = dot (w - bccCenter idx) (w - bccCenter idx) - 5 / 4 := by
  unfold liftAff dot
  simp only [Fin.sum_univ_three, Pi.sub_apply]
  ring

private lemma liftAff_sum (idx : BccIdx) {ι : Type*} (S : Finset ι) (w : ι → ℝ) (v : ι → P3)
    (hsum : ∑ i ∈ S, w i = 1) :
    liftAff idx (∑ i ∈ S, w i • v i) = ∑ i ∈ S, w i * liftAff idx (v i) := by
  unfold liftAff dot
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  have h0 : ∑ i ∈ S, w i * (v i 0 * bccCenter idx 0) =
      (∑ i ∈ S, w i * v i 0) * bccCenter idx 0 := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
  have h1 : ∑ i ∈ S, w i * (v i 1 * bccCenter idx 1) =
      (∑ i ∈ S, w i * v i 1) * bccCenter idx 1 := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i ∈ S, w i * (v i 2 * bccCenter idx 2) =
      (∑ i ∈ S, w i * v i 2) * bccCenter idx 2 := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
  have hlin : ∑ i ∈ S, w i * (2 * (v i 0 * bccCenter idx 0 + v i 1 * bccCenter idx 1 + v i 2 * bccCenter idx 2) -
      (bccCenter idx 0 * bccCenter idx 0 + bccCenter idx 1 * bccCenter idx 1 + bccCenter idx 2 * bccCenter idx 2) + 5 / 4) =
      2 * ((∑ i ∈ S, w i * v i 0) * bccCenter idx 0 + (∑ i ∈ S, w i * v i 1) * bccCenter idx 1 +
        (∑ i ∈ S, w i * v i 2) * bccCenter idx 2) +
      (∑ i ∈ S, w i) * (-(bccCenter idx 0 * bccCenter idx 0 + bccCenter idx 1 * bccCenter idx 1 +
        bccCenter idx 2 * bccCenter idx 2) + 5 / 4) := by
    rw [← h0, ← h1, ← h2, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hlin, hsum, one_mul]
  ring

private lemma bcc_face_to_face :
    ∀ t ∈ bccTriang, ∀ s ∈ bccTriang,
      t.carrier ∩ s.carrier = convexHull ℝ (Set.range t.v ∩ Set.range s.v) := by
  rintro _ ⟨idx₁, rfl⟩ _ ⟨idx₂, rfl⟩
  apply Set.Subset.antisymm
  · intro p ⟨hp₁, hp₂⟩
    dsimp [Tetra.carrier, bccTetra] at hp₁ hp₂ ⊢
    rw [convexHull_range_eq_exists_affineCombination] at hp₁ hp₂
    obtain ⟨S₁, α, hα0, hα1, hpα⟩ := hp₁
    obtain ⟨S₂, β, hβ0, hβ1, hpβ⟩ := hp₂
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hα1 (0 : P3)] at hpα
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hβ1 (0 : P3)] at hpβ
    simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero] at hpα hpβ
    have hle12 : liftAff idx₂ p ≤ liftAff idx₁ p := by
      rw [← hpα, liftAff_sum idx₂ S₁ α _ hα1, liftAff_sum idx₁ S₁ α _ hα1]
      refine Finset.sum_le_sum fun i hi => ?_
      apply mul_le_mul_of_nonneg_left _ (hα0 i hi)
      have h1 := (bcc_empty_sphere idx₁ (bccVerts_isBccPoint idx₁ i)).2.mpr ⟨i, rfl⟩
      have h2 := (bcc_empty_sphere idx₂ (bccVerts_isBccPoint idx₁ i)).1
      have hd1 := liftAff_def idx₁ (bccVerts idx₁ i)
      have hd2 := liftAff_def idx₂ (bccVerts idx₁ i)
      linarith
    have hle21 : liftAff idx₁ p ≤ liftAff idx₂ p := by
      rw [← hpβ, liftAff_sum idx₁ S₂ β _ hβ1, liftAff_sum idx₂ S₂ β _ hβ1]
      refine Finset.sum_le_sum fun i hi => ?_
      apply mul_le_mul_of_nonneg_left _ (hβ0 i hi)
      have h1 := (bcc_empty_sphere idx₂ (bccVerts_isBccPoint idx₂ i)).2.mpr ⟨i, rfl⟩
      have h2 := (bcc_empty_sphere idx₁ (bccVerts_isBccPoint idx₂ i)).1
      have hd1 := liftAff_def idx₂ (bccVerts idx₂ i)
      have hd2 := liftAff_def idx₁ (bccVerts idx₂ i)
      linarith
    have heq_aff : liftAff idx₁ p = liftAff idx₂ p := le_antisymm hle21 hle12
    have hsum_zero : ∑ i ∈ S₁, α i * (liftAff idx₁ (bccVerts idx₁ i) - liftAff idx₂ (bccVerts idx₁ i)) = 0 := by
      have h1 : ∑ i ∈ S₁, α i * liftAff idx₁ (bccVerts idx₁ i) = liftAff idx₁ p := by
        rw [← hpα, liftAff_sum idx₁ S₁ α _ hα1]
      have h2 : ∑ i ∈ S₁, α i * liftAff idx₂ (bccVerts idx₁ i) = liftAff idx₂ p := by
        rw [← hpα, liftAff_sum idx₂ S₁ α _ hα1]
      have h3 : ∑ i ∈ S₁, α i * (liftAff idx₁ (bccVerts idx₁ i) - liftAff idx₂ (bccVerts idx₁ i)) =
          (∑ i ∈ S₁, α i * liftAff idx₁ (bccVerts idx₁ i)) -
            ∑ i ∈ S₁, α i * liftAff idx₂ (bccVerts idx₁ i) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h3, h1, h2, heq_aff, sub_self]
    have hterm_nonneg : ∀ i ∈ S₁,
        0 ≤ α i * (liftAff idx₁ (bccVerts idx₁ i) - liftAff idx₂ (bccVerts idx₁ i)) := by
      intro i hi
      apply mul_nonneg (hα0 i hi)
      have h1 := (bcc_empty_sphere idx₁ (bccVerts_isBccPoint idx₁ i)).2.mpr ⟨i, rfl⟩
      have h2 := (bcc_empty_sphere idx₂ (bccVerts_isBccPoint idx₁ i)).1
      have hd1 := liftAff_def idx₁ (bccVerts idx₁ i)
      have hd2 := liftAff_def idx₂ (bccVerts idx₁ i)
      linarith
    have hzero_each := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero
    let S₁' := S₁.filter (fun i => α i ≠ 0)
    have hsum_S1' : ∑ i ∈ S₁', α i = 1 := by
      rw [← hα1]
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro i hi hnot
      rw [Finset.mem_filter] at hnot
      push Not at hnot
      exact hnot hi
    have hp_S1' : S₁'.centerMass α (bccVerts idx₁) = p := by
      rw [Finset.centerMass_eq_of_sum_1 S₁' (bccVerts idx₁) hsum_S1', ← hpα]
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro i hi hnot
      rw [Finset.mem_filter] at hnot
      push Not at hnot
      rw [hnot hi, zero_smul]
    rw [← hp_S1']
    apply Finset.centerMass_mem_convexHull _ (fun i hi => hα0 i (Finset.mem_of_mem_filter i hi))
      (by rw [hsum_S1']; norm_num)
    intro i hi
    rw [Finset.mem_filter] at hi
    refine ⟨⟨i, rfl⟩, ?_⟩
    have hz := hzero_each i hi.1
    have hdiff0 : liftAff idx₁ (bccVerts idx₁ i) - liftAff idx₂ (bccVerts idx₁ i) = 0 :=
      (mul_eq_zero.mp hz).resolve_left hi.2
    have h1 := (bcc_empty_sphere idx₁ (bccVerts_isBccPoint idx₁ i)).2.mpr ⟨i, rfl⟩
    have hd1 := liftAff_def idx₁ (bccVerts idx₁ i)
    have hd2 := liftAff_def idx₂ (bccVerts idx₁ i)
    exact (bcc_empty_sphere idx₂ (bccVerts_isBccPoint idx₁ i)).2.mp (by linarith)
  · intro p hp
    exact ⟨convexHull_mono Set.inter_subset_left hp, convexHull_mono Set.inter_subset_right hp⟩

/-! ### Part 6: Local finiteness -/

private lemma bcc_locally_finite (r : ℝ) :
    {t ∈ bccTriang | (t.carrier ∩ Metric.closedBall (0 : P3) r).Nonempty}.Finite := by
  let M : ℤ := ⌈max r 0 + 2⌉
  let box : Finset BccIdx :=
    ((Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M) ×ˢ
      (Finset.univ : Finset (Equiv.Perm (Fin 3))) ×ˢ (Finset.univ : Finset Bool)).image
      (fun x => ⟨x.1.1, x.1.2.1, x.1.2.2, x.2.1, x.2.2⟩)
  refine Set.Finite.subset (Set.Finite.image bccTetra box.finite_toSet) ?_
  rintro _ ⟨⟨idx, rfl⟩, ⟨p, hp_car, hp_ball⟩⟩
  refine ⟨idx, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hp_ball
  have hp_coord : ∀ c : Fin 3, |p c| ≤ max r 0 := fun c => by
    have h1 : ‖p c‖ ≤ ‖p‖ := norm_le_pi_norm p c
    rw [Real.norm_eq_abs] at h1
    exact le_trans (le_trans h1 hp_ball) (le_max_left r 0)
  have horig_coord : ∀ c : Fin 3, |bccOrigin idx c| ≤ max r 0 + 2 := by
    intro c
    have hbound : p ∈ {x : P3 | |x c - bccOrigin idx c| ≤ 2} := by
      have hconv : Convex ℝ {x : P3 | |x c - bccOrigin idx c| ≤ 2} := by
        intro x hx y hy a b ha hb hab
        simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
        have hrew : a * x c + b * y c - bccOrigin idx c =
            a * (x c - bccOrigin idx c) + b * (y c - bccOrigin idx c) := by
          have : bccOrigin idx c = (a + b) * bccOrigin idx c := by rw [hab, one_mul]
          linarith
        rw [hrew]
        calc |a * (x c - bccOrigin idx c) + b * (y c - bccOrigin idx c)|
            ≤ |a * (x c - bccOrigin idx c)| + |b * (y c - bccOrigin idx c)| := abs_add_le _ _
          _ = a * |x c - bccOrigin idx c| + b * |y c - bccOrigin idx c| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * 2 + b * 2 := by nlinarith
          _ = 2 := by linarith
      refine (convexHull_min ?_ hconv) hp_car
      rintro _ ⟨k, rfl⟩
      simp only [Set.mem_setOf_eq, bccTetra, bccVerts, Pi.add_apply, add_sub_cancel_left]
      dsimp [applyRot]
      rw [abs_mul]
      have hs : |if idx.π c = 1 then sgn idx.s else 1| = 1 := by
        split_ifs
        · exact sgn_abs idx.s
        · norm_num
      rw [hs, one_mul]
      generalize idx.π c = j
      fin_cases k <;> fin_cases j <;> simp [refV] <;> norm_num
    simp only [Set.mem_setOf_eq] at hbound
    have hc := hp_coord c
    rw [abs_le] at hbound hc ⊢
    constructor <;> linarith
  have ha : -M ≤ idx.a ∧ idx.a ≤ M := by
    have h0 := horig_coord 0
    dsimp [bccOrigin] at h0
    have hM : max r 0 + 2 ≤ (M : ℝ) := Int.le_ceil _
    rw [abs_le] at h0
    have h1 : (-M : ℝ) ≤ idx.a := by linarith
    have h2 : (idx.a : ℝ) ≤ M := by linarith
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hb : -M ≤ idx.b ∧ idx.b ≤ M := by
    have h1 := horig_coord 1
    dsimp [bccOrigin] at h1
    have hM : max r 0 + 2 ≤ (M : ℝ) := Int.le_ceil _
    rw [abs_le] at h1
    have h1' : (-M : ℝ) ≤ idx.b := by linarith
    have h2' : (idx.b : ℝ) ≤ M := by linarith
    exact ⟨by exact_mod_cast h1', by exact_mod_cast h2'⟩
  have hc : -M ≤ idx.c ∧ idx.c ≤ M := by
    have h2 := horig_coord 2
    dsimp [bccOrigin] at h2
    have hM : max r 0 + 2 ≤ (M : ℝ) := Int.le_ceil _
    rw [abs_le] at h2
    have h1' : (-M : ℝ) ≤ idx.c := by linarith
    have h2' : (idx.c : ℝ) ≤ M := by linarith
    exact ⟨by exact_mod_cast h1', by exact_mod_cast h2'⟩
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨((idx.a, idx.b, idx.c), (idx.π, idx.s)), ?_, rfl⟩
  simp [Finset.mem_product, Finset.mem_Icc, ha, hb, hc]

theorem disproof :
    ¬ (∀ T : Set Tetra, IsTriangulation T →
        ∃ t ∈ T, ∃ i : Fin 4, solidAngle t.v i ≤ quarterOctMin) := by
  intro hmain
  have htri : IsTriangulation bccTriang := ⟨bcc_covering, bcc_face_to_face, bcc_locally_finite⟩
  obtain ⟨_, ⟨idx, rfl⟩, i, hle⟩ := hmain bccTriang htri
  have hlt : quarterOctMin < solidAngle (bccTetra idx).v i := by
    change quarterOctMin < solidAngle (bccVerts idx) i
    rw [bccVerts_solidAngle]
    exact quarterOctMin_lt_refV i
  linarith

end OMA.S_mo_161481_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_161481.main) := OMA.S_mo_161481_Proof.disproof
