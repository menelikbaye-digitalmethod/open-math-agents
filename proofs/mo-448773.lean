import OMAStatements.S_mo_448773

namespace MO448773Proof

noncomputable section

open OMA.S_mo_448773 MeasureTheory Set Metric Filter
open scoped Topology NNReal

abbrev Vec6 := Fin 6 → ℝ

def mDiag : Axis → ℝ := ![1, (1 : ℝ) / 2, (1 : ℝ) / 5, (1 : ℝ) / 20]

def M0 : Mat := Matrix.diagonal mDiag

def force0 : Axis → ℝ := ![1, (1 : ℝ) / 4, -((1 : ℝ) / 20), 0]

def arm0 : Axis → ℝ := ![0, -((1 : ℝ) / 5), (2 : ℝ) / 5, 1]

def T0 : Mat := Matrix.vecMulVec force0 arm0 - Matrix.vecMulVec arm0 force0

def Tvec : Vec6 := ![-(1 / 5 : ℝ), 2 / 5, 1, 9 / 100, 1 / 4, -(1 / 20)]

lemma mDiag_pos (i : Axis) : 0 < mDiag i := by
  fin_cases i <;> norm_num [mDiag]

lemma mDiag_add_pos (i j : Axis) : 0 < mDiag i + mDiag j :=
  add_pos (mDiag_pos i) (mDiag_pos j)

lemma M0_posDef : M0.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [M0, Matrix.isHermitian_diagonal_iff]
    intro i; simp [IsSelfAdjoint]
  · intro x hx
    have hne : ∃ i : Axis, x i ≠ 0 := Function.ne_iff.mp hx
    rcases hne with ⟨i0, hi0⟩
    have hsum : star x ⬝ᵥ Matrix.mulVec M0 x = ∑ i : Axis, mDiag i * (x i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal, M0, star_trivial]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum]
    refine Finset.sum_pos' (fun i _ => mul_nonneg (mDiag_pos i).le (sq_nonneg _)) ?_
    exact ⟨i0, Finset.mem_univ i0, mul_pos (mDiag_pos i0) (sq_pos_of_ne_zero hi0)⟩

def skewOfL (v : Vec6) : Mat :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 1 => v 0
    | 0, 2 => v 1
    | 0, 3 => v 2
    | 1, 2 => v 3
    | 1, 3 => v 4
    | 2, 3 => v 5
    | 1, 0 => -v 0
    | 2, 0 => -v 1
    | 3, 0 => -v 2
    | 2, 1 => -v 3
    | 3, 1 => -v 4
    | 3, 2 => -v 5
    | _, _ => 0

def lOfMat (L : Mat) : Vec6 := ![L 0 1, L 0 2, L 0 3, L 1 2, L 1 3, L 2 3]

def omegaOfL (v : Vec6) : Mat :=
  Matrix.of fun i j => skewOfL v i j / (mDiag i + mDiag j)

lemma skew_skewOfL (v : Vec6) : Skew (skewOfL v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewOfL]

lemma skew_omegaOfL (v : Vec6) : Skew (omegaOfL v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [omegaOfL, skewOfL, mDiag] <;> ring

lemma momentum_M0_apply (Ω : Mat) (i j : Axis) :
    momentum M0 Ω i j = (mDiag i + mDiag j) * Ω i j := by
  simp only [momentum, M0, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

lemma momentum_omegaOfL (v : Vec6) : momentum M0 (omegaOfL v) = skewOfL v := by
  ext i j
  rw [momentum_M0_apply]
  simp only [omegaOfL, Matrix.of_apply]
  exact mul_div_cancel₀ _ (ne_of_gt (mDiag_add_pos i j))

lemma skewOfL_lOfMat {L : Mat} (hL : Skew L) : skewOfL (lOfMat L) = L := by
  have hskew : ∀ i j : Axis, L j i = -L i j := fun i j => by
    have := congr_fun (congr_fun hL i) j
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
  have hdiag : ∀ i : Axis, L i i = 0 := fun i => by linarith [hskew i i]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewOfL, lOfMat]
  all_goals first | exact (hdiag _).symm | (rw [hskew]; ring)

lemma skew_momentum {Ω : Mat} (hΩ : Skew Ω) : Skew (momentum M0 Ω) := by
  have hskew : ∀ i j : Axis, Ω j i = -Ω i j := fun i j => by
    have := congr_fun (congr_fun hΩ i) j
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, momentum_M0_apply, hskew i j]
  ring

lemma omegaOfL_lOfMat_momentum {Ω : Mat} (hΩ : Skew Ω) :
    omegaOfL (lOfMat (momentum M0 Ω)) = Ω := by
  ext i j
  simp only [omegaOfL, Matrix.of_apply, skewOfL_lOfMat (skew_momentum hΩ), momentum_M0_apply]
  exact mul_div_cancel_left₀ _ (ne_of_gt (mDiag_add_pos i j))

lemma skewOfL_zero : skewOfL 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [skewOfL]

lemma omegaOfL_zero : omegaOfL 0 = 0 := by
  ext i j; simp [omegaOfL, skewOfL_zero]

lemma skewOfL_neg (v : Vec6) : skewOfL (-v) = -skewOfL v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [skewOfL]

lemma omegaOfL_neg (v : Vec6) : omegaOfL (-v) = -omegaOfL v := by
  ext i j; simp [omegaOfL, skewOfL_neg, neg_div]

lemma skewOfL_smul (c : ℝ) (v : Vec6) : skewOfL (c • v) = c • skewOfL v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [skewOfL]

lemma omegaOfL_smul (c : ℝ) (v : Vec6) : omegaOfL (c • v) = c • omegaOfL v := by
  ext i j; simp [omegaOfL, skewOfL_smul, mul_div_assoc]

lemma skewOfL_add (a b : Vec6) : skewOfL (a + b) = skewOfL a + skewOfL b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [skewOfL] <;> ring

lemma skewOfL_Tvec : skewOfL Tvec = T0 := by
  ext i j
  simp only [skewOfL, Tvec, T0, Matrix.sub_apply, Matrix.vecMulVec_apply, force0, arm0, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val] <;>
    norm_num

def B_bilin (a b : Vec6) : Vec6 :=
  ![(-(275 : ℝ) / 462) * a 1 * b 3 + (-(400 : ℝ) / 462) * a 2 * b 4,
    ((352 : ℝ) / 462) * a 0 * b 3 + (-(1408 : ℝ) / 462) * a 2 * b 5,
    ((532 : ℝ) / 462) * a 0 * b 4 + ((1463 : ℝ) / 462) * a 1 * b 5,
    (-(77 : ℝ) / 462) * a 0 * b 1 + (-(1008 : ℝ) / 462) * a 4 * b 5,
    (-(132 : ℝ) / 462) * a 0 * b 2 + ((1188 : ℝ) / 462) * a 3 * b 5,
    (-(55 : ℝ) / 462) * a 1 * b 2 + (-(180 : ℝ) / 462) * a 3 * b 4]

def F_euler (x : Vec6) : Vec6 := B_bilin x x

def B_sym (a b : Vec6) : Vec6 := B_bilin a b + B_bilin b a

lemma commutator_omegaOfL (v : Vec6) :
    -(omegaOfL v * momentum M0 (omegaOfL v) - momentum M0 (omegaOfL v) * omegaOfL v) =
      skewOfL (F_euler v) := by
  rw [momentum_omegaOfL]
  ext i j
  simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four,
    omegaOfL, skewOfL, mDiag, F_euler, B_bilin, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val] <;>
    norm_num <;> ring

lemma dot_F_euler_eq_zero (v : Vec6) : ∑ h : Fin 6, v h * F_euler v h = 0 := by
  simp [Fin.sum_univ_six, F_euler, B_bilin]
  ring

lemma F_euler_add (x e : Vec6) : F_euler (x + e) - F_euler x = B_sym x e + F_euler e := by
  ext h; fin_cases h <;> simp [F_euler, B_sym, B_bilin] <;> ring

lemma F_euler_sub (x y : Vec6) :
    F_euler x - F_euler y = B_sym ((1 / 2 : ℝ) • (x + y)) (x - y) := by
  ext h; fin_cases h <;> simp [F_euler, B_sym, B_bilin] <;> ring

lemma B_sym_add_right (a b c : Vec6) : B_sym a (b + c) = B_sym a b + B_sym a c := by
  ext h; fin_cases h <;> simp [B_sym, B_bilin] <;> ring

lemma B_sym_sub_right (a b c : Vec6) : B_sym a (b - c) = B_sym a b - B_sym a c := by
  ext h; fin_cases h <;> simp [B_sym, B_bilin] <;> ring

lemma B_sym_add_left (a b c : Vec6) : B_sym (a + b) c = B_sym a c + B_sym b c := by
  ext h; fin_cases h <;> simp [B_sym, B_bilin] <;> ring

lemma B_sym_smul_left (s : ℝ) (a b : Vec6) : B_sym (s • a) b = s • B_sym a b := by
  ext h; fin_cases h <;> simp [B_sym, B_bilin] <;> ring

lemma B_sym_smul_right (s : ℝ) (a b : Vec6) : B_sym a (s • b) = s • B_sym a b := by
  ext h; fin_cases h <;> simp [B_sym, B_bilin] <;> ring

lemma B_bilin_add_left (a b c : Vec6) : B_bilin (a + b) c = B_bilin a c + B_bilin b c := by
  ext h; fin_cases h <;> simp [B_bilin] <;> ring

lemma B_bilin_add_right (a b c : Vec6) : B_bilin a (b + c) = B_bilin a b + B_bilin a c := by
  ext h; fin_cases h <;> simp [B_bilin] <;> ring

lemma B_bilin_smul_left (s : ℝ) (a b : Vec6) : B_bilin (s • a) b = s • B_bilin a b := by
  ext h; fin_cases h <;> simp [B_bilin] <;> ring

lemma B_bilin_smul_right (s : ℝ) (a b : Vec6) : B_bilin a (s • b) = s • B_bilin a b := by
  ext h; fin_cases h <;> simp [B_bilin] <;> ring

lemma norm_B_bilin_le (a b : Vec6) : ‖B_bilin a b‖ ≤ (9 / 2 : ℝ) * ‖a‖ * ‖b‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro h
  have ha : ∀ i : Fin 6, |a i| ≤ ‖a‖ := fun i => by simpa [Real.norm_eq_abs] using norm_le_pi_norm a i
  have hb : ∀ i : Fin 6, |b i| ≤ ‖b‖ := fun i => by simpa [Real.norm_eq_abs] using norm_le_pi_norm b i
  have hprod : ∀ i j : Fin 6, |a i| * |b j| ≤ ‖a‖ * ‖b‖ :=
    fun i j => mul_le_mul (ha i) (hb j) (abs_nonneg _) (norm_nonneg _)
  have hab_nn : 0 ≤ ‖a‖ * ‖b‖ := mul_nonneg (norm_nonneg a) (norm_nonneg b)
  fin_cases h <;> simp only [B_bilin, Real.norm_eq_abs]
  · calc |(-(275 : ℝ) / 462) * a 1 * b 3 + (-(400 : ℝ) / 462) * a 2 * b 4|
        ≤ (275 / 462) * (|a 1| * |b 3|) + (400 / 462) * (|a 2| * |b 4|) := by
          refine (abs_add_le _ _).trans ?_
          simp only [abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 275),
            abs_of_pos (by norm_num : (0 : ℝ) < 400), abs_of_pos (by norm_num : (0 : ℝ) < 462),
            mul_assoc]
          exact le_rfl
      _ ≤ (275 / 462) * (‖a‖ * ‖b‖) + (400 / 462) * (‖a‖ * ‖b‖) :=
          add_le_add (mul_le_mul_of_nonneg_left (hprod 1 3) (by norm_num))
            (mul_le_mul_of_nonneg_left (hprod 2 4) (by norm_num))
      _ ≤ (9 / 2) * ‖a‖ * ‖b‖ := by nlinarith
  · calc |((352 : ℝ) / 462) * a 0 * b 3 + (-(1408 : ℝ) / 462) * a 2 * b 5|
        ≤ (352 / 462) * (|a 0| * |b 3|) + (1408 / 462) * (|a 2| * |b 5|) := by
          refine (abs_add_le _ _).trans ?_
          simp only [abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 352),
            abs_of_pos (by norm_num : (0 : ℝ) < 1408), abs_of_pos (by norm_num : (0 : ℝ) < 462),
            mul_assoc]
          exact le_rfl
      _ ≤ (352 / 462) * (‖a‖ * ‖b‖) + (1408 / 462) * (‖a‖ * ‖b‖) :=
          add_le_add (mul_le_mul_of_nonneg_left (hprod 0 3) (by norm_num))
            (mul_le_mul_of_nonneg_left (hprod 2 5) (by norm_num))
      _ ≤ (9 / 2) * ‖a‖ * ‖b‖ := by nlinarith
  · calc |((532 : ℝ) / 462) * a 0 * b 4 + ((1463 : ℝ) / 462) * a 1 * b 5|
        ≤ (532 / 462) * (|a 0| * |b 4|) + (1463 / 462) * (|a 1| * |b 5|) := by
          refine (abs_add_le _ _).trans ?_
          simp only [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 532),
            abs_of_pos (by norm_num : (0 : ℝ) < 1463), abs_of_pos (by norm_num : (0 : ℝ) < 462),
            mul_assoc]
          exact le_rfl
      _ ≤ (532 / 462) * (‖a‖ * ‖b‖) + (1463 / 462) * (‖a‖ * ‖b‖) :=
          add_le_add (mul_le_mul_of_nonneg_left (hprod 0 4) (by norm_num))
            (mul_le_mul_of_nonneg_left (hprod 1 5) (by norm_num))
      _ ≤ (9 / 2) * ‖a‖ * ‖b‖ := by nlinarith
  · calc |(-(77 : ℝ) / 462) * a 0 * b 1 + (-(1008 : ℝ) / 462) * a 4 * b 5|
        ≤ (77 / 462) * (|a 0| * |b 1|) + (1008 / 462) * (|a 4| * |b 5|) := by
          refine (abs_add_le _ _).trans ?_
          simp only [abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 77),
            abs_of_pos (by norm_num : (0 : ℝ) < 1008), abs_of_pos (by norm_num : (0 : ℝ) < 462),
            mul_assoc]
          exact le_rfl
      _ ≤ (77 / 462) * (‖a‖ * ‖b‖) + (1008 / 462) * (‖a‖ * ‖b‖) :=
          add_le_add (mul_le_mul_of_nonneg_left (hprod 0 1) (by norm_num))
            (mul_le_mul_of_nonneg_left (hprod 4 5) (by norm_num))
      _ ≤ (9 / 2) * ‖a‖ * ‖b‖ := by nlinarith
  · calc |(-(132 : ℝ) / 462) * a 0 * b 2 + ((1188 : ℝ) / 462) * a 3 * b 5|
        ≤ (132 / 462) * (|a 0| * |b 2|) + (1188 / 462) * (|a 3| * |b 5|) := by
          refine (abs_add_le _ _).trans ?_
          simp only [abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 132),
            abs_of_pos (by norm_num : (0 : ℝ) < 1188), abs_of_pos (by norm_num : (0 : ℝ) < 462),
            mul_assoc]
          exact le_rfl
      _ ≤ (132 / 462) * (‖a‖ * ‖b‖) + (1188 / 462) * (‖a‖ * ‖b‖) :=
          add_le_add (mul_le_mul_of_nonneg_left (hprod 0 2) (by norm_num))
            (mul_le_mul_of_nonneg_left (hprod 3 5) (by norm_num))
      _ ≤ (9 / 2) * ‖a‖ * ‖b‖ := by nlinarith
  · calc |(-(55 : ℝ) / 462) * a 1 * b 2 + (-(180 : ℝ) / 462) * a 3 * b 4|
        ≤ (55 / 462) * (|a 1| * |b 2|) + (180 / 462) * (|a 3| * |b 4|) := by
          refine (abs_add_le _ _).trans ?_
          simp only [abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 55),
            abs_of_pos (by norm_num : (0 : ℝ) < 180), abs_of_pos (by norm_num : (0 : ℝ) < 462),
            mul_assoc]
          exact le_rfl
      _ ≤ (55 / 462) * (‖a‖ * ‖b‖) + (180 / 462) * (‖a‖ * ‖b‖) :=
          add_le_add (mul_le_mul_of_nonneg_left (hprod 1 2) (by norm_num))
            (mul_le_mul_of_nonneg_left (hprod 3 4) (by norm_num))
      _ ≤ (9 / 2) * ‖a‖ * ‖b‖ := by nlinarith

lemma norm_B_sym_le (a b : Vec6) : ‖B_sym a b‖ ≤ 9 * ‖a‖ * ‖b‖ := by
  calc ‖B_sym a b‖ ≤ ‖B_bilin a b‖ + ‖B_bilin b a‖ := norm_add_le _ _
    _ ≤ (9 / 2 : ℝ) * ‖a‖ * ‖b‖ + (9 / 2 : ℝ) * ‖b‖ * ‖a‖ := add_le_add (norm_B_bilin_le a b) (norm_B_bilin_le b a)
    _ = 9 * ‖a‖ * ‖b‖ := by ring

lemma norm_F_euler_le (a : Vec6) : ‖F_euler a‖ ≤ (9 / 2 : ℝ) * ‖a‖ * ‖a‖ :=
  norm_B_bilin_le a a

lemma norm_Tvec_le : ‖Tvec‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro h; fin_cases h <;> simp [Tvec] <;> norm_num

/-! ### Symmetries of CanReach -/

lemma canReach_zero_zero : CanReach M0 T0 0 0 := by
  refine ⟨1, fun _ => 0, fun _ => 0, by norm_num, rfl, rfl, intervalIntegrable_const,
    fun _ _ => continuousOn_const, fun _ _ => ⟨le_rfl, by simp [Skew]⟩, ?_⟩
  intro t _ i j
  simp [momentum]

lemma continuousOn_commutator {Ω : ℝ → Mat} {a b : ℝ}
    (hΩ : ∀ i j : Axis, ContinuousOn (fun t => Ω t i j) (Icc a b)) (i j : Axis) :
    ContinuousOn (fun s => (Ω s * momentum M0 (Ω s) - momentum M0 (Ω s) * Ω s) i j) (Icc a b) := by
  have hM : ∀ p q : Axis, ContinuousOn (fun s => momentum M0 (Ω s) p q) (Icc a b) := by
    intro p q
    simp_rw [momentum_M0_apply]
    exact continuousOn_const.mul (hΩ p q)
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  exact (continuousOn_finsetSum _ fun k _ => (hΩ i k).mul (hM k j)).sub
    (continuousOn_finsetSum _ fun k _ => (hM i k).mul (hΩ k j))

lemma canReach_trans {Ω₀ Ω₁ Ω₂ : Mat}
    (h1 : CanReach M0 T0 Ω₀ Ω₁) (h2 : CanReach M0 T0 Ω₁ Ω₂) : CanReach M0 T0 Ω₀ Ω₂ := by
  rcases h1 with ⟨d1, u1, Ωa, hd1, ha0, ha1, hu1, hca, hsa, heqa⟩
  rcases h2 with ⟨d2, u2, Ωb, hd2, hb0, hb1, hu2, hcb, hsb, heqb⟩
  let u : ℝ → ℝ := fun t => if t ≤ d1 then u1 t else u2 (t - d1)
  let Ω : ℝ → Mat := fun t => if t ≤ d1 then Ωa t else Ωb (t - d1)
  have hu_int1 : IntervalIntegrable u volume 0 d1 := by
    refine hu1.congr ?_
    intro t ht
    rw [uIoc_of_le hd1.le] at ht
    simp [u, ht.2]
  have hu_int2 : IntervalIntegrable u volume d1 (d1 + d2) := by
    have hshift : IntervalIntegrable (fun t => u2 (t - d1)) volume d1 (d1 + d2) := by
      have := hu2.comp_sub_right d1
      simpa [add_comm] using this
    refine hshift.congr ?_
    intro t ht
    rw [uIoc_of_le (by linarith)] at ht
    simp [u, not_le.mpr ht.1]
  have hΩ_cont : ∀ i j : Axis, ContinuousOn (fun t => Ω t i j) (Icc 0 (d1 + d2)) := by
    intro i j
    have h1' : ContinuousOn (fun t => Ω t i j) (Icc 0 d1) :=
      (hca i j).congr fun t ht => by simp [Ω, ht.2]
    have h2' : ContinuousOn (fun t => Ω t i j) (Icc d1 (d1 + d2)) := by
      have hcomp : ContinuousOn (fun t => Ωb (t - d1) i j) (Icc d1 (d1 + d2)) :=
        (hcb i j).comp (continuous_id.sub continuous_const).continuousOn
          fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine hcomp.congr fun t ht => ?_
      by_cases htd : t ≤ d1
      · have hteq : t = d1 := le_antisymm htd ht.1
        subst hteq
        simp [Ω, ha1, hb0]
      · simp [Ω, htd]
    have hunion : Icc (0 : ℝ) d1 ∪ Icc d1 (d1 + d2) = Icc 0 (d1 + d2) :=
      Icc_union_Icc_eq_Icc hd1.le (by linarith)
    rw [← hunion]
    exact h1'.union_of_isClosed h2' isClosed_Icc isClosed_Icc
  refine ⟨d1 + d2, u, Ω, by linarith, by simp [Ω, hd1.le, ha0],
    by simp [Ω, not_le.mpr (by linarith : d1 < d1 + d2), hb1],
    hu_int1.trans hu_int2, hΩ_cont, ?_, ?_⟩
  · intro t ht
    by_cases htd : t ≤ d1
    · simpa [u, Ω, htd] using hsa t ⟨ht.1, htd⟩
    · have hgt : d1 < t := not_le.mp htd
      simpa [u, Ω, htd] using hsb (t - d1) ⟨by linarith, by linarith [ht.2]⟩
  · intro t ht i j
    by_cases htd : t ≤ d1
    · have hEqInt :
          (∫ s in (0 : ℝ)..t, u s * T0 i j - (Ω s * momentum M0 (Ω s) - momentum M0 (Ω s) * Ω s) i j) =
          (∫ s in (0 : ℝ)..t, u1 s * T0 i j - (Ωa s * momentum M0 (Ωa s) - momentum M0 (Ωa s) * Ωa s) i j) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le ht.1] at hs
        have hsd : s ≤ d1 := hs.2.trans htd
        simp [u, Ω, hsd]
      rw [hEqInt]
      simpa [Ω, htd, hd1.le, ha0] using heqa t ⟨ht.1, htd⟩ i j
    · have hgt : d1 < t := not_le.mp htd
      let g : ℝ → ℝ := fun s => u s * T0 i j - (Ω s * momentum M0 (Ω s) - momentum M0 (Ω s) * Ω s) i j
      have hcomm_int : ∀ a b, 0 ≤ a → a ≤ b → b ≤ d1 + d2 →
          IntervalIntegrable (fun s => (Ω s * momentum M0 (Ω s) - momentum M0 (Ω s) * Ω s) i j) volume a b := by
        intro a b ha0' hab hbd
        exact ((continuousOn_commutator hΩ_cont i j).mono
          (fun s hs => ⟨ha0'.trans hs.1, hs.2.trans hbd⟩)).intervalIntegrable_of_Icc hab
      have hg1 : IntervalIntegrable g volume 0 d1 :=
        (hu_int1.mul_const (T0 i j)).sub (hcomm_int 0 d1 le_rfl hd1.le (by linarith))
      have hg2 : IntervalIntegrable g volume d1 t :=
        ((hu_int2.mono_set (by rw [uIcc_of_le hgt.le, uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right ht.2)).mul_const (T0 i j)).sub
          (hcomm_int d1 t hd1.le hgt.le ht.2)
      have hsplit : (∫ s in (0 : ℝ)..t, g s) = (∫ s in (0 : ℝ)..d1, g s) + (∫ s in d1..t, g s) :=
        (intervalIntegral.integral_add_adjacent_intervals hg1 hg2).symm
      have hpart1 : (∫ s in (0 : ℝ)..d1, g s) =
          ∫ s in (0 : ℝ)..d1, u1 s * T0 i j - (Ωa s * momentum M0 (Ωa s) - momentum M0 (Ωa s) * Ωa s) i j := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le hd1.le] at hs
        simp [g, u, Ω, hs.2]
      have hpart2 : (∫ s in d1..t, g s) =
          ∫ s in (0 : ℝ)..(t - d1), u2 s * T0 i j - (Ωb s * momentum M0 (Ωb s) - momentum M0 (Ωb s) * Ωb s) i j := by
        have hcongr : (∫ s in d1..t, g s) =
            ∫ s in d1..t, u2 (s - d1) * T0 i j - (Ωb (s - d1) * momentum M0 (Ωb (s - d1)) - momentum M0 (Ωb (s - d1)) * Ωb (s - d1)) i j := by
          refine intervalIntegral.integral_congr_ae ?_
          have hne : ∀ᵐ s ∂volume, s ≠ d1 := by rw [ae_iff]; simp
          filter_upwards [hne] with s _ hs
          rw [uIoc_of_le hgt.le] at hs
          simp [g, u, Ω, not_le.mpr hs.1]
        rw [hcongr]
        simpa [sub_self] using intervalIntegral.integral_comp_sub_right
          (fun r => u2 r * T0 i j - (Ωb r * momentum M0 (Ωb r) - momentum M0 (Ωb r) * Ωb r) i j) d1 (a := d1) (b := t)
      have he1 := heqa d1 ⟨hd1.le, le_rfl⟩ i j
      have he2 := heqb (t - d1) ⟨by linarith, by linarith [ht.2]⟩ i j
      rw [ha1] at he1
      change momentum M0 (Ω t) i j = momentum M0 Ω₀ i j + ∫ s in (0 : ℝ)..t, g s
      rw [hsplit, hpart1, hpart2]
      simp only [Ω, htd, ↓reduceIte]
      linarith

lemma canReach_neg_rev {Ω₀ Ω₁ : Mat} (h : CanReach M0 T0 Ω₀ Ω₁) : CanReach M0 T0 (-Ω₁) (-Ω₀) := by
  rcases h with ⟨d, u, Ω, hd, h0, h1, hu, hcont, hskew, heq⟩
  let u' : ℝ → ℝ := fun t => u (d - t)
  let Ω' : ℝ → Mat := fun t => -Ω (d - t)
  have hu' : IntervalIntegrable u' volume 0 d := by
    simpa [u', sub_zero, sub_self] using (hu.comp_sub_left d).symm
  have hcont' : ∀ i j : Axis, ContinuousOn (fun t => Ω' t i j) (Icc 0 d) := by
    intro i j
    have hcomp : ContinuousOn (fun t => Ω (d - t) i j) (Icc 0 d) :=
      (hcont i j).comp (continuous_const.sub continuous_id).continuousOn
        fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact hcomp.neg
  refine ⟨d, u', Ω', hd, by simp [Ω', h1], by simp [Ω', h0], hu', hcont', ?_, ?_⟩
  · intro t ht
    have hmem : d - t ∈ Icc 0 d := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨(hskew (d - t) hmem).1, ?_⟩
    have hs : (Ω (d - t)).transpose = -Ω (d - t) := (hskew (d - t) hmem).2
    rw [Skew]
    dsimp only [Ω']
    rw [Matrix.transpose_neg, hs, neg_neg]
  · intro t ht i j
    have hmem : d - t ∈ Icc 0 d := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hmom_neg : ∀ A : Mat, momentum M0 (-A) = -momentum M0 A := fun A => by
      simp [momentum]; abel
    have hcomm : ∀ s, (Ω' s * momentum M0 (Ω' s) - momentum M0 (Ω' s) * Ω' s) i j =
        (Ω (d - s) * momentum M0 (Ω (d - s)) - momentum M0 (Ω (d - s)) * Ω (d - s)) i j := by
      intro s
      simp only [Ω', hmom_neg, neg_mul, mul_neg, neg_neg]
    simp_rw [hcomm]
    let g : ℝ → ℝ := fun r => u r * T0 i j - (Ω r * momentum M0 (Ω r) - momentum M0 (Ω r) * Ω r) i j
    have hsub : (∫ s in (0 : ℝ)..t, g (d - s)) = ∫ r in (d - t)..d, g r := by
      have := intervalIntegral.integral_comp_sub_left g d (a := 0) (b := t)
      rwa [sub_zero] at this
    have hcomm_int : ∀ a b, 0 ≤ a → a ≤ b → b ≤ d →
        IntervalIntegrable (fun r => (Ω r * momentum M0 (Ω r) - momentum M0 (Ω r) * Ω r) i j) volume a b := by
      intro a b ha hab hbd
      exact ((continuousOn_commutator hcont i j).mono
        (fun s hs => ⟨ha.trans hs.1, hs.2.trans hbd⟩)).intervalIntegrable_of_Icc hab
    have hg1 : IntervalIntegrable g volume 0 (d - t) :=
      ((hu.mono_set (by rw [uIcc_of_le hmem.1, uIcc_of_le hd.le]; exact Icc_subset_Icc_right hmem.2)).mul_const (T0 i j)).sub
        (hcomm_int 0 (d - t) le_rfl hmem.1 hmem.2)
    have hg2 : IntervalIntegrable g volume (d - t) d :=
      ((hu.mono_set (by rw [uIcc_of_le (by linarith [ht.1]), uIcc_of_le hd.le]; exact Icc_subset_Icc_left hmem.1)).mul_const (T0 i j)).sub
        (hcomm_int (d - t) d hmem.1 (by linarith [ht.1]) le_rfl)
    have hadd := intervalIntegral.integral_add_adjacent_intervals hg1 hg2
    have hed := heq d ⟨hd.le, le_rfl⟩ i j
    have het := heq (d - t) hmem i j
    rw [h1] at hed
    change momentum M0 (-Ω (d - t)) i j = momentum M0 (-Ω₁) i j + ∫ s in (0 : ℝ)..t, g (d - s)
    rw [hsub, hmom_neg, hmom_neg, Matrix.neg_apply, Matrix.neg_apply]
    have hed' : momentum M0 Ω₁ i j = momentum M0 Ω₀ i j + ∫ r in (0 : ℝ)..d, g r := hed
    have het' : momentum M0 (Ω (d - t)) i j = momentum M0 Ω₀ i j + ∫ r in (0 : ℝ)..(d - t), g r := het
    linarith

lemma canReach_smul {c : ℝ} (hc : 0 < c) {Ω₀ Ω₁ : Mat}
    (h : CanReach M0 T0 Ω₀ Ω₁) : CanReach M0 T0 (c • Ω₀) (c • Ω₁) := by
  rcases h with ⟨d, u, Ω, hd, h0, h1, hu, hcont, hskew, heq⟩
  let d' : ℝ := d / c
  let u' : ℝ → ℝ := fun t => c ^ 2 * u (c * t)
  let Ω' : ℝ → Mat := fun t => c • Ω (c * t)
  have hd' : 0 < d' := div_pos hd hc
  have hu' : IntervalIntegrable u' volume 0 d' := by
    have hcomp : IntervalIntegrable (fun t => u (c * t)) volume 0 d' := by
      have := hu.comp_mul_left (c := c)
      simpa [d', zero_div] using this
    exact hcomp.const_mul (c ^ 2)
  have hcont' : ∀ i j : Axis, ContinuousOn (fun t => Ω' t i j) (Icc 0 d') := by
    intro i j
    have hcomp : ContinuousOn (fun t => Ω (c * t) i j) (Icc 0 d') :=
      (hcont i j).comp (continuous_const.mul continuous_id).continuousOn
        fun t ht => ⟨mul_nonneg hc.le ht.1, by
          calc c * t ≤ c * d' := mul_le_mul_of_nonneg_left ht.2 hc.le
            _ = d := mul_div_cancel₀ _ hc.ne'⟩
    have hmul : ContinuousOn (fun t => c * Ω (c * t) i j) (Icc 0 d') :=
      continuousOn_const.mul hcomp
    simpa [Ω', Matrix.smul_apply, smul_eq_mul] using hmul
  refine ⟨d', u', Ω', hd', by simp [Ω', h0], by simp [Ω', d', mul_div_cancel₀ _ hc.ne', h1],
    hu', hcont', ?_, ?_⟩
  · intro t ht
    have hmem : c * t ∈ Icc 0 d := ⟨mul_nonneg hc.le ht.1, by
      calc c * t ≤ c * d' := mul_le_mul_of_nonneg_left ht.2 hc.le
        _ = d := mul_div_cancel₀ _ hc.ne'⟩
    refine ⟨mul_nonneg (sq_nonneg c) (hskew (c * t) hmem).1, ?_⟩
    have hs : (Ω (c * t)).transpose = -Ω (c * t) := (hskew (c * t) hmem).2
    rw [Skew]
    dsimp only [Ω']
    rw [Matrix.transpose_smul, hs, smul_neg]
  · intro t ht i j
    have hmem : c * t ∈ Icc 0 d := ⟨mul_nonneg hc.le ht.1, by
      calc c * t ≤ c * d' := mul_le_mul_of_nonneg_left ht.2 hc.le
        _ = d := mul_div_cancel₀ _ hc.ne'⟩
    let g : ℝ → ℝ := fun r => u r * T0 i j - (Ω r * momentum M0 (Ω r) - momentum M0 (Ω r) * Ω r) i j
    have hmom_smul : ∀ A : Mat, momentum M0 (c • A) = c • momentum M0 A := fun A => by
      simp [momentum, smul_add]
    have hintegrand : ∀ s, u' s * T0 i j - (Ω' s * momentum M0 (Ω' s) - momentum M0 (Ω' s) * Ω' s) i j =
        c ^ 2 * g (c * s) := by
      intro s
      simp only [u', Ω', g, hmom_smul, Matrix.sub_apply, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_apply, smul_eq_mul]
      ring
    simp_rw [hintegrand]
    rw [intervalIntegral.integral_const_mul]
    have hmul := intervalIntegral.integral_comp_mul_left g hc.ne' (a := 0) (b := t)
    simp only [mul_zero, smul_eq_mul] at hmul
    rw [hmul]
    simp only [Ω', hmom_smul, Matrix.smul_apply, smul_eq_mul]
    have het : momentum M0 (Ω (c * t)) i j = momentum M0 Ω₀ i j + ∫ r in (0 : ℝ)..(c * t), g r :=
      heq (c * t) hmem i j
    have hc2 : c ^ 2 * (c⁻¹ * ∫ r in (0 : ℝ)..(c * t), g r) = c * ∫ r in (0 : ℝ)..(c * t), g r := by
      field_simp [hc.ne']
    rw [hc2, het]
    ring

lemma canReach_zero_to_any {r : ℝ} (hr : 0 < r)
    (hball : ∀ y : Vec6, ‖y‖ ≤ r → CanReach M0 T0 0 (omegaOfL y))
    (Ω₁ : Mat) (hΩ₁ : Skew Ω₁) : CanReach M0 T0 0 Ω₁ := by
  let y := lOfMat (momentum M0 Ω₁)
  by_cases hy : y = 0
  · have hΩ10 : Ω₁ = 0 := by
      rw [← omegaOfL_lOfMat_momentum hΩ₁]
      change omegaOfL y = 0
      rw [hy, omegaOfL_zero]
    rw [hΩ10]
    exact canReach_zero_zero
  · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let c : ℝ := ‖y‖ / r
    have hc : 0 < c := div_pos hyn hr
    have hle : ‖c⁻¹ • y‖ ≤ r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
      simp only [c]
      field_simp [hr.ne', hyn.ne']
      exact le_rfl
    have hreach := canReach_smul hc (hball (c⁻¹ • y) hle)
    rw [smul_zero, ← omegaOfL_smul, smul_inv_smul₀ hc.ne'] at hreach
    simpa [y, omegaOfL_lOfMat_momentum hΩ₁] using hreach

lemma global_of_local_ball {r : ℝ} (hr : 0 < r)
    (hball : ∀ y : Vec6, ‖y‖ ≤ r → CanReach M0 T0 0 (omegaOfL y))
    (Ω₀ Ω₁ : Mat) (hΩ₀ : Skew Ω₀) (hΩ₁ : Skew Ω₁) : CanReach M0 T0 Ω₀ Ω₁ := by
  have hneg_skew : Skew (-Ω₀) := by rw [Skew, Matrix.transpose_neg, hΩ₀, neg_neg]
  have h1 : CanReach M0 T0 0 (-Ω₀) := canReach_zero_to_any hr hball (-Ω₀) hneg_skew
  have h1' : CanReach M0 T0 Ω₀ 0 := by simpa using canReach_neg_rev h1
  have h2 : CanReach M0 T0 0 Ω₁ := canReach_zero_to_any hr hball Ω₁ hΩ₁
  exact canReach_trans h1' h2

/-! ### Part 2: Global Existence & Uniqueness of Piecewise-Constant Euler ODE -/

lemma energy_bound_const {u a b : ℝ} {x : ℝ → Vec6}
    (hsol : ∀ t ∈ Icc a b, HasDerivWithinAt x (u • Tvec + F_euler (x t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, ∑ h : Fin 6, (x t h) ^ 2 + 6 ≤
      (∑ h : Fin 6, (x a h) ^ 2 + 6) * Real.exp (|u| * (t - a)) := by
  let g : ℝ → ℝ := fun t => ∑ h : Fin 6, (x t h) ^ 2 + 6
  have hg_pos : ∀ t, 0 ≤ g t := fun t => by
    dsimp [g]; positivity
  have hg_deriv : ∀ t ∈ Icc a b,
      HasDerivWithinAt g (2 * u * ∑ h : Fin 6, x t h * Tvec h) (Icc a b) t := by
    intro t ht
    have hcoord : ∀ h : Fin 6,
        HasDerivWithinAt (fun s => x s h * x s h) (2 * x t h * (u * Tvec h + F_euler (x t) h)) (Icc a b) t := by
      intro h
      have h1 : HasDerivWithinAt (fun s => x s h) (u * Tvec h + F_euler (x t) h) (Icc a b) t := by
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using (hasDerivWithinAt_pi.mp (hsol t ht)) h
      have h2 := h1.mul h1
      have h2eq : (u * Tvec h + F_euler (x t) h) * x t h + x t h * (u * Tvec h + F_euler (x t) h) =
          2 * x t h * (u * Tvec h + F_euler (x t) h) := by ring
      rwa [h2eq] at h2
    have hsum : HasDerivWithinAt (fun s => ∑ h : Fin 6, x s h * x s h)
        (∑ h : Fin 6, 2 * x t h * (u * Tvec h + F_euler (x t) h)) (Icc a b) t :=
      HasDerivWithinAt.fun_sum fun h _ => hcoord h
    have hsum' := hsum.add_const (6 : ℝ)
    have h0 := dot_F_euler_eq_zero (x t)
    have hexp : ∑ h : Fin 6, 2 * x t h * (u * Tvec h + F_euler (x t) h) =
        2 * u * ∑ h : Fin 6, x t h * Tvec h := by
      have : ∑ h : Fin 6, 2 * x t h * (u * Tvec h + F_euler (x t) h) =
          2 * u * ∑ h : Fin 6, x t h * Tvec h + 2 * ∑ h : Fin 6, x t h * F_euler (x t) h := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h _ => ?_
        ring
      rw [this, h0, mul_zero, add_zero]
    rw [hexp] at hsum'
    simpa only [g, sq] using hsum'
  have hg_cont : ContinuousOn g (Icc a b) := fun t ht => (hg_deriv t ht).continuousWithinAt
  have hg_right : ∀ t ∈ Ico a b,
      HasDerivWithinAt g (2 * u * ∑ h : Fin 6, x t h * Tvec h) (Ici t) t := by
    intro t ht
    exact (hg_deriv t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have hbound : ∀ t ∈ Ico a b, ‖2 * u * ∑ h : Fin 6, x t h * Tvec h‖ ≤ |u| * ‖g t‖ + 0 := by
    intro t _
    rw [add_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hg_pos t)]
    have hterm : ∀ h : Fin 6, |x t h * Tvec h| ≤ ((x t h) ^ 2 + 1) / 2 := by
      intro h
      have hT : |Tvec h| ≤ 1 := by
        have := norm_le_pi_norm Tvec h
        rw [Real.norm_eq_abs] at this
        exact this.trans norm_Tvec_le
      calc |x t h * Tvec h| = |x t h| * |Tvec h| := abs_mul _ _
        _ ≤ |x t h| * 1 := mul_le_mul_of_nonneg_left hT (abs_nonneg _)
        _ = |x t h| := mul_one _
        _ ≤ ((x t h) ^ 2 + 1) / 2 := by nlinarith [sq_nonneg (|x t h| - 1), sq_abs (x t h)]
    have hsum_le : |∑ h : Fin 6, x t h * Tvec h| ≤ g t / 2 := by
      calc |∑ h : Fin 6, x t h * Tvec h|
          ≤ ∑ h : Fin 6, |x t h * Tvec h| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ h : Fin 6, ((x t h) ^ 2 + 1) / 2 := Finset.sum_le_sum fun h _ => hterm h
        _ = g t / 2 := by
          simp only [g, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one]
    calc |2 * u * ∑ h : Fin 6, x t h * Tvec h|
        = 2 * |u| * |∑ h : Fin 6, x t h * Tvec h| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * |u| * (g t / 2) := by gcongr
      _ = |u| * g t := by ring
  intro t ht
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hg_cont hg_right
    (by rw [Real.norm_eq_abs, abs_of_nonneg (hg_pos a)]) hbound t ht
  rw [gronwallBound_ε0, Real.norm_eq_abs, abs_of_nonneg (hg_pos t)] at hgron
  exact hgron

lemma norm_le_sqrt_energy (v : Vec6) : ‖v‖ ≤ Real.sqrt (∑ h : Fin 6, (v h) ^ 2 + 6) := by
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro h
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have h1 : (v h) ^ 2 ≤ ∑ i : Fin 6, (v i) ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ h)
  linarith

lemma hasDerivWithinAt_singleton_any {f : ℝ → Vec6} {f' : Vec6} {a : ℝ} :
    HasDerivWithinAt f f' {a} a := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  simp

lemma exists_ode_const (u : ℝ) (x₀ : Vec6) {a b : ℝ} (hab : a ≤ b) :
    ∃ x : ℝ → Vec6, x a = x₀ ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt x (u • Tvec + F_euler (x t)) (Icc a b) t := by
  let Emax : ℝ := (∑ h : Fin 6, (x₀ h) ^ 2 + 6) * Real.exp (|u| * (b - a))
  let R : ℝ := Real.sqrt Emax
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  let Lval : ℝ := |u| + (9 / 2 : ℝ) * (R + 1) ^ 2
  let Kval : ℝ := 9 * (R + 1)
  let Lnn : ℝ≥0 := ⟨Lval, by positivity⟩
  let Knn : ℝ≥0 := ⟨Kval, by positivity⟩
  let τ : ℝ := 1 / (Lval + 1)
  have hτ_pos : 0 < τ := by positivity
  have hstep : ∀ (t₁ t₂ : ℝ) (y₀ : Vec6), t₁ ≤ t₂ → t₂ - t₁ ≤ τ → ‖y₀‖ ≤ R →
      ∃ y : ℝ → Vec6, y t₁ = y₀ ∧
        ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt y (u • Tvec + F_euler (y t)) (Icc t₁ t₂) t := by
    intro t₁ t₂ y₀ h12 hdt hy0
    let t₀ : Icc t₁ t₂ := ⟨t₁, left_mem_Icc.mpr h12⟩
    have hpl : IsPicardLindelof (fun (_ : ℝ) (z : Vec6) => u • Tvec + F_euler z) t₀ y₀ 1 0 Lnn Knn := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro _ _
        refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ => ?_
        rw [dist_eq_norm, dist_eq_norm]
        have hz1' : ‖z₁‖ ≤ R + 1 := by
          have := mem_closedBall_iff_norm.mp hz₁
          calc ‖z₁‖ = ‖(z₁ - y₀) + y₀‖ := by abel_nf
            _ ≤ ‖z₁ - y₀‖ + ‖y₀‖ := norm_add_le _ _
            _ ≤ 1 + R := add_le_add this hy0
            _ = R + 1 := add_comm _ _
        have hz2' : ‖z₂‖ ≤ R + 1 := by
          have := mem_closedBall_iff_norm.mp hz₂
          calc ‖z₂‖ = ‖(z₂ - y₀) + y₀‖ := by abel_nf
            _ ≤ ‖z₂ - y₀‖ + ‖y₀‖ := norm_add_le _ _
            _ ≤ 1 + R := add_le_add this hy0
            _ = R + 1 := add_comm _ _
        have hmid : ‖(1 / 2 : ℝ) • (z₁ + z₂)‖ ≤ R + 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          linarith [norm_add_le z₁ z₂]
        have hsub : (u • Tvec + F_euler z₁) - (u • Tvec + F_euler z₂) =
            B_sym ((1 / 2 : ℝ) • (z₁ + z₂)) (z₁ - z₂) := by
          rw [add_sub_add_left_eq_sub, F_euler_sub]
        rw [hsub]
        calc ‖B_sym ((1 / 2 : ℝ) • (z₁ + z₂)) (z₁ - z₂)‖
            ≤ 9 * ‖(1 / 2 : ℝ) • (z₁ + z₂)‖ * ‖z₁ - z₂‖ := norm_B_sym_le _ _
          _ ≤ 9 * (R + 1) * ‖z₁ - z₂‖ := by gcongr
          _ = (Knn : ℝ) * ‖z₁ - z₂‖ := rfl
      · intro z _; exact continuousOn_const
      · intro _ _ z hz
        have hz' : ‖z‖ ≤ R + 1 := by
          have := mem_closedBall_iff_norm.mp hz
          calc ‖z‖ = ‖(z - y₀) + y₀‖ := by abel_nf
            _ ≤ ‖z - y₀‖ + ‖y₀‖ := norm_add_le _ _
            _ ≤ 1 + R := add_le_add this hy0
            _ = R + 1 := add_comm _ _
        calc ‖u • Tvec + F_euler z‖
            ≤ ‖u • Tvec‖ + ‖F_euler z‖ := norm_add_le _ _
          _ ≤ |u| * 1 + (9 / 2 : ℝ) * ‖z‖ * ‖z‖ := by
              refine add_le_add ?_ (norm_F_euler_le z)
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left norm_Tvec_le (abs_nonneg _)
          _ ≤ |u| + (9 / 2 : ℝ) * (R + 1) ^ 2 := by nlinarith [norm_nonneg z]
          _ = (Lnn : ℝ) := rfl
      · simp only [t₀, sub_self, max_eq_left (sub_nonneg.mpr h12)]
        show Lval * (t₂ - t₁) ≤ (1 : ℝ) - 0
        rw [sub_zero]
        calc Lval * (t₂ - t₁) ≤ Lval * τ := mul_le_mul_of_nonneg_left hdt (by positivity)
          _ = Lval / (Lval + 1) := by dsimp [τ]; ring
          _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hind : ∀ n : ℕ, ∃ x : ℝ → Vec6, x a = x₀ ∧
      ∀ t ∈ Icc a (min b (a + n * τ)),
        HasDerivWithinAt x (u • Tvec + F_euler (x t)) (Icc a (min b (a + n * τ))) t := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ => x₀, rfl, ?_⟩
      intro t ht
      simp only [Nat.cast_zero, zero_mul, add_zero, min_eq_right hab, Icc_self] at ht ⊢
      rw [mem_singleton_iff] at ht
      rw [ht]
      exact hasDerivWithinAt_singleton_any
    | succ n ih =>
      rcases ih with ⟨xn, hxn0, hxn⟩
      let tn := min b (a + n * τ)
      let tn1 := min b (a + (n + 1 : ℕ) * τ)
      have hatn : a ≤ tn := le_min hab (by nlinarith)
      have htn12 : tn ≤ tn1 := by
        apply min_le_min le_rfl
        push_cast; linarith
      have hdt : tn1 - tn ≤ τ := by
        by_cases h1 : b ≤ a + n * τ
        · have htn_eq : tn = b := min_eq_left h1
          have htn1_eq : tn1 = b := min_eq_left (by push_cast; linarith)
          rw [htn_eq, htn1_eq, sub_self]; exact hτ_pos.le
        · have htn_eq : tn = a + n * τ := min_eq_right (le_of_not_ge h1)
          have hle : tn1 ≤ a + (n + 1 : ℕ) * τ := min_le_right _ _
          rw [htn_eq]; push_cast at hle; linarith
      have hyn_le : ‖xn tn‖ ≤ R := by
        have hen := energy_bound_const hxn tn (right_mem_Icc.mpr hatn)
        rw [hxn0] at hen
        have htn_b : tn ≤ b := min_le_left _ _
        have hen2 : ∑ h : Fin 6, (xn tn h) ^ 2 + 6 ≤ Emax := by
          refine hen.trans ?_
          have hexp : Real.exp (|u| * (tn - a)) ≤ Real.exp (|u| * (b - a)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
          exact mul_le_mul_of_nonneg_left hexp (by positivity)
        exact (norm_le_sqrt_energy (xn tn)).trans (Real.sqrt_le_sqrt hen2)
      rcases hstep tn tn1 (xn tn) htn12 hdt hyn_le with ⟨y, hy0, hy⟩
      let x : ℝ → Vec6 := fun t => if t ≤ tn then xn t else y t
      have hx_left : EqOn x xn (Icc a tn) := fun t ht => by simp [x, ht.2]
      have hx_right : EqOn x y (Icc tn tn1) := fun t ht => by
        by_cases hle : t ≤ tn
        · have hteq : t = tn := le_antisymm hle ht.1
          rw [hteq]; simp [x, hy0]
        · simp [x, hle]
      refine ⟨x, by simp [x, hatn, hxn0], ?_⟩
      intro t ht
      have hunion : Icc a tn ∪ Icc tn tn1 = Icc a tn1 := Icc_union_Icc_eq_Icc hatn htn12
      rw [← hunion]
      by_cases hle : t ≤ tn
      · have hL : HasDerivWithinAt x (u • Tvec + F_euler (x t)) (Icc a tn) t := by
          have := (hxn t ⟨ht.1, hle⟩).congr hx_left (hx_left ⟨ht.1, hle⟩)
          simpa [hx_left ⟨ht.1, hle⟩] using this
        by_cases hteq : t = tn
        · rw [hteq] at hL ⊢
          have hR : HasDerivWithinAt x (u • Tvec + F_euler (x tn)) (Icc tn tn1) tn := by
            have := (hy tn (left_mem_Icc.mpr htn12)).congr hx_right (hx_right (left_mem_Icc.mpr htn12))
            simpa [hx_right (left_mem_Icc.mpr htn12)] using this
          exact hL.union hR
        · have hlt : t < tn := lt_of_le_of_ne hle hteq
          refine hL.mono_of_mem_nhdsWithin ?_
          rw [hunion]
          exact mem_nhdsWithin.mpr ⟨Iio tn, isOpen_Iio, hlt, fun s hs => ⟨hs.2.1, le_of_lt hs.1⟩⟩
      · have hgt : tn < t := not_le.mp hle
        have hR : HasDerivWithinAt x (u • Tvec + F_euler (x t)) (Icc tn tn1) t := by
          have := (hy t ⟨hgt.le, ht.2⟩).congr hx_right (hx_right ⟨hgt.le, ht.2⟩)
          simpa [hx_right ⟨hgt.le, ht.2⟩] using this
        refine hR.mono_of_mem_nhdsWithin ?_
        rw [hunion]
        exact mem_nhdsWithin.mpr ⟨Ioi tn, isOpen_Ioi, hgt, fun s hs => ⟨le_of_lt hs.1, hs.2.2⟩⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / τ)
  have hb_le : b ≤ a + N * τ := by
    have := (div_lt_iff₀ hτ_pos).mp hN
    linarith
  rcases hind N with ⟨x, hx0, hx⟩
  rw [min_eq_left hb_le] at hx
  exact ⟨x, hx0, hx⟩

lemma unique_ode_const {u a b : ℝ} {x y : ℝ → Vec6}
    (hx0 : x a = y a)
    (hx : ∀ t ∈ Icc a b, HasDerivWithinAt x (u • Tvec + F_euler (x t)) (Icc a b) t)
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (u • Tvec + F_euler (y t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, x t = y t := by
  have hx_cont : ContinuousOn x (Icc a b) := fun t ht => (hx t ht).continuousWithinAt
  have hy_cont : ContinuousOn y (Icc a b) := fun t ht => (hy t ht).continuousWithinAt
  obtain ⟨Rx, hRx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  obtain ⟨Ry, hRy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
  let K : ℝ := 9 * (max (max Rx 0) (max Ry 0))
  have hdiff : ∀ t ∈ Icc a b, x t - y t = 0 := by
    refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (f' := fun t => (u • Tvec + F_euler (x t)) - (u • Tvec + F_euler (y t))) (K := K)
      (hx_cont.sub hy_cont) ?_ (sub_eq_zero.mpr hx0) ?_
    · intro t ht
      have hd := (hx t ⟨ht.1, ht.2.le⟩).sub (hy t ⟨ht.1, ht.2.le⟩)
      exact hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
    · intro t ht
      have hsub : (u • Tvec + F_euler (x t)) - (u • Tvec + F_euler (y t)) =
          B_sym ((1 / 2 : ℝ) • (x t + y t)) (x t - y t) := by
        rw [add_sub_add_left_eq_sub, F_euler_sub]
      rw [hsub]
      have hmid : ‖(1 / 2 : ℝ) • (x t + y t)‖ ≤ max (max Rx 0) (max Ry 0) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have h1 : ‖x t‖ ≤ max (max Rx 0) (max Ry 0) :=
          (hRx t ⟨ht.1, ht.2.le⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
        have h2 : ‖y t‖ ≤ max (max Rx 0) (max Ry 0) :=
          (hRy t ⟨ht.1, ht.2.le⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
        linarith [norm_add_le (x t) (y t)]
      calc ‖B_sym ((1 / 2 : ℝ) • (x t + y t)) (x t - y t)‖
          ≤ 9 * ‖(1 / 2 : ℝ) • (x t + y t)‖ * ‖x t - y t‖ := norm_B_sym_le _ _
        _ ≤ K * ‖x t - y t‖ := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg _)
  intro t ht
  exact sub_eq_zero.mp (hdiff t ht)

/-! ### Piecewise-Constant 400-Step Trajectory on [0, 50] -/

def IsPiecewiseSol (u : ℕ → ℝ) (n : ℕ) (L : ℝ → Vec6) : Prop :=
  L 0 = 0 ∧ ContinuousOn L (Icc 0 ((n : ℝ) / 8)) ∧
    ∀ j < n, ∀ t ∈ Icc ((j : ℝ) / 8) (((j + 1 : ℕ) : ℝ) / 8),
      HasDerivWithinAt L (u (j / 4) • Tvec + F_euler (L t))
        (Icc ((j : ℝ) / 8) (((j + 1 : ℕ) : ℝ) / 8)) t

lemma exists_piecewise_sol (u : ℕ → ℝ) (n : ℕ) : ∃ L : ℝ → Vec6, IsPiecewiseSol u n L := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, rfl, continuousOn_const, fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ n ih =>
    rcases ih with ⟨Ln, h0, hcont, hderiv⟩
    let tn : ℝ := (n : ℝ) / 8
    let tn1 : ℝ := ((n + 1 : ℕ) : ℝ) / 8
    have htn0 : 0 ≤ tn := by positivity
    have htn12 : tn ≤ tn1 := by simp only [tn, tn1]; push_cast; linarith
    rcases exists_ode_const (u (n / 4)) (Ln tn) htn12 with ⟨y, hy0, hy⟩
    let L : ℝ → Vec6 := fun t => if t ≤ tn then Ln t else y t
    have hL_left : EqOn L Ln (Icc 0 tn) := fun t ht => by simp [L, ht.2]
    have hL_right : EqOn L y (Icc tn tn1) := fun t ht => by
      by_cases hle : t ≤ tn
      · have hteq : t = tn := le_antisymm hle ht.1
        rw [hteq]; simp [L, hy0]
      · simp [L, hle]
    have hy_cont : ContinuousOn y (Icc tn tn1) := fun t ht => (hy t ht).continuousWithinAt
    have hL_cont : ContinuousOn L (Icc 0 tn1) := by
      have hunion : Icc (0 : ℝ) tn ∪ Icc tn tn1 = Icc 0 tn1 := Icc_union_Icc_eq_Icc htn0 htn12
      rw [← hunion]
      exact (hcont.congr hL_left).union_of_isClosed (hy_cont.congr hL_right) isClosed_Icc isClosed_Icc
    refine ⟨L, by simp [L, htn0, h0], hL_cont, ?_⟩
    intro j hj t ht
    by_cases hjn : j < n
    · have hsub : Icc ((j : ℝ) / 8) (((j + 1 : ℕ) : ℝ) / 8) ⊆ Icc 0 tn := by
        intro s hs
        refine ⟨le_trans (by positivity) hs.1, le_trans hs.2 ?_⟩
        simp only [tn]
        have : (j + 1 : ℕ) ≤ n := hjn
        have : ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr this
        linarith
      have hEq : EqOn L Ln (Icc ((j : ℝ) / 8) (((j + 1 : ℕ) : ℝ) / 8)) := hL_left.mono hsub
      have := (hderiv j hjn t ht).congr hEq (hEq ht)
      simpa [hEq ht] using this
    · have hjeq : j = n := Nat.eq_of_lt_succ_of_not_lt hj hjn
      subst hjeq
      have ht' : t ∈ Icc tn tn1 := ht
      have := (hy t ht').congr hL_right (hL_right ht')
      simpa only [hL_right ht'] using this

lemma unique_piecewise_sol {u : ℕ → ℝ} {n : ℕ} {L1 L2 : ℝ → Vec6}
    (h1 : IsPiecewiseSol u n L1) (h2 : IsPiecewiseSol u n L2) :
    ∀ t ∈ Icc 0 ((n : ℝ) / 8), L1 t = L2 t := by
  induction n with
  | zero =>
    intro t ht
    simp only [Nat.cast_zero, zero_div, Icc_self, mem_singleton_iff] at ht
    subst ht
    rw [h1.1, h2.1]
  | succ n ih =>
    have h1' : IsPiecewiseSol u n L1 :=
      ⟨h1.1, h1.2.1.mono (Icc_subset_Icc_right (by push_cast; linarith)),
       fun j hj => h1.2.2 j (Nat.lt_succ_of_lt hj)⟩
    have h2' : IsPiecewiseSol u n L2 :=
      ⟨h2.1, h2.2.1.mono (Icc_subset_Icc_right (by push_cast; linarith)),
       fun j hj => h2.2.2 j (Nat.lt_succ_of_lt hj)⟩
    have hprev := ih h1' h2'
    intro t ht
    by_cases hle : t ≤ (n : ℝ) / 8
    · exact hprev t ⟨ht.1, hle⟩
    · have hgt : (n : ℝ) / 8 < t := not_le.mp hle
      have hstart : L1 ((n : ℝ) / 8) = L2 ((n : ℝ) / 8) :=
        hprev ((n : ℝ) / 8) ⟨by positivity, le_rfl⟩
      exact unique_ode_const hstart
        (h1.2.2 n (Nat.lt_succ_self n)) (h2.2.2 n (Nat.lt_succ_self n))
        t ⟨hgt.le, ht.2⟩

def trajL (u : ℕ → ℝ) : ℝ → Vec6 :=
  Classical.choose (exists_piecewise_sol u 400)

lemma trajL_spec (u : ℕ → ℝ) : IsPiecewiseSol u 400 (trajL u) :=
  Classical.choose_spec (exists_piecewise_sol u 400)

lemma trajL_eq_of_agree {u1 u2 : ℕ → ℝ} {m : ℕ} (hm : m ≤ 400)
    (hag : ∀ j < m, u1 (j / 4) = u2 (j / 4)) :
    ∀ t ∈ Icc 0 ((m : ℝ) / 8), trajL u1 t = trajL u2 t := by
  have h1 := trajL_spec u1
  have h2 := trajL_spec u2
  have h1m : IsPiecewiseSol u1 m (trajL u1) :=
    ⟨h1.1, h1.2.1.mono (Icc_subset_Icc_right (by
      have : (m : ℝ) ≤ 400 := by exact_mod_cast hm
      linarith)),
     fun j hj => h1.2.2 j (lt_of_lt_of_le hj hm)⟩
  have h2m : IsPiecewiseSol u1 m (trajL u2) :=
    ⟨h2.1, h2.2.1.mono (Icc_subset_Icc_right (by
      have : (m : ℝ) ≤ 400 := by exact_mod_cast hm
      linarith)),
     fun j hj => by rw [hag j hj]; exact h2.2.2 j (lt_of_lt_of_le hj hm)⟩
  exact unique_piecewise_sol h1m h2m

lemma canReach_of_trajL (u : ℕ → ℝ) (hu_nonneg : ∀ k < 100, 0 ≤ u k) :
    CanReach M0 T0 0 (omegaOfL (trajL u 50)) := by
  have hsol := trajL_spec u
  have h50 : ((400 : ℕ) : ℝ) / 8 = 50 := by norm_num
  have hcontL : ContinuousOn (trajL u) (Icc 0 50) := by
    have := hsol.2.1
    rw [h50] at this
    exact this
  let throttle : ℝ → ℝ := fun t => if 0 ≤ t ∧ t < 50 then u (Nat.floor (2 * t)) else 0
  have hfloor_lt : ∀ {t : ℝ}, 0 ≤ t → t < 50 → Nat.floor (2 * t) < 100 := by
    intro t _ ht
    rw [Nat.floor_lt (by linarith)]
    push_cast; linarith
  have hth_nonneg : ∀ t ∈ Icc (0 : ℝ) 50, 0 ≤ throttle t := by
    intro t ht
    by_cases hlt : t < 50
    · simp only [throttle, ht.1, hlt, and_self, ↓reduceIte]
      exact hu_nonneg _ (hfloor_lt ht.1 hlt)
    · simp [throttle, hlt]
  have hth_int_step : ∀ k : ℕ, k ≤ 100 → IntervalIntegrable throttle volume 0 ((k : ℝ) / 2) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk100 : k < 100 := hk
      have h1 := ih (Nat.le_of_lt hk100)
      have h2 : IntervalIntegrable throttle volume ((k : ℝ) / 2) (((k + 1 : ℕ) : ℝ) / 2) := by
        have hconst : IntervalIntegrable (fun _ : ℝ => u k) volume ((k : ℝ) / 2) (((k + 1 : ℕ) : ℝ) / 2) :=
          intervalIntegrable_const
        refine hconst.congr_ae ?_
        have hne : ∀ᵐ t ∂volume, t ≠ (((k + 1 : ℕ) : ℝ) / 2) := by rw [ae_iff]; simp
        have hne_r : ∀ᵐ t ∂volume.restrict (uIoc ((k : ℝ) / 2) (((k + 1 : ℕ) : ℝ) / 2)),
            t ≠ (((k + 1 : ℕ) : ℝ) / 2) := ae_restrict_of_ae hne
        have hmem_r : ∀ᵐ t ∂volume.restrict (uIoc ((k : ℝ) / 2) (((k + 1 : ℕ) : ℝ) / 2)),
            t ∈ uIoc ((k : ℝ) / 2) (((k + 1 : ℕ) : ℝ) / 2) :=
          ae_restrict_mem measurableSet_uIoc
        filter_upwards [hne_r, hmem_r] with t htne ht
        rw [uIoc_of_le (by push_cast; linarith)] at ht
        have ht_lt : t < ((k + 1 : ℕ) : ℝ) / 2 := lt_of_le_of_ne ht.2 htne
        have ht_ge : (k : ℝ) / 2 ≤ t := ht.1.le
        have ht0 : 0 ≤ t := le_trans (by positivity) ht_ge
        have ht50 : t < 50 := by
          have : ((k + 1 : ℕ) : ℝ) ≤ 100 := by exact_mod_cast hk
          linarith
        have hfl : Nat.floor (2 * t) = k := by
          rw [Nat.floor_eq_iff (by linarith)]
          exact ⟨by linarith, by push_cast at ht_lt; linarith⟩
        simp [throttle, ht0, ht50, hfl]
      exact h1.trans h2
  have hth_int : IntervalIntegrable throttle volume 0 50 := by
    have := hth_int_step 100 le_rfl
    norm_num at this
    exact this
  let Ω : ℝ → Mat := fun t => omegaOfL (trajL u t)
  have hΩ_cont : ∀ i j : Axis, ContinuousOn (fun t => Ω t i j) (Icc 0 50) := by
    intro i j
    have hcoord : ∀ h : Fin 6, ContinuousOn (fun t => trajL u t h) (Icc 0 50) :=
      fun h => (continuous_apply h).comp_continuousOn hcontL
    have hskew_cont : ContinuousOn (fun t => skewOfL (trajL u t) i j) (Icc 0 50) := by
      fin_cases i <;> fin_cases j <;> simp [skewOfL] <;>
        first | exact continuousOn_const | exact hcoord _ | exact (hcoord _).neg
    simpa [Ω, omegaOfL] using hskew_cont.div_const (mDiag i + mDiag j)
  refine ⟨50, throttle, Ω, by norm_num, by simp [Ω, hsol.1, omegaOfL_zero], rfl,
    hth_int, hΩ_cont, fun t ht => ⟨hth_nonneg t ht, skew_omegaOfL _⟩, ?_⟩
  intro t ht i j
  have hL_eq : ∀ h : Fin 6,
      trajL u t h = trajL u 0 h + ∫ s in (0 : ℝ)..t, (throttle s * Tvec h + F_euler (trajL u s) h) := by
    intro h
    have hcont_h : ContinuousOn (fun s => trajL u s h) (Icc 0 t) :=
      ((continuous_apply h).comp_continuousOn hcontL).mono (Icc_subset_Icc_right ht.2)
    have hderiv_h : ∀ s ∈ Ioo (0 : ℝ) t,
        HasDerivWithinAt (fun r => trajL u r h)
          (throttle s * Tvec h + F_euler (trajL u s) h) (Ioi s) s := by
      intro s hs
      have hs0 : 0 ≤ s := hs.1.le
      have hs50 : s < 50 := lt_of_lt_of_le hs.2 ht.2
      let j := Nat.floor (8 * s)
      have hj400 : j < 400 := by
        rw [Nat.floor_lt (by linarith)]; push_cast; linarith
      have hj_lo : (j : ℝ) / 8 ≤ s := by
        have := Nat.floor_le (by linarith : (0 : ℝ) ≤ 8 * s)
        linarith
      have hj_hi : s < ((j + 1 : ℕ) : ℝ) / 8 := by
        have := Nat.lt_floor_add_one (8 * s)
        push_cast; linarith
      have hdiv4 : j / 4 = Nat.floor (2 * s) := by
        symm
        rw [Nat.floor_eq_iff (by linarith)]
        have h1 : 4 * (j / 4) ≤ j := Nat.mul_div_le j 4
        have h2 : j + 1 ≤ 4 * (j / 4 + 1) := by omega
        have h1' : (4 : ℝ) * (j / 4 : ℕ) ≤ (j : ℝ) := by exact_mod_cast h1
        have h2' : (j : ℝ) + 1 ≤ 4 * ((j / 4 : ℕ) + 1) := by exact_mod_cast h2
        have hj_hi' : s < ((j : ℝ) + 1) / 8 := by simpa [Nat.cast_add, Nat.cast_one] using hj_hi
        exact ⟨by linarith, by linarith⟩
      have hd_j := hsol.2.2 j hj400 s ⟨hj_lo, hj_hi.le⟩
      have hd_coord : HasDerivWithinAt (fun r => trajL u r h)
          (u (j / 4) * Tvec h + F_euler (trajL u s) h)
          (Icc ((j : ℝ) / 8) (((j + 1 : ℕ) : ℝ) / 8)) s := by
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using (hasDerivWithinAt_pi.mp hd_j) h
      have hd_ioi : HasDerivWithinAt (fun r => trajL u r h)
          (u (j / 4) * Tvec h + F_euler (trajL u s) h) (Ioi s) s :=
        hd_coord.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT_of_mem ⟨hj_lo, hj_hi⟩)
      simpa [throttle, hs0, hs50, hdiv4] using hd_ioi
    have hF_cont : ContinuousOn (fun s => F_euler (trajL u s) h) (Icc 0 t) := by
      have hcoord : ∀ k : Fin 6, ContinuousOn (fun s => trajL u s k) (Icc 0 t) :=
        fun k => ((continuous_apply k).comp_continuousOn hcontL).mono (Icc_subset_Icc_right ht.2)
      fin_cases h <;> simp only [F_euler, B_bilin] <;>
        exact ((continuousOn_const.mul (hcoord _)).mul (hcoord _)).add ((continuousOn_const.mul (hcoord _)).mul (hcoord _))
    have hint_h : IntervalIntegrable (fun s => throttle s * Tvec h + F_euler (trajL u s) h) volume 0 t := by
      refine ((hth_int.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 50)]; exact Icc_subset_Icc_right ht.2)).mul_const (Tvec h)).add ?_
      exact hF_cont.intervalIntegrable_of_Icc ht.1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hcont_h hderiv_h hint_h
    linarith
  have hmom_t : momentum M0 (Ω t) i j = skewOfL (trajL u t) i j := by
    simp [Ω, momentum_omegaOfL]
  have hmom_0 : momentum M0 (0 : Mat) i j = 0 := by simp [momentum]
  have hcomm_eq : ∀ s, throttle s * T0 i j - (Ω s * momentum M0 (Ω s) - momentum M0 (Ω s) * Ω s) i j =
      skewOfL (throttle s • Tvec + F_euler (trajL u s)) i j := by
    intro s
    have hc := congr_fun (congr_fun (commutator_omegaOfL (trajL u s)) i) j
    have hT := congr_fun (congr_fun skewOfL_Tvec i) j
    rw [skewOfL_add, skewOfL_smul]
    simp only [Ω, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply] at hc ⊢
    rw [← hT]
    linarith
  rw [hmom_t, hmom_0, zero_add]
  simp_rw [hcomm_eq]
  fin_cases i <;> fin_cases j <;>
    simp only [skewOfL, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      intervalIntegral.integral_zero, intervalIntegral.integral_neg]
  all_goals first
    | rfl
    | (have := hL_eq 0; simp [hsol.1] at this; linarith)
    | (have := hL_eq 1; simp [hsol.1] at this; linarith)
    | (have := hL_eq 2; simp [hsol.1] at this; linarith)
    | (have := hL_eq 3; simp [hsol.1] at this; linarith)
    | (have := hL_eq 4; simp [hsol.1] at this; linarith)
    | (have := hL_eq 5; simp [hsol.1] at this; linarith)

end

/-! ### Part 3A: Pure-Integer Fixed-Point Checker (Computable) -/

section ComputableCert

structure V6 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  x4 : Int
  x5 : Int

structure M6 where
  c0 : V6
  c1 : V6
  c2 : V6
  c3 : V6
  c4 : V6
  c5 : V6

structure J6 where
  r0_1 : Int
  r0_2 : Int
  r0_3 : Int
  r0_4 : Int
  r1_0 : Int
  r1_2 : Int
  r1_3 : Int
  r1_5 : Int
  r2_0 : Int
  r2_1 : Int
  r2_4 : Int
  r2_5 : Int
  r3_0 : Int
  r3_1 : Int
  r3_4 : Int
  r3_5 : Int
  r4_0 : Int
  r4_2 : Int
  r4_3 : Int
  r4_5 : Int
  r5_1 : Int
  r5_2 : Int
  r5_3 : Int
  r5_4 : Int

def beqV6 (a b : V6) : Bool :=
  (a.x0 == b.x0) && (a.x1 == b.x1) && (a.x2 == b.x2) && (a.x3 == b.x3) && (a.x4 == b.x4) && (a.x5 == b.x5)

def beqM6 (a b : M6) : Bool :=
  beqV6 a.c0 b.c0 && beqV6 a.c1 b.c1 && beqV6 a.c2 b.c2 && beqV6 a.c3 b.c3 && beqV6 a.c4 b.c4 && beqV6 a.c5 b.c5

def ONE_N : Nat := 1208925819614629174706176
def ONE : Int := Int.ofNat ONE_N
def H_DEN : Nat := 8
def DEN_C : Nat := 462
def DEN_B : Int := Int.ofNat (Nat.mul DEN_C ONE_N)
def DEN_0 : Int := Int.ofNat (Nat.mul 800 (Nat.mul DEN_C ONE_N))
def E_BOOT : Nat := Nat.shiftRight ONE_N 17
def DELTA_N : Nat := Nat.shiftRight ONE_N 30
def R_BALL_N : Nat := Nat.shiftRight ONE_N 37
def INV_ERR_MAX : Nat := Nat.shiftRight ONE_N 17

def Z6 : V6 := ⟨0, 0, 0, 0, 0, 0⟩
def ZM6 : M6 := ⟨Z6, Z6, Z6, Z6, Z6, Z6⟩
def I6 : M6 :=
  ⟨⟨ONE, 0, 0, 0, 0, 0⟩, ⟨0, ONE, 0, 0, 0, 0⟩, ⟨0, 0, ONE, 0, 0, 0⟩,
   ⟨0, 0, 0, ONE, 0, 0⟩, ⟨0, 0, 0, 0, ONE, 0⟩, ⟨0, 0, 0, 0, 0, ONE⟩⟩

def cdiv (a d : Nat) : Nat := Nat.div (Nat.add a (Nat.sub d 1)) d
def mulUp (a b : Nat) : Nat := cdiv (Nat.mul a b) ONE_N

def vAdd (a b : V6) : V6 :=
  ⟨Int.add a.x0 b.x0, Int.add a.x1 b.x1, Int.add a.x2 b.x2,
   Int.add a.x3 b.x3, Int.add a.x4 b.x4, Int.add a.x5 b.x5⟩

def vDiv (a : V6) (d : Int) : V6 :=
  ⟨Int.tdiv a.x0 d, Int.tdiv a.x1 d, Int.tdiv a.x2 d,
   Int.tdiv a.x3 d, Int.tdiv a.x4 d, Int.tdiv a.x5 d⟩

def maxN (a b : Nat) : Nat := if Nat.ble a b then b else a

def max6 (a0 a1 a2 a3 a4 a5 : Nat) : Nat :=
  maxN (maxN (maxN a0 a1) (maxN a2 a3)) (maxN a4 a5)

def vNorm (a : V6) : Nat :=
  max6 a.x0.natAbs a.x1.natAbs a.x2.natAbs a.x3.natAbs a.x4.natAbs a.x5.natAbs

def rowAbsSum (a0 a1 a2 a3 a4 a5 : Int) : Nat :=
  Nat.add (Nat.add (Nat.add a0.natAbs a1.natAbs) (Nat.add a2.natAbs a3.natAbs))
          (Nat.add a4.natAbs a5.natAbs)

def mNorm (A : M6) : Nat :=
  max6
    (rowAbsSum A.c0.x0 A.c1.x0 A.c2.x0 A.c3.x0 A.c4.x0 A.c5.x0)
    (rowAbsSum A.c0.x1 A.c1.x1 A.c2.x1 A.c3.x1 A.c4.x1 A.c5.x1)
    (rowAbsSum A.c0.x2 A.c1.x2 A.c2.x2 A.c3.x2 A.c4.x2 A.c5.x2)
    (rowAbsSum A.c0.x3 A.c1.x3 A.c2.x3 A.c3.x3 A.c4.x3 A.c5.x3)
    (rowAbsSum A.c0.x4 A.c1.x4 A.c2.x4 A.c3.x4 A.c4.x4 A.c5.x4)
    (rowAbsSum A.c0.x5 A.c1.x5 A.c2.x5 A.c3.x5 A.c4.x5 A.c5.x5)

def mSubINorm (A : M6) : Nat :=
  max6
    (rowAbsSum (Int.sub A.c0.x0 ONE) A.c1.x0 A.c2.x0 A.c3.x0 A.c4.x0 A.c5.x0)
    (rowAbsSum A.c0.x1 (Int.sub A.c1.x1 ONE) A.c2.x1 A.c3.x1 A.c4.x1 A.c5.x1)
    (rowAbsSum A.c0.x2 A.c1.x2 (Int.sub A.c2.x2 ONE) A.c3.x2 A.c4.x2 A.c5.x2)
    (rowAbsSum A.c0.x3 A.c1.x3 A.c2.x3 (Int.sub A.c3.x3 ONE) A.c4.x3 A.c5.x3)
    (rowAbsSum A.c0.x4 A.c1.x4 A.c2.x4 A.c3.x4 (Int.sub A.c4.x4 ONE) A.c5.x4)
    (rowAbsSum A.c0.x5 A.c1.x5 A.c2.x5 A.c3.x5 A.c4.x5 (Int.sub A.c5.x5 ONE))

def mAdd (A B : M6) : M6 :=
  ⟨vAdd A.c0 B.c0, vAdd A.c1 B.c1, vAdd A.c2 B.c2, vAdd A.c3 B.c3, vAdd A.c4 B.c4, vAdd A.c5 B.c5⟩

def mDiv (A : M6) (d : Int) : M6 :=
  ⟨vDiv A.c0 d, vDiv A.c1 d, vDiv A.c2 d, vDiv A.c3 d, vDiv A.c4 d, vDiv A.c5 d⟩

def bilinRaw (a b : V6) : V6 :=
  ⟨Int.add (Int.mul (-275) (Int.mul a.x1 b.x3)) (Int.mul (-400) (Int.mul a.x2 b.x4)),
   Int.add (Int.mul 352 (Int.mul a.x0 b.x3)) (Int.mul (-1408) (Int.mul a.x2 b.x5)),
   Int.add (Int.mul 532 (Int.mul a.x0 b.x4)) (Int.mul 1463 (Int.mul a.x1 b.x5)),
   Int.add (Int.mul (-77) (Int.mul a.x0 b.x1)) (Int.mul (-1008) (Int.mul a.x4 b.x5)),
   Int.add (Int.mul (-132) (Int.mul a.x0 b.x2)) (Int.mul 1188 (Int.mul a.x3 b.x5)),
   Int.add (Int.mul (-55) (Int.mul a.x1 b.x2)) (Int.mul (-180) (Int.mul a.x3 b.x4))⟩

def bilinSymRaw (a b : V6) : V6 :=
  ⟨Int.add (Int.mul (-275) (Int.add (Int.mul a.x1 b.x3) (Int.mul b.x1 a.x3)))
           (Int.mul (-400) (Int.add (Int.mul a.x2 b.x4) (Int.mul b.x2 a.x4))),
   Int.add (Int.mul 352 (Int.add (Int.mul a.x0 b.x3) (Int.mul b.x0 a.x3)))
           (Int.mul (-1408) (Int.add (Int.mul a.x2 b.x5) (Int.mul b.x2 a.x5))),
   Int.add (Int.mul 532 (Int.add (Int.mul a.x0 b.x4) (Int.mul b.x0 a.x4)))
           (Int.mul 1463 (Int.add (Int.mul a.x1 b.x5) (Int.mul b.x1 a.x5))),
   Int.add (Int.mul (-77) (Int.add (Int.mul a.x0 b.x1) (Int.mul b.x0 a.x1)))
           (Int.mul (-1008) (Int.add (Int.mul a.x4 b.x5) (Int.mul b.x4 a.x5))),
   Int.add (Int.mul (-132) (Int.add (Int.mul a.x0 b.x2) (Int.mul b.x0 a.x2)))
           (Int.mul 1188 (Int.add (Int.mul a.x3 b.x5) (Int.mul b.x3 a.x5))),
   Int.add (Int.mul (-55) (Int.add (Int.mul a.x1 b.x2) (Int.mul b.x1 a.x2)))
           (Int.mul (-180) (Int.add (Int.mul a.x3 b.x4) (Int.mul b.x3 a.x4)))⟩

def mkJ6 (a : V6) : J6 :=
  ⟨Int.mul (-275) a.x3, Int.mul (-400) a.x4, Int.mul (-275) a.x1, Int.mul (-400) a.x2,
   Int.mul 352 a.x3, Int.mul (-1408) a.x5, Int.mul 352 a.x0, Int.mul (-1408) a.x2,
   Int.mul 532 a.x4, Int.mul 1463 a.x5, Int.mul 532 a.x0, Int.mul 1463 a.x1,
   Int.mul (-77) a.x1, Int.mul (-77) a.x0, Int.mul (-1008) a.x5, Int.mul (-1008) a.x4,
   Int.mul (-132) a.x2, Int.mul (-132) a.x0, Int.mul 1188 a.x5, Int.mul 1188 a.x3,
   Int.mul (-55) a.x2, Int.mul (-55) a.x1, Int.mul (-180) a.x4, Int.mul (-180) a.x3⟩

def applyJVec (j : J6) (v : V6) : V6 :=
  ⟨Int.add (Int.add (Int.mul j.r0_1 v.x1) (Int.mul j.r0_2 v.x2)) (Int.add (Int.mul j.r0_3 v.x3) (Int.mul j.r0_4 v.x4)),
   Int.add (Int.add (Int.mul j.r1_0 v.x0) (Int.mul j.r1_2 v.x2)) (Int.add (Int.mul j.r1_3 v.x3) (Int.mul j.r1_5 v.x5)),
   Int.add (Int.add (Int.mul j.r2_0 v.x0) (Int.mul j.r2_1 v.x1)) (Int.add (Int.mul j.r2_4 v.x4) (Int.mul j.r2_5 v.x5)),
   Int.add (Int.add (Int.mul j.r3_0 v.x0) (Int.mul j.r3_1 v.x1)) (Int.add (Int.mul j.r3_4 v.x4) (Int.mul j.r3_5 v.x5)),
   Int.add (Int.add (Int.mul j.r4_0 v.x0) (Int.mul j.r4_2 v.x2)) (Int.add (Int.mul j.r4_3 v.x3) (Int.mul j.r4_5 v.x5)),
   Int.add (Int.add (Int.mul j.r5_1 v.x1) (Int.mul j.r5_2 v.x2)) (Int.add (Int.mul j.r5_3 v.x3) (Int.mul j.r5_4 v.x4))⟩

def applyJMat (j : J6) (M : M6) : M6 :=
  ⟨applyJVec j M.c0, applyJVec j M.c1, applyJVec j M.c2, applyJVec j M.c3, applyJVec j M.c4, applyJVec j M.c5⟩

def matVec (A : M6) (v : V6) : V6 :=
  ⟨Int.tdiv (Int.add (Int.add (Int.mul A.c0.x0 v.x0) (Int.mul A.c1.x0 v.x1))
             (Int.add (Int.add (Int.mul A.c2.x0 v.x2) (Int.mul A.c3.x0 v.x3))
                      (Int.add (Int.mul A.c4.x0 v.x4) (Int.mul A.c5.x0 v.x5)))) ONE,
   Int.tdiv (Int.add (Int.add (Int.mul A.c0.x1 v.x0) (Int.mul A.c1.x1 v.x1))
             (Int.add (Int.add (Int.mul A.c2.x1 v.x2) (Int.mul A.c3.x1 v.x3))
                      (Int.add (Int.mul A.c4.x1 v.x4) (Int.mul A.c5.x1 v.x5)))) ONE,
   Int.tdiv (Int.add (Int.add (Int.mul A.c0.x2 v.x0) (Int.mul A.c1.x2 v.x1))
             (Int.add (Int.add (Int.mul A.c2.x2 v.x2) (Int.mul A.c3.x2 v.x3))
                      (Int.add (Int.mul A.c4.x2 v.x4) (Int.mul A.c5.x2 v.x5)))) ONE,
   Int.tdiv (Int.add (Int.add (Int.mul A.c0.x3 v.x0) (Int.mul A.c1.x3 v.x1))
             (Int.add (Int.add (Int.mul A.c2.x3 v.x2) (Int.mul A.c3.x3 v.x3))
                      (Int.add (Int.mul A.c4.x3 v.x4) (Int.mul A.c5.x3 v.x5)))) ONE,
   Int.tdiv (Int.add (Int.add (Int.mul A.c0.x4 v.x0) (Int.mul A.c1.x4 v.x1))
             (Int.add (Int.add (Int.mul A.c2.x4 v.x2) (Int.mul A.c3.x4 v.x3))
                      (Int.add (Int.mul A.c4.x4 v.x4) (Int.mul A.c5.x4 v.x5)))) ONE,
   Int.tdiv (Int.add (Int.add (Int.mul A.c0.x5 v.x0) (Int.mul A.c1.x5 v.x1))
             (Int.add (Int.add (Int.mul A.c2.x5 v.x2) (Int.mul A.c3.x5 v.x3))
                      (Int.add (Int.mul A.c4.x5 v.x4) (Int.mul A.c5.x5 v.x5)))) ONE⟩

def matMul (A B : M6) : M6 :=
  ⟨matVec A B.c0, matVec A B.c1, matVec A B.c2, matVec A B.c3, matVec A B.c4, matVec A B.c5⟩

def addCol (M : M6) (fc : Nat) (g : V6) : M6 :=
  match fc with
  | 0 => ⟨vAdd M.c0 g, M.c1, M.c2, M.c3, M.c4, M.c5⟩
  | 1 => ⟨M.c0, vAdd M.c1 g, M.c2, M.c3, M.c4, M.c5⟩
  | 2 => ⟨M.c0, M.c1, vAdd M.c2 g, M.c3, M.c4, M.c5⟩
  | 3 => ⟨M.c0, M.c1, M.c2, vAdd M.c3 g, M.c4, M.c5⟩
  | 4 => ⟨M.c0, M.c1, M.c2, M.c3, vAdd M.c4 g, M.c5⟩
  | 5 => ⟨M.c0, M.c1, M.c2, M.c3, M.c4, vAdd M.c5 g⟩
  | _ => M

def expUpperFp (x : Nat) : Nat :=
  let denom := Nat.sub (Nat.mul 16 ONE_N) x
  let r0 := cdiv (Nat.mul 16 (Nat.mul ONE_N ONE_N)) denom
  let r1 := mulUp r0 r0
  let r2 := mulUp r1 r1
  let r3 := mulUp r2 r2
  mulUp r3 r3

def convSymLoop : Nat → List V6 → List V6 → V6 → V6
  | 0, _, _, acc => acc
  | 1, a :: _, _, acc => vAdd acc (bilinRaw a a)
  | n + 2, a :: as, b :: bs, acc => convSymLoop n as bs (vAdd acc (bilinSymRaw a b))
  | _, _, _, acc => acc

def taylorPLoop (n r : Nat) (revA fwdA : List V6) : List V6 :=
  match n with
  | 0 => revA
  | k + 1 =>
    let s := convSymLoop (r + 1) fwdA revA Z6
    let next := vDiv s (Int.mul (Int.ofNat (Nat.mul (r + 1) H_DEN)) DEN_B)
    taylorPLoop k (r + 1) (next :: revA) (fwdA ++ [next])

def sumV6 : List V6 → V6 → V6
  | v :: vs, acc => sumV6 vs (vAdd acc v)
  | [], acc => acc

def sumNat : List Nat → Nat → Nat
  | n :: ns, acc => sumNat ns (Nat.add acc n)
  | [], acc => acc

def tailSumAux (deg : Nat) (p : Nat) : List Nat → List Nat → Nat → Nat
  | [], _, acc => acc
  | ap :: aps, bs, acc =>
    let qLo := Nat.sub deg p
    let s := sumNat (bs.drop qLo) 0
    tailSumAux deg (p + 1) aps bs (Nat.add acc (Nat.mul ap s))

def taylorPInfo (x : V6) (uk : Int) : V6 × List V6 × List Nat × Nat × Nat :=
  let b00 := bilinRaw x x
  let a1 : V6 :=
    ⟨Int.tdiv (Int.add (Int.mul (Int.mul uk (-20)) DEN_B) (Int.mul 100 b00.x0)) DEN_0,
     Int.tdiv (Int.add (Int.mul (Int.mul uk 40) DEN_B) (Int.mul 100 b00.x1)) DEN_0,
     Int.tdiv (Int.add (Int.mul (Int.mul uk 100) DEN_B) (Int.mul 100 b00.x2)) DEN_0,
     Int.tdiv (Int.add (Int.mul (Int.mul uk 9) DEN_B) (Int.mul 100 b00.x3)) DEN_0,
     Int.tdiv (Int.add (Int.mul (Int.mul uk 25) DEN_B) (Int.mul 100 b00.x4)) DEN_0,
     Int.tdiv (Int.add (Int.mul (Int.mul uk (-5)) DEN_B) (Int.mul 100 b00.x5)) DEN_0⟩
  let revA := taylorPLoop 17 1 [a1, x] [x, a1]
  let fwdA := revA.reverse
  let aNorms := fwdA.map vNorm
  let xNext := sumV6 revA Z6
  let tail := tailSumAux 18 0 aNorms aNorms 0
  let rho := Nat.add 1368 (cdiv (Nat.mul 9 tail) (Nat.mul 2 ONE_N))
  let pb := sumNat aNorms 0
  (xNext, fwdA, aNorms, rho, pb)

def mkJList : Nat → List V6 → List J6
  | 0, _ => []
  | k + 1, a :: as => mkJ6 a :: mkJList k as
  | _, [] => []

def convJMat : List J6 → List M6 → M6 → M6
  | j :: js, m :: ms, acc => convJMat js ms (mAdd acc (applyJMat j m))
  | _, _, acc => acc

def taylorPhiLoop (n r : Nat) (js : List J6) (revW : List M6) : List M6 :=
  match n with
  | 0 => revW
  | k + 1 =>
    let s := convJMat js revW ZM6
    let next := mDiv s (Int.mul (Int.ofNat (Nat.mul (r + 1) H_DEN)) DEN_B)
    taylorPhiLoop k (r + 1) js (next :: revW)

def sumM6 : List M6 → M6 → M6
  | m :: ms, acc => sumM6 ms (mAdd acc m)
  | [], acc => acc

def taylorPhiInfo (dv : Nat) (js : List J6) (aNorms : List Nat) : M6 × Nat :=
  let revW := taylorPhiLoop dv 0 js [I6]
  let fwdW := revW.reverse
  let wNorms := fwdW.map mNorm
  let Aj := sumM6 revW ZM6
  let tail := tailSumAux dv 0 aNorms wNorms 0
  let roundTerm := Nat.mul 24 (Nat.mul dv (Nat.add dv 1))
  let sigma := Nat.add roundTerm (cdiv (Nat.mul 9 tail) ONE_N)
  (Aj, sigma)

def convJVec : List J6 → List V6 → V6 → V6
  | j :: js, v :: vs, acc => convJVec js vs (vAdd acc (applyJVec j v))
  | _, _, acc => acc

def taylorGLoop (n r : Nat) (js : List J6) (revG : List V6) : List V6 :=
  match n with
  | 0 => revG
  | k + 1 =>
    let s := convJVec js revG Z6
    let next := vDiv s (Int.mul (Int.ofNat (Nat.mul (r + 1) H_DEN)) DEN_B)
    taylorGLoop k (r + 1) js (next :: revG)

def taylorGInfo (dv : Nat) (js : List J6) (aNorms : List Nat) : V6 × Nat :=
  let g1 : V6 :=
    ⟨Int.tdiv (Int.mul ONE (-20)) 800, Int.tdiv (Int.mul ONE 40) 800,
     Int.tdiv (Int.mul ONE 100) 800, Int.tdiv (Int.mul ONE 9) 800,
     Int.tdiv (Int.mul ONE 25) 800, Int.tdiv (Int.mul ONE (-5)) 800⟩
  let revG := taylorGLoop (Nat.sub dv 1) 1 js [g1, Z6]
  let fwdG := revG.reverse
  let gNorms := fwdG.map vNorm
  let gEnd := sumV6 revG Z6
  let tail := tailSumAux dv 0 aNorms gNorms 0
  let roundTerm := Nat.mul 4 (Nat.mul dv (Nat.add dv 1))
  let tau := Nat.add roundTerm (cdiv (Nat.mul 9 tail) ONE_N)
  (gEnd, tau)

def fcOfBin (k : Nat) : Option Nat :=
  if k == 41 then some 0
  else if k == 45 then some 1
  else if k == 59 then some 2
  else if k == 63 then some 3
  else if k == 72 then some 4
  else if k == 95 then some 5
  else none

def mkEarlyUs (uBase : List Int) (jStart : Nat) : Nat → List Int
  | 0 => []
  | n + 1 => uBase.getD (Nat.div jStart 4) 0 :: mkEarlyUs uBase (jStart + 1) n

def mkLateUs (uBase : List Int) (jStart : Nat) : Nat → List (Int × Option Nat)
  | 0 => []
  | n + 1 =>
    let k := Nat.div jStart 4
    (uBase.getD k 0, fcOfBin k) :: mkLateUs uBase (jStart + 1) n

structure StepData where
  xCur : V6
  xNext : V6
  uk : Int
  Aj : M6
  rho : Nat
  sigma : Nat
  pb : Nat
  fc : Option Nat
  gEnd : V6
  tau : Nat

def buildEarlySteps : List V6 → List Int → Option (List StepData)
  | x :: xn :: xs, u :: us =>
    let (xComp, fwdA, aNorms, rho, pb) := taylorPInfo x u
    if beqV6 xComp xn then
      let js := mkJList 9 fwdA
      let (Aj, sigma) := taylorPhiInfo 9 js aNorms
      match buildEarlySteps (xn :: xs) us with
      | some rest => some (⟨x, xn, u, Aj, rho, sigma, pb, none, Z6, 0⟩ :: rest)
      | none => none
    else none
  | [_], [] => some []
  | _, _ => none

def buildLateSteps : List V6 → List (Int × Option Nat) → Option (List StepData)
  | x :: xn :: xs, (u, fc) :: us =>
    let (xComp, fwdA, aNorms, rho, pb) := taylorPInfo x u
    if beqV6 xComp xn then
      let js := mkJList 8 fwdA
      let (Aj, sigma) := taylorPhiInfo 8 js aNorms
      let (gEnd, tau) := match fc with
        | some _ => taylorGInfo 8 js aNorms
        | none => (Z6, 0)
      match buildLateSteps (xn :: xs) us with
      | some rest => some (⟨x, xn, u, Aj, rho, sigma, pb, fc, gEnd, tau⟩ :: rest)
      | none => none
    else none
  | [_], [] => some []
  | _, _ => none

def buildWBack : List StepData → M6 → M6 × List (M6 × M6)
  | [], wEnd => (wEnd, [])
  | s :: rest, wEnd =>
    let (wNext, pairs) := buildWBack rest wEnd
    let wCur := matMul wNext s.Aj
    (wCur, (wCur, wNext) :: pairs)

def checkEarlyFwd : List StepData → List (M6 × M6) → M6 → Nat → Option Nat
  | [], [], _, Z => some Z
  | s :: ss, (wCur, wNext) :: ws, M, Z =>
    let invErr := mSubINorm (matMul M wCur)
    if !(Nat.ble invErr INV_ERR_MAX) then none
    else
      let Mn := mNorm M
      let Wn := mNorm wNext
      let Ej := cdiv (Nat.mul 65536 (Nat.mul Mn Z)) (Nat.mul 65535 ONE_N)
      let xExp := cdiv (Nat.mul 9 (Nat.add s.pb E_BOOT)) H_DEN
      if Nat.ble (Nat.mul 16 ONE_N) xExp then none
      else
        let Cg := expUpperFp xExp
        let Esup := mulUp Cg (Nat.add Ej (cdiv s.rho H_DEN))
        if Nat.ble E_BOOT Esup then none
        else
          let innerA := Nat.add (Nat.add (mulUp s.sigma Ej) (cdiv (Nat.mul 9 (Nat.mul Esup Esup)) (Nat.mul 2 ONE_N))) s.rho
          let stepA := cdiv (Nat.mul Cg innerA) (Nat.mul H_DEN ONE_N)
          let Znext := Nat.add (Nat.add Z (mulUp Wn stepA)) (cdiv (Nat.mul 6 Ej) ONE_N)
          checkEarlyFwd ss ws (matMul s.Aj M) Znext
  | _, _, _, _ => none

def checkEarlyBlock (xs : List V6) (us : List Int) (wStart wEnd mStart : M6) (zIn zOut : Nat) : Bool :=
  match buildEarlySteps xs us with
  | none => false
  | some steps =>
    let (w0, ws) := buildWBack steps wEnd
    if !(beqM6 w0 wStart) then false
    else
      match checkEarlyFwd steps ws mStart zIn with
      | none => false
      | some zEnd => Nat.ble zEnd zOut

def checkLateFwd : List StepData → List (M6 × M6) → M6 → M6 → Nat → Nat → Option (M6 × Nat × Nat)
  | [], [], _, V, Z, Lz => some (V, Z, Lz)
  | s :: ss, (wCur, wNext) :: ws, M, V, Z, Lz =>
    let invErr := mSubINorm (matMul M wCur)
    if !(Nat.ble invErr INV_ERR_MAX) then none
    else
      let Mn := mNorm M
      let Wn := mNorm wNext
      let Ej := cdiv (Nat.mul 65536 (Nat.mul Mn Z)) (Nat.mul 65535 ONE_N)
      let xExp := cdiv (Nat.mul 9 (Nat.add s.pb E_BOOT)) H_DEN
      if Nat.ble (Nat.mul 16 ONE_N) xExp then none
      else
        let Cg := expUpperFp xExp
        let Esup := mulUp Cg (Nat.add Ej (cdiv s.rho H_DEN))
        if Nat.ble E_BOOT Esup then none
        else
          let innerA := Nat.add (Nat.add (mulUp s.sigma Ej) (cdiv (Nat.mul 9 (Nat.mul Esup Esup)) (Nat.mul 2 ONE_N))) s.rho
          let stepA := cdiv (Nat.mul Cg innerA) (Nat.mul H_DEN ONE_N)
          let Znext := Nat.add (Nat.add Z (mulUp Wn stepA)) (cdiv (Nat.mul 6 Ej) ONE_N)
          let Vn := mNorm V
          let Xij := cdiv (Nat.mul 65536 (Nat.mul Mn Lz)) (Nat.mul 65535 ONE_N)
          let VpXi := Nat.add Vn Xij
          let Ep0 := Nat.add Ej (mulUp VpXi DELTA_N)
          let chiDelta := match s.fc with | some _ => DELTA_N | none => 0
          let EpSup := mulUp Cg (Nat.add Ep0 (cdiv (Nat.add s.rho chiDelta) H_DEN))
          if Nat.ble E_BOOT EpSup then none
          else
            let chiH := match s.fc with | some _ => Nat.div ONE_N H_DEN | none => 0
            let Dsup := mulUp Cg (Nat.add VpXi chiH)
            let innerB := Nat.add (Nat.add (mulUp s.sigma VpXi) s.tau) (cdiv (Nat.mul 9 (Nat.mul EpSup Dsup)) ONE_N)
            let stepB := Nat.add (cdiv (Nat.mul Cg innerB) (Nat.mul H_DEN ONE_N)) 6
            let LzNext := Nat.add (Nat.add Lz (mulUp Wn stepB)) (cdiv (Nat.mul 6 Xij) ONE_N)
            let Vmul := matMul s.Aj V
            let Vnext := match s.fc with
              | some fc => addCol Vmul fc s.gEnd
              | none => Vmul
            checkLateFwd ss ws (matMul s.Aj M) Vnext Znext LzNext
  | _, _, _, _, _, _ => none

def checkLateBlock (xs : List V6) (us : List (Int × Option Nat)) (wStart wEnd mStart vStart vEnd : M6) (zIn zOut lzIn lzOut : Nat) : Bool :=
  match buildLateSteps xs us with
  | none => false
  | some steps =>
    let (w0, ws) := buildWBack steps wEnd
    if !(beqM6 w0 wStart) then false
    else
      match checkLateFwd steps ws mStart vStart zIn lzIn with
      | none => false
      | some (vFinal, zEnd, lzEnd) => beqM6 vFinal vEnd && Nat.ble zEnd zOut && Nat.ble lzEnd lzOut

def intLe (a b : Int) : Bool :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => Nat.ble m n
  | Int.negSucc _, Int.ofNat _ => true
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc m, Int.negSucc n => Nat.ble n m

def checkControlsNonneg : List Int → Bool
  | [] => true
  | u :: us => intLe 0 u && checkControlsNonneg us

def checkFinal (uBase : List Int) (xEnd : V6) (vFinal bMat : M6) (zEnd lzEnd : Nat) : Bool :=
  let baErr := Nat.add (mSubINorm (matMul bMat vFinal)) 6
  let abErr := Nat.add (mSubINorm (matMul vFinal bMat)) 6
  let bNorm := mNorm bMat
  let eps0 := Nat.add (vNorm xEnd) zEnd
  let kappa := Nat.add baErr (mulUp bNorm lzEnd)
  let selfLhs := mulUp bNorm (Nat.add eps0 R_BALL_N)
  Nat.ble (Nat.mul 2 kappa) ONE_N &&
  Nat.ble (Nat.mul 2 abErr) ONE_N &&
  Nat.ble (Nat.mul 2 selfLhs) DELTA_N &&
  checkControlsNonneg uBase &&
  intLe (Int.ofNat DELTA_N) (uBase.getD 41 0) &&
  intLe (Int.ofNat DELTA_N) (uBase.getD 45 0) &&
  intLe (Int.ofNat DELTA_N) (uBase.getD 59 0) &&
  intLe (Int.ofNat DELTA_N) (uBase.getD 63 0) &&
  intLe (Int.ofNat DELTA_N) (uBase.getD 72 0) &&
  intLe (Int.ofNat DELTA_N) (uBase.getD 95 0)

end ComputableCert

/-! ### Part 3B: Real Interpretations, Rounding, and Polynomial Soundness -/

noncomputable section Soundness

open OMA.S_mo_448773 MeasureTheory Set Metric Filter
open scoped Topology NNReal

@[local simp] lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
@[local simp] lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
@[local simp] lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
@[local simp] lemma nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
@[local simp] lemma int_add_eq (a b : Int) : Int.add a b = a + b := rfl
@[local simp] lemma int_sub_eq (a b : Int) : Int.sub a b = a - b := rfl
@[local simp] lemma int_mul_eq (a b : Int) : Int.mul a b = a * b := rfl

lemma sum_range_succ_tri (n : ℕ) :
    ∑ r ∈ Finset.range n, ((r + 1 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ihm => rw [Finset.sum_range_succ, ihm]; push_cast; ring

def ONE_R : ℝ := (ONE_N : ℝ)

lemma ONE_N_pos : 0 < ONE_N := by unfold ONE_N; decide

lemma ONE_R_pos : 0 < ONE_R := by
  unfold ONE_R ONE_N; norm_num

lemma ONE_R_ne_zero : ONE_R ≠ 0 := ONE_R_pos.ne'

def V6.get (v : V6) : Fin 6 → Int
  | ⟨0, _⟩ => v.x0
  | ⟨1, _⟩ => v.x1
  | ⟨2, _⟩ => v.x2
  | ⟨3, _⟩ => v.x3
  | ⟨4, _⟩ => v.x4
  | ⟨5, _⟩ => v.x5

def V6.toRaw (v : V6) : Vec6 := fun i => (v.get i : ℝ)

def V6.toR (v : V6) : Vec6 := fun i => (v.get i : ℝ) / ONE_R

def M6.col (A : M6) : Fin 6 → V6
  | ⟨0, _⟩ => A.c0
  | ⟨1, _⟩ => A.c1
  | ⟨2, _⟩ => A.c2
  | ⟨3, _⟩ => A.c3
  | ⟨4, _⟩ => A.c4
  | ⟨5, _⟩ => A.c5

def M6.toMat (A : M6) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun r c => ((A.col c).get r : ℝ) / ONE_R

def M6.apply (A : M6) (v : Vec6) : Vec6 := Matrix.mulVec A.toMat v

lemma beqV6_eq_true {a b : V6} (h : beqV6 a b = true) : a = b := by
  cases a; cases b
  simp only [beqV6, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  subst h0; subst h1; subst h2; subst h3; subst h4; subst h5; rfl

lemma beqM6_eq_true {a b : M6} (h : beqM6 a b = true) : a = b := by
  cases a; cases b
  simp only [beqM6, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  rw [beqV6_eq_true h0, beqV6_eq_true h1, beqV6_eq_true h2,
      beqV6_eq_true h3, beqV6_eq_true h4, beqV6_eq_true h5]

lemma maxN_eq_max (a b : Nat) : maxN a b = max a b := by
  unfold maxN
  by_cases h : a ≤ b
  · have hb : Nat.ble a b = true := Nat.ble_eq.mpr h
    simp [hb, max_eq_right h]
  · have hb : Nat.ble a b = false := by
      cases h' : Nat.ble a b
      · rfl
      · exact absurd (Nat.ble_eq.mp h') h
    simp [hb, max_eq_left (le_of_not_ge h)]

lemma le_max6_0 (a0 a1 a2 a3 a4 a5 : Nat) : a0 ≤ max6 a0 a1 a2 a3 a4 a5 := by
  simp only [max6, maxN_eq_max]; omega
lemma le_max6_1 (a0 a1 a2 a3 a4 a5 : Nat) : a1 ≤ max6 a0 a1 a2 a3 a4 a5 := by
  simp only [max6, maxN_eq_max]; omega
lemma le_max6_2 (a0 a1 a2 a3 a4 a5 : Nat) : a2 ≤ max6 a0 a1 a2 a3 a4 a5 := by
  simp only [max6, maxN_eq_max]; omega
lemma le_max6_3 (a0 a1 a2 a3 a4 a5 : Nat) : a3 ≤ max6 a0 a1 a2 a3 a4 a5 := by
  simp only [max6, maxN_eq_max]; omega
lemma le_max6_4 (a0 a1 a2 a3 a4 a5 : Nat) : a4 ≤ max6 a0 a1 a2 a3 a4 a5 := by
  simp only [max6, maxN_eq_max]; omega
lemma le_max6_5 (a0 a1 a2 a3 a4 a5 : Nat) : a5 ≤ max6 a0 a1 a2 a3 a4 a5 := by
  simp only [max6, maxN_eq_max]; omega

lemma cdiv_le (a d : Nat) (hd : 0 < d) : (a : ℝ) / (d : ℝ) ≤ (cdiv a d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_le_iff₀ hd_pos]
  have hnat : a ≤ cdiv a d * d := by
    simp only [cdiv, nat_div_eq, nat_add_eq, nat_sub_eq]
    have hdiv : d * ((a + (d - 1)) / d) + (a + (d - 1)) % d = a + (d - 1) :=
      Nat.div_add_mod (a + (d - 1)) d
    rw [mul_comm] at hdiv
    have hmod : (a + (d - 1)) % d < d := Nat.mod_lt _ hd
    omega
  exact_mod_cast hnat

lemma mulUp_le (a b : Nat) :
    ((a : ℝ) / ONE_R) * ((b : ℝ) / ONE_R) ≤ (mulUp a b : ℝ) / ONE_R := by
  have h := cdiv_le (a * b) ONE_N ONE_N_pos
  have h1 : ((a : ℝ) * (b : ℝ)) / ONE_R ≤ (mulUp a b : ℝ) := by
    unfold mulUp ONE_R
    simpa [Nat.cast_mul] using h
  have h2 := div_le_div_of_nonneg_right h1 ONE_R_pos.le
  calc ((a : ℝ) / ONE_R) * ((b : ℝ) / ONE_R)
      = ((a : ℝ) * (b : ℝ)) / ONE_R / ONE_R := by ring
    _ ≤ (mulUp a b : ℝ) / ONE_R := h2

lemma abs_tdiv_mul_sub_le (a : Int) (d : Nat) (hd : 0 < d) :
    |(d : ℝ) * (Int.tdiv a (Int.ofNat d) : ℝ) - (a : ℝ)| ≤ (d : ℝ) := by
  have hmod_eq : Int.ofNat d * Int.tdiv a (Int.ofNat d) + Int.tmod a (Int.ofNat d) = a :=
    Int.mul_tdiv_add_tmod a (Int.ofNat d)
  have hsub : (d : ℝ) * (Int.tdiv a (Int.ofNat d) : ℝ) - (a : ℝ) = -(Int.tmod a (Int.ofNat d) : ℝ) := by
    have hr : (d : ℝ) * (Int.tdiv a (Int.ofNat d) : ℝ) + (Int.tmod a (Int.ofNat d) : ℝ) = (a : ℝ) := by
      exact_mod_cast hmod_eq
    linarith
  rw [hsub, abs_neg]
  have hlt : (Int.tmod a (Int.ofNat d)).natAbs < d := by
    have h1 := Int.natAbs_tmod a (Int.ofNat d)
    have h2 : a.natAbs % d < d := Nat.mod_lt _ hd
    simpa [h1] using h2
  have hle : (Int.tmod a (Int.ofNat d)).natAbs ≤ d := Nat.le_of_lt hlt
  have habs : |(Int.tmod a (Int.ofNat d) : ℝ)| = ((Int.tmod a (Int.ofNat d)).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [habs]
  exact_mod_cast hle

lemma V6.toR_Z6 : Z6.toR = 0 := by
  ext i; fin_cases i <;> simp [Z6, V6.toR, V6.get]

lemma V6.toR_add (a b : V6) : (vAdd a b).toR = a.toR + b.toR := by
  ext i; fin_cases i <;> simp [vAdd, V6.toR, V6.get, add_div]

lemma V6.toRaw_add (a b : V6) : (vAdd a b).toRaw = a.toRaw + b.toRaw := by
  ext i; fin_cases i <;> simp [vAdd, V6.toRaw, V6.get]

lemma V6.toRaw_Z6 : Z6.toRaw = 0 := by
  ext i; fin_cases i <;> simp [Z6, V6.toRaw, V6.get]

lemma M6.apply_ZM6 (v : Vec6) : ZM6.apply v = 0 := by
  ext r; fin_cases r <;> simp [M6.apply, M6.toMat, Matrix.mulVec, dotProduct, Fin.sum_univ_six, ZM6, Z6, M6.col, V6.get]

lemma M6.apply_I6 (v : Vec6) : I6.apply v = v := by
  ext r
  have h1 : (ONE : ℝ) / ONE_R = 1 := by
    change ONE_R / ONE_R = 1
    exact div_self ONE_R_ne_zero
  fin_cases r <;>
    simp [M6.apply, M6.toMat, Matrix.mulVec, dotProduct, Fin.sum_univ_six, I6, M6.col, V6.get, h1]

lemma M6.apply_add (A B : M6) (v : Vec6) : (mAdd A B).apply v = A.apply v + B.apply v := by
  ext r
  simp only [M6.apply, M6.toMat, Matrix.mulVec, dotProduct, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  fin_cases r <;> fin_cases c <;>
    simp [mAdd, vAdd, M6.col, V6.get, add_div, add_mul]

lemma M6.apply_addCol (A : M6) (fc : Nat) (g : V6) (v : Vec6) :
    (addCol A fc g).apply v = A.apply v + (if h : fc < 6 then v ⟨fc, h⟩ • g.toR else 0) := by
  by_cases hfc : fc < 6
  · have : fc = 0 ∨ fc = 1 ∨ fc = 2 ∨ fc = 3 ∨ fc = 4 ∨ fc = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · ext r; fin_cases r <;>
          simp [addCol, M6.apply, M6.toMat, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
            M6.col, V6.get, V6.toR, vAdd, add_div] <;> ring
  · have hge : ∀ k ∈ ({0, 1, 2, 3, 4, 5} : Finset Nat), fc ≠ k := by intro k hk; fin_cases hk <;> omega
    have heq : addCol A fc g = A := by
      unfold addCol
      match fc with
      | 0 | 1 | 2 | 3 | 4 | 5 => omega
      | _ + 6 => rfl
    rw [heq, dif_neg hfc, add_zero]

lemma norm_V6_toR_le (a : V6) : ‖a.toR‖ ≤ (vNorm a : ℝ) / ONE_R := by
  rw [pi_norm_le_iff_of_nonneg (div_nonneg (Nat.cast_nonneg _) ONE_R_pos.le)]
  intro i
  rw [V6.toR, Real.norm_eq_abs, abs_div, abs_of_pos ONE_R_pos]
  refine div_le_div_of_nonneg_right ?_ ONE_R_pos.le
  have habs : |(a.get i : ℝ)| = ((a.get i).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
  rw [habs]
  exact_mod_cast (by
    fin_cases i
    · exact le_max6_0 _ _ _ _ _ _
    · exact le_max6_1 _ _ _ _ _ _
    · exact le_max6_2 _ _ _ _ _ _
    · exact le_max6_3 _ _ _ _ _ _
    · exact le_max6_4 _ _ _ _ _ _
    · exact le_max6_5 _ _ _ _ _ _ : (a.get i).natAbs ≤ vNorm a)

lemma rowAbsSum_cast (a0 a1 a2 a3 a4 a5 : Int) :
    (rowAbsSum a0 a1 a2 a3 a4 a5 : ℝ) =
      |(a0 : ℝ)| + |(a1 : ℝ)| + |(a2 : ℝ)| + |(a3 : ℝ)| + |(a4 : ℝ)| + |(a5 : ℝ)| := by
  have h : ∀ z : Int, (z.natAbs : ℝ) = |(z : ℝ)| := fun z => by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  simp only [rowAbsSum, nat_add_eq, Nat.cast_add, h]
  ring

lemma norm_M6_apply_le (A : M6) (v : Vec6) :
    ‖A.apply v‖ ≤ ((mNorm A : ℝ) / ONE_R) * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) ONE_R_pos.le) (norm_nonneg _))]
  intro r
  have hsum : |(A.apply v) r| ≤ (∑ c : Fin 6, |A.toMat r c|) * ‖v‖ := by
    simp only [M6.apply, Matrix.mulVec, dotProduct]
    calc |∑ c : Fin 6, A.toMat r c * v c|
        ≤ ∑ c : Fin 6, |A.toMat r c * v c| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c : Fin 6, |A.toMat r c| * ‖v‖ := Finset.sum_le_sum fun c _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v c) (abs_nonneg _)
      _ = (∑ c : Fin 6, |A.toMat r c|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
  rw [Real.norm_eq_abs]
  refine hsum.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hrow : ∑ c : Fin 6, |A.toMat r c| ≤ (mNorm A : ℝ) / ONE_R := by
    simp only [M6.toMat, Fin.sum_univ_six, M6.col, abs_div, abs_of_pos ONE_R_pos, ← add_div]
    refine div_le_div_of_nonneg_right ?_ ONE_R_pos.le
    fin_cases r <;> simp only [V6.get]
    · rw [← rowAbsSum_cast]; exact_mod_cast le_max6_0 _ _ _ _ _ _
    · rw [← rowAbsSum_cast]; exact_mod_cast le_max6_1 _ _ _ _ _ _
    · rw [← rowAbsSum_cast]; exact_mod_cast le_max6_2 _ _ _ _ _ _
    · rw [← rowAbsSum_cast]; exact_mod_cast le_max6_3 _ _ _ _ _ _
    · rw [← rowAbsSum_cast]; exact_mod_cast le_max6_4 _ _ _ _ _ _
    · rw [← rowAbsSum_cast]; exact_mod_cast le_max6_5 _ _ _ _ _ _
  exact hrow

lemma norm_M6_sub_I_le (A : M6) (v : Vec6) :
    ‖A.apply v - v‖ ≤ ((mSubINorm A : ℝ) / ONE_R) * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) ONE_R_pos.le) (norm_nonneg _))]
  intro r
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have hv : ∀ c : Fin 6, |v c| ≤ ‖v‖ := fun c => by simpa [Real.norm_eq_abs] using norm_le_pi_norm v c
  have h1 : (ONE : ℝ) / ONE_R = 1 := by change ONE_R / ONE_R = 1; exact div_self ONE_R_ne_zero
  have hsub : ∀ z : Int, ((Int.sub z ONE : Int) : ℝ) / ONE_R = (z : ℝ) / ONE_R - 1 := fun z => by
    rw [int_sub_eq, Int.cast_sub, sub_div, h1]
  have hterm : ∀ (z : Int) (c : Fin 6), |(z : ℝ) / ONE_R * v c| ≤ |(z : ℝ)| / ONE_R * ‖v‖ := fun z c => by
    rw [abs_mul, abs_div, abs_of_pos ONE_R_pos]
    exact mul_le_mul_of_nonneg_left (hv c) (div_nonneg (abs_nonneg _) ONE_R_pos.le)
  have h6lin : ∀ (z0 z1 z2 z3 z4 z5 : Int),
      |(z0 : ℝ) / ONE_R * v 0 + (z1 : ℝ) / ONE_R * v 1 + (z2 : ℝ) / ONE_R * v 2 +
       (z3 : ℝ) / ONE_R * v 3 + (z4 : ℝ) / ONE_R * v 4 + (z5 : ℝ) / ONE_R * v 5| ≤
      (rowAbsSum z0 z1 z2 z3 z4 z5 : ℝ) / ONE_R * ‖v‖ := by
    intro z0 z1 z2 z3 z4 z5
    rw [rowAbsSum_cast]
    have := hterm z0 0; have := hterm z1 1; have := hterm z2 2
    have := hterm z3 3; have := hterm z4 4; have := hterm z5 5
    have h6 : (|(z0 : ℝ)| + |(z1 : ℝ)| + |(z2 : ℝ)| + |(z3 : ℝ)| + |(z4 : ℝ)| + |(z5 : ℝ)|) / ONE_R * ‖v‖ =
        |(z0 : ℝ)| / ONE_R * ‖v‖ + |(z1 : ℝ)| / ONE_R * ‖v‖ + |(z2 : ℝ)| / ONE_R * ‖v‖ +
        |(z3 : ℝ)| / ONE_R * ‖v‖ + |(z4 : ℝ)| / ONE_R * ‖v‖ + |(z5 : ℝ)| / ONE_R * ‖v‖ := by ring
    linarith [abs_add_le ((z0 : ℝ) / ONE_R * v 0 + (z1 : ℝ) / ONE_R * v 1 + (z2 : ℝ) / ONE_R * v 2 +
      (z3 : ℝ) / ONE_R * v 3 + (z4 : ℝ) / ONE_R * v 4) ((z5 : ℝ) / ONE_R * v 5),
      abs_add_le ((z0 : ℝ) / ONE_R * v 0 + (z1 : ℝ) / ONE_R * v 1 + (z2 : ℝ) / ONE_R * v 2 +
      (z3 : ℝ) / ONE_R * v 3) ((z4 : ℝ) / ONE_R * v 4),
      abs_add_le ((z0 : ℝ) / ONE_R * v 0 + (z1 : ℝ) / ONE_R * v 1 + (z2 : ℝ) / ONE_R * v 2) ((z3 : ℝ) / ONE_R * v 3),
      abs_add_le ((z0 : ℝ) / ONE_R * v 0 + (z1 : ℝ) / ONE_R * v 1) ((z2 : ℝ) / ONE_R * v 2),
      abs_add_le ((z0 : ℝ) / ONE_R * v 0) ((z1 : ℝ) / ONE_R * v 1)]
  fin_cases r <;> dsimp only
  · have hdiff : (A.apply v) 0 - v 0 =
        ((Int.sub A.c0.x0 ONE : Int) : ℝ) / ONE_R * v 0 + (A.c1.x0 : ℝ) / ONE_R * v 1 +
        (A.c2.x0 : ℝ) / ONE_R * v 2 + (A.c3.x0 : ℝ) / ONE_R * v 3 +
        (A.c4.x0 : ℝ) / ONE_R * v 4 + (A.c5.x0 : ℝ) / ONE_R * v 5 := by
      simp only [M6.apply, M6.toMat, Matrix.mulVec, dotProduct, Fin.sum_univ_six, M6.col, V6.get, hsub]; ring
    rw [show (⟨0, by decide⟩ : Fin 6) = 0 from rfl, hdiff]
    exact (h6lin _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast le_max6_0 _ _ _ _ _ _) ONE_R_pos.le) (norm_nonneg _))
  · have hdiff : (A.apply v) 1 - v 1 =
        (A.c0.x1 : ℝ) / ONE_R * v 0 + ((Int.sub A.c1.x1 ONE : Int) : ℝ) / ONE_R * v 1 +
        (A.c2.x1 : ℝ) / ONE_R * v 2 + (A.c3.x1 : ℝ) / ONE_R * v 3 +
        (A.c4.x1 : ℝ) / ONE_R * v 4 + (A.c5.x1 : ℝ) / ONE_R * v 5 := by
      simp only [M6.apply, M6.toMat, Matrix.mulVec, dotProduct, Fin.sum_univ_six, M6.col, V6.get, hsub]; ring
    rw [show (⟨1, by decide⟩ : Fin 6) = 1 from rfl, hdiff]
    exact (h6lin _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast le_max6_1 _ _ _ _ _ _) ONE_R_pos.le) (norm_nonneg _))
  · have hdiff : (A.apply v) 2 - v 2 =
        (A.c0.x2 : ℝ) / ONE_R * v 0 + (A.c1.x2 : ℝ) / ONE_R * v 1 +
        ((Int.sub A.c2.x2 ONE : Int) : ℝ) / ONE_R * v 2 + (A.c3.x2 : ℝ) / ONE_R * v 3 +
        (A.c4.x2 : ℝ) / ONE_R * v 4 + (A.c5.x2 : ℝ) / ONE_R * v 5 := by
      simp only [M6.apply, M6.toMat, Matrix.mulVec, dotProduct, Fin.sum_univ_six, M6.col, V6.get, hsub]; ring
    rw [show (⟨2, by decide⟩ : Fin 6) = 2 from rfl, hdiff]
    exact (h6lin _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast le_max6_2 _ _ _ _ _ _) ONE_R_pos.le) (norm_nonneg _))
  · have hdiff : (A.apply v) 3 - v 3 =
        (A.c0.x3 : ℝ) / ONE_R * v 0 + (A.c1.x3 : ℝ) / ONE_R * v 1 +
        (A.c2.x3 : ℝ) / ONE_R * v 2 + ((Int.sub A.c3.x3 ONE : Int) : ℝ) / ONE_R * v 3 +
        (A.c4.x3 : ℝ) / ONE_R * v 4 + (A.c5.x3 : ℝ) / ONE_R * v 5 := by
      simp only [M6.apply, M6.toMat, Matrix.mulVec, dotProduct, Fin.sum_univ_six, M6.col, V6.get, hsub]; ring
    rw [show (⟨3, by decide⟩ : Fin 6) = 3 from rfl, hdiff]
    exact (h6lin _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast le_max6_3 _ _ _ _ _ _) ONE_R_pos.le) (norm_nonneg _))
  · have hdiff : (A.apply v) 4 - v 4 =
        (A.c0.x4 : ℝ) / ONE_R * v 0 + (A.c1.x4 : ℝ) / ONE_R * v 1 +
        (A.c2.x4 : ℝ) / ONE_R * v 2 + (A.c3.x4 : ℝ) / ONE_R * v 3 +
        ((Int.sub A.c4.x4 ONE : Int) : ℝ) / ONE_R * v 4 + (A.c5.x4 : ℝ) / ONE_R * v 5 := by
      simp only [M6.apply, M6.toMat, Matrix.mulVec, dotProduct, Fin.sum_univ_six, M6.col, V6.get, hsub]; ring
    rw [show (⟨4, by decide⟩ : Fin 6) = 4 from rfl, hdiff]
    exact (h6lin _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast le_max6_4 _ _ _ _ _ _) ONE_R_pos.le) (norm_nonneg _))
  · have hdiff : (A.apply v) 5 - v 5 =
        (A.c0.x5 : ℝ) / ONE_R * v 0 + (A.c1.x5 : ℝ) / ONE_R * v 1 +
        (A.c2.x5 : ℝ) / ONE_R * v 2 + (A.c3.x5 : ℝ) / ONE_R * v 3 +
        (A.c4.x5 : ℝ) / ONE_R * v 4 + ((Int.sub A.c5.x5 ONE : Int) : ℝ) / ONE_R * v 5 := by
      simp only [M6.apply, M6.toMat, Matrix.mulVec, dotProduct, Fin.sum_univ_six, M6.col, V6.get, hsub]; ring
    rw [show (⟨5, by decide⟩ : Fin 6) = 5 from rfl, hdiff]
    exact (h6lin _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast le_max6_5 _ _ _ _ _ _) ONE_R_pos.le) (norm_nonneg _))

lemma norm_matMul_sub_le (A B : M6) (v : Vec6) :
    ‖(matMul A B).apply v - A.apply (B.apply v)‖ ≤ (6 / ONE_R) * ‖v‖ := by
  have hentry : ∀ r c : Fin 6, |(matMul A B).toMat r c - (A.toMat * B.toMat) r c| ≤ 1 / ONE_R := by
    intro r c
    have hmul : (A.toMat * B.toMat) r c =
        ∑ k : Fin 6, (((A.col k).get r : ℝ) * ((B.col c).get k : ℝ)) / (ONE_R * ONE_R) := by
      simp only [Matrix.mul_apply, M6.toMat]
      refine Finset.sum_congr rfl fun k _ => ?_; ring
    rw [hmul, ← Finset.sum_div]
    have hsum_eq : (∑ k : Fin 6, ((A.col k).get r : ℝ) * ((B.col c).get k : ℝ)) =
        (((Int.add (Int.add (Int.mul (A.c0.get r) ((B.col c).x0)) (Int.mul (A.c1.get r) ((B.col c).x1)))
          (Int.add (Int.add (Int.mul (A.c2.get r) ((B.col c).x2)) (Int.mul (A.c3.get r) ((B.col c).x3)))
                   (Int.add (Int.mul (A.c4.get r) ((B.col c).x4)) (Int.mul (A.c5.get r) ((B.col c).x5))))) : Int) : ℝ) := by
      simp only [Fin.sum_univ_six, M6.col, V6.get, int_add_eq, int_mul_eq, Int.cast_add, Int.cast_mul]
      ring
    have htdiv_eq : ((matMul A B).col c).get r =
        Int.tdiv (Int.add (Int.add (Int.mul (A.c0.get r) ((B.col c).x0)) (Int.mul (A.c1.get r) ((B.col c).x1)))
          (Int.add (Int.add (Int.mul (A.c2.get r) ((B.col c).x2)) (Int.mul (A.c3.get r) ((B.col c).x3)))
                   (Int.add (Int.mul (A.c4.get r) ((B.col c).x4)) (Int.mul (A.c5.get r) ((B.col c).x5))))) ONE := by
      fin_cases r <;> fin_cases c <;> rfl
    have habs := abs_tdiv_mul_sub_le
      (Int.add (Int.add (Int.mul (A.c0.get r) ((B.col c).x0)) (Int.mul (A.c1.get r) ((B.col c).x1)))
        (Int.add (Int.add (Int.mul (A.c2.get r) ((B.col c).x2)) (Int.mul (A.c3.get r) ((B.col c).x3)))
                 (Int.add (Int.mul (A.c4.get r) ((B.col c).x4)) (Int.mul (A.c5.get r) ((B.col c).x5)))))
      ONE_N ONE_N_pos
    have hmat : (matMul A B).toMat r c - (∑ k : Fin 6, ((A.col k).get r : ℝ) * ((B.col c).get k : ℝ)) / (ONE_R * ONE_R) =
        (ONE_R * ((((matMul A B).col c).get r : Int) : ℝ) -
          (∑ k : Fin 6, ((A.col k).get r : ℝ) * ((B.col c).get k : ℝ))) / (ONE_R * ONE_R) := by
      simp only [M6.toMat]; field_simp [ONE_R_ne_zero]
    rw [hmat, hsum_eq, htdiv_eq, abs_div, abs_of_pos (mul_pos ONE_R_pos ONE_R_pos)]
    change |(ONE_N : ℝ) * _ - _| / (ONE_R * ONE_R) ≤ 1 / ONE_R
    have hdiv := div_le_div_of_nonneg_right habs (mul_pos ONE_R_pos ONE_R_pos).le
    refine hdiv.trans_eq ?_
    change ONE_R / (ONE_R * ONE_R) = 1 / ONE_R
    field_simp [ONE_R_ne_zero]
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (div_nonneg (by norm_num) ONE_R_pos.le) (norm_nonneg _))]
  intro r
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have hvec : (matMul A B).apply v - A.apply (B.apply v) =
      Matrix.mulVec ((matMul A B).toMat - A.toMat * B.toMat) v := by
    simp only [M6.apply, Matrix.mulVec_mulVec, Matrix.sub_mulVec]
  have hcomp : (matMul A B).apply v r - A.apply (B.apply v) r =
      ∑ c : Fin 6, ((matMul A B).toMat r c - (A.toMat * B.toMat) r c) * v c := by
    have := congr_fun hvec r
    simpa [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply] using this
  rw [hcomp]
  have hO := ONE_R_pos
  calc |∑ c : Fin 6, ((matMul A B).toMat r c - (A.toMat * B.toMat) r c) * v c|
      ≤ ∑ c : Fin 6, |((matMul A B).toMat r c - (A.toMat * B.toMat) r c) * v c| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c : Fin 6, (1 / ONE_R) * ‖v‖ := Finset.sum_le_sum fun c _ => by
        rw [abs_mul]
        exact mul_le_mul (hentry r c) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v c)
          (abs_nonneg _) (by positivity)
    _ = (6 / ONE_R) * ‖v‖ := by simp [Finset.sum_const]; ring

lemma norm_apply_mul_sub_I_le (A B : M6) (v : Vec6) :
    ‖A.apply (B.apply v) - v‖ ≤ (((mSubINorm (matMul A B) + 6 : Nat) : ℝ) / ONE_R) * ‖v‖ := by
  have h1 := norm_matMul_sub_le A B v
  have h2 := norm_M6_sub_I_le (matMul A B) v
  have heq : A.apply (B.apply v) - v = ((matMul A B).apply v - v) - ((matMul A B).apply v - A.apply (B.apply v)) := by
    abel
  rw [heq]
  calc ‖((matMul A B).apply v - v) - ((matMul A B).apply v - A.apply (B.apply v))‖
      ≤ ‖(matMul A B).apply v - v‖ + ‖(matMul A B).apply v - A.apply (B.apply v)‖ := norm_sub_le _ _
    _ ≤ ((mSubINorm (matMul A B) : ℝ) / ONE_R) * ‖v‖ + (6 / ONE_R) * ‖v‖ := add_le_add h2 h1
    _ = (((mSubINorm (matMul A B) + 6 : Nat) : ℝ) / ONE_R) * ‖v‖ := by push_cast; ring

lemma norm_le_of_inv_err {M W : M6} {e : Vec6}
    (hinv : mSubINorm (matMul M W) ≤ INV_ERR_MAX) :
    ‖e‖ ≤ (65536 / 65535 : ℝ) * ((mNorm M : ℝ) / ONE_R) * ‖W.apply e‖ := by
  have hMW := norm_apply_mul_sub_I_le M W e
  have hle_65536 : ((mSubINorm (matMul M W) + 6 : Nat) : ℝ) / ONE_R ≤ 1 / 65536 := by
    have hnat : (mSubINorm (matMul M W) + 6) * 65536 ≤ ONE_N := by
      have h1 : INV_ERR_MAX + 6 ≤ Nat.div ONE_N 65536 := by unfold INV_ERR_MAX ONE_N; decide
      have h2 : Nat.div ONE_N 65536 * 65536 = ONE_N := by unfold ONE_N; decide
      omega
    have hr : (((mSubINorm (matMul M W) + 6 : Nat) : ℝ) * 65536) ≤ ONE_R := by
      unfold ONE_R; exact_mod_cast hnat
    rw [div_le_div_iff₀ ONE_R_pos (by norm_num : (0 : ℝ) < 65536)]
    linarith
  have hsub : ‖M.apply (W.apply e) - e‖ ≤ (1 / 65536 : ℝ) * ‖e‖ :=
    hMW.trans (mul_le_mul_of_nonneg_right hle_65536 (norm_nonneg _))
  have htri : ‖e‖ ≤ ‖M.apply (W.apply e)‖ + ‖M.apply (W.apply e) - e‖ := by
    have : e = M.apply (W.apply e) - (M.apply (W.apply e) - e) := by abel
    conv_lhs => rw [this]
    exact norm_sub_le _ _
  have hM := norm_M6_apply_le M (W.apply e)
  linarith

/-! ### Exponential & Gronwall Bounds -/

lemma exp_le_expUpperFp (x : Nat) (hx : x < 16 * ONE_N) :
    Real.exp ((x : ℝ) / ONE_R) ≤ (expUpperFp x : ℝ) / ONE_R := by
  have hO := ONE_R_pos
  have h16x : (x : ℝ) < 16 * ONE_R := by unfold ONE_R; exact_mod_cast hx
  have hden_pos : (0 : ℝ) < 16 * ONE_R - (x : ℝ) := by linarith
  have hden_nat_pos : 0 < Nat.sub (Nat.mul 16 ONE_N) x := by simp only [nat_sub_eq, nat_mul_eq]; omega
  have hu : 1 - (x : ℝ) / (16 * ONE_R) ≤ Real.exp (-((x : ℝ) / (16 * ONE_R))) := by
    linarith [Real.add_one_le_exp (-((x : ℝ) / (16 * ONE_R)))]
  have hu_pos : 0 < 1 - (x : ℝ) / (16 * ONE_R) := by
    rw [sub_pos, div_lt_one (by positivity)]; exact h16x
  have hexp_inv : Real.exp ((x : ℝ) / (16 * ONE_R)) ≤ (1 - (x : ℝ) / (16 * ONE_R))⁻¹ := by
    rw [Real.exp_neg] at hu
    have h := inv_anti₀ hu_pos hu
    simpa [inv_inv] using h
  have hfrac : (1 - (x : ℝ) / (16 * ONE_R))⁻¹ = (16 * ONE_R) / (16 * ONE_R - (x : ℝ)) := by
    field_simp [ONE_R_ne_zero, hden_pos.ne']
  set denom := Nat.sub (Nat.mul 16 ONE_N) x
  set r0 := cdiv (Nat.mul 16 (Nat.mul ONE_N ONE_N)) denom
  set r1 := mulUp r0 r0
  set r2 := mulUp r1 r1
  set r3 := mulUp r2 r2
  have hr0 : (16 * ONE_R) / (16 * ONE_R - (x : ℝ)) ≤ (r0 : ℝ) / ONE_R := by
    have hc := cdiv_le (16 * (ONE_N * ONE_N)) denom hden_nat_pos
    have hden_cast : (denom : ℝ) = 16 * ONE_R - (x : ℝ) := by
      have : x ≤ 16 * ONE_N := Nat.le_of_lt hx
      simp only [denom, nat_sub_eq, nat_mul_eq, ONE_R, Nat.cast_sub this, Nat.cast_mul, Nat.cast_ofNat]
    rw [hden_cast] at hc
    have hc' : (16 * ONE_R * ONE_R) / (16 * ONE_R - (x : ℝ)) ≤ (r0 : ℝ) := by
      simpa [r0, nat_mul_eq, ONE_R, Nat.cast_mul, mul_assoc] using hc
    have hdiv := div_le_div_of_nonneg_right hc' ONE_R_pos.le
    calc (16 * ONE_R) / (16 * ONE_R - (x : ℝ))
        = (16 * ONE_R * ONE_R) / (16 * ONE_R - (x : ℝ)) / ONE_R := by field_simp [ONE_R_ne_zero, hden_pos.ne']
      _ ≤ (r0 : ℝ) / ONE_R := hdiv
  have hbase : Real.exp ((x : ℝ) / (16 * ONE_R)) ≤ (r0 : ℝ) / ONE_R :=
    hexp_inv.trans (hfrac ▸ hr0)
  have hr1 : ((r0 : ℝ) / ONE_R) ^ 2 ≤ (r1 : ℝ) / ONE_R := by rw [sq]; exact mulUp_le r0 r0
  have hr2 : ((r1 : ℝ) / ONE_R) ^ 2 ≤ (r2 : ℝ) / ONE_R := by rw [sq]; exact mulUp_le r1 r1
  have hr3 : ((r2 : ℝ) / ONE_R) ^ 2 ≤ (r3 : ℝ) / ONE_R := by rw [sq]; exact mulUp_le r2 r2
  have hr4 : ((r3 : ℝ) / ONE_R) ^ 2 ≤ (mulUp r3 r3 : ℝ) / ONE_R := by rw [sq]; exact mulUp_le r3 r3
  have hp16 : ((r0 : ℝ) / ONE_R) ^ 16 ≤ (mulUp r3 r3 : ℝ) / ONE_R := by
    have h0nn : 0 ≤ (r0 : ℝ) / ONE_R := div_nonneg (Nat.cast_nonneg _) ONE_R_pos.le
    have h1nn : 0 ≤ (r1 : ℝ) / ONE_R := div_nonneg (Nat.cast_nonneg _) ONE_R_pos.le
    have h2nn : 0 ≤ (r2 : ℝ) / ONE_R := div_nonneg (Nat.cast_nonneg _) ONE_R_pos.le
    have h3nn : 0 ≤ (r3 : ℝ) / ONE_R := div_nonneg (Nat.cast_nonneg _) ONE_R_pos.le
    calc ((r0 : ℝ) / ONE_R) ^ 16
        = (((((r0 : ℝ) / ONE_R) ^ 2) ^ 2) ^ 2) ^ 2 := by ring
      _ ≤ ((((r1 : ℝ) / ONE_R) ^ 2) ^ 2) ^ 2 := by gcongr
      _ ≤ (((r2 : ℝ) / ONE_R) ^ 2) ^ 2 := by gcongr
      _ ≤ ((r3 : ℝ) / ONE_R) ^ 2 := by gcongr
      _ ≤ (mulUp r3 r3 : ℝ) / ONE_R := hr4
  calc Real.exp ((x : ℝ) / ONE_R)
      = (Real.exp ((x : ℝ) / (16 * ONE_R))) ^ 16 := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ ((r0 : ℝ) / ONE_R) ^ 16 := pow_le_pow_left₀ (Real.exp_pos _).le hbase 16
    _ ≤ (mulUp r3 r3 : ℝ) / ONE_R := hp16

lemma gronwallBound_le_mul_exp {δ K ε s : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hs : 0 ≤ s) :
    gronwallBound δ K ε s ≤ Real.exp (K * s) * (δ + ε * s) := by
  by_cases hK0 : K = 0
  · subst hK0; simp [gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 hK0]
    have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    have haux : (Real.exp (K * s) - 1) / K ≤ s * Real.exp (K * s) := by
      rw [div_le_iff₀ hKpos]
      have h1 : 1 - K * s ≤ Real.exp (-(K * s)) := by linarith [Real.add_one_le_exp (-(K * s))]
      rw [Real.exp_neg] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (K * s)).le
      rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at h2
      nlinarith
    have hterm : ε / K * (Real.exp (K * s) - 1) ≤ Real.exp (K * s) * (ε * s) := by
      calc ε / K * (Real.exp (K * s) - 1)
          = ε * ((Real.exp (K * s) - 1) / K) := by ring
        _ ≤ ε * (s * Real.exp (K * s)) := mul_le_mul_of_nonneg_left haux hε
        _ = Real.exp (K * s) * (ε * s) := by ring
    nlinarith

lemma bootstrap_ode_error {e e' : ℝ → Vec6} {h K E0 rho Eboot Cg : ℝ}
    (hh : 0 ≤ h) (hK : 0 ≤ K) (hE0 : 0 ≤ E0) (hrho : 0 ≤ rho) (hEb : 0 ≤ Eboot)
    (hcont : ContinuousOn e (Icc 0 h))
    (hderiv : ∀ s ∈ Ico 0 h, HasDerivWithinAt e (e' s) (Ici s) s)
    (hinit : ‖e 0‖ ≤ E0)
    (hode : ∀ s ∈ Ico 0 h, ‖e s‖ ≤ Eboot → ‖e' s‖ ≤ (K + 9 * Eboot) * ‖e s‖ + rho)
    (hCg : Real.exp ((K + 9 * Eboot) * h) ≤ Cg)
    (hboot : Cg * (E0 + rho * h) < Eboot) :
    ∀ s ∈ Icc 0 h, ‖e s‖ ≤ Cg * (E0 + rho * h) := by
  have h1Cg : 1 ≤ Cg := (Real.one_le_exp (by positivity)).trans hCg
  have hS_empty : ∀ s ∈ Icc 0 h, ‖e s‖ < Eboot := by
    let S : Set ℝ := {s ∈ Icc 0 h | Eboot ≤ ‖e s‖}
    by_contra hnot
    push_neg at hnot
    rcases hnot with ⟨s0, hs0, hge0⟩
    have hSne : S.Nonempty := ⟨s0, hs0, hge0⟩
    have hSbdd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
    have hSclosed : IsClosed S := by
      have h1 : ContinuousOn (fun s => ‖e s‖) (Icc 0 h) := continuous_norm.comp_continuousOn hcont
      exact h1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hinf_mem : sInf S ∈ S := hSclosed.csInf_mem hSne hSbdd
    set tstar := sInf S
    have htstar_Icc : tstar ∈ Icc 0 h := hinf_mem.1
    have htstar_ge : Eboot ≤ ‖e tstar‖ := hinf_mem.2
    have hlt_before : ∀ s ∈ Ico 0 tstar, ‖e s‖ ≤ Eboot := by
      intro s hs
      have hnotS : s ∉ S := fun hS => not_lt.mpr (csInf_le hSbdd hS) hs.2
      have hsIcc : s ∈ Icc 0 h := ⟨hs.1, hs.2.le.trans htstar_Icc.2⟩
      exact le_of_lt (lt_of_not_ge fun hge => hnotS ⟨hsIcc, hge⟩)
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
      (hcont.mono (Icc_subset_Icc_right htstar_Icc.2))
      (fun s hs => hderiv s ⟨hs.1, lt_of_lt_of_le hs.2 htstar_Icc.2⟩)
      hinit
      (fun s hs => hode s ⟨hs.1, lt_of_lt_of_le hs.2 htstar_Icc.2⟩ (hlt_before s hs))
      tstar (right_mem_Icc.mpr htstar_Icc.1)
    rw [sub_zero] at hgron
    have ht0 : 0 ≤ tstar := htstar_Icc.1
    have hgron2 : ‖e tstar‖ ≤ Cg * (E0 + rho * h) := by
      calc ‖e tstar‖ ≤ gronwallBound E0 (K + 9 * Eboot) rho tstar := hgron
        _ ≤ Real.exp ((K + 9 * Eboot) * tstar) * (E0 + rho * tstar) :=
            gronwallBound_le_mul_exp hE0 (by positivity) hrho ht0
        _ ≤ Real.exp ((K + 9 * Eboot) * h) * (E0 + rho * h) := by
            refine mul_le_mul (Real.exp_le_exp.mpr ?_) ?_ (by positivity) (Real.exp_pos _).le
            · exact mul_le_mul_of_nonneg_left htstar_Icc.2 (by positivity)
            · nlinarith [htstar_Icc.2]
        _ ≤ Cg * (E0 + rho * h) := mul_le_mul_of_nonneg_right hCg (by positivity)
    linarith
  intro s hs
  have hs0 : 0 ≤ s := hs.1
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hcont hderiv hinit
    (fun r hr => hode r hr (le_of_lt (hS_empty r ⟨hr.1, hr.2.le⟩))) s hs
  rw [sub_zero] at hgron
  calc ‖e s‖ ≤ gronwallBound E0 (K + 9 * Eboot) rho s := hgron
    _ ≤ Real.exp ((K + 9 * Eboot) * s) * (E0 + rho * s) :=
        gronwallBound_le_mul_exp hE0 (by positivity) hrho hs0
    _ ≤ Real.exp ((K + 9 * Eboot) * h) * (E0 + rho * h) := by
        refine mul_le_mul (Real.exp_le_exp.mpr ?_) ?_ (by positivity) (Real.exp_pos _).le
        · exact mul_le_mul_of_nonneg_left hs.2 (by positivity)
        · nlinarith [hs.2]
    _ ≤ Cg * (E0 + rho * h) := mul_le_mul_of_nonneg_right hCg (by positivity)

/-! ### Polynomial Helpers & Exact Taylor Soundness -/

lemma bilinRaw_toRaw (a b : V6) :
    (bilinRaw a b).toRaw = ((DEN_C : ℝ) * ONE_R ^ 2) • B_bilin a.toR b.toR := by
  ext h
  fin_cases h <;>
    simp [bilinRaw, V6.toRaw, V6.toR, V6.get, B_bilin, DEN_C] <;>
    field_simp [ONE_R_ne_zero] <;> ring

lemma bilinSymRaw_toRaw (a b : V6) :
    (bilinSymRaw a b).toRaw = ((DEN_C : ℝ) * ONE_R ^ 2) • B_sym a.toR b.toR := by
  ext h
  fin_cases h <;>
    simp [bilinSymRaw, V6.toRaw, V6.toR, V6.get, B_sym, B_bilin, DEN_C] <;>
    field_simp [ONE_R_ne_zero] <;> ring

lemma applyJVec_mkJ6 (a v : V6) : applyJVec (mkJ6 a) v = bilinSymRaw a v := by
  simp only [applyJVec, mkJ6, bilinSymRaw, int_add_eq, int_mul_eq]
  congr 1 <;> ring

lemma convSymLoop_toRaw (n : Nat) : ∀ (fwd rev : List V6) (acc : V6),
    n ≤ fwd.length → n ≤ rev.length →
    (∀ i < n, rev.getD i Z6 = fwd.getD (n - 1 - i) Z6) →
    (convSymLoop n fwd rev acc).toRaw =
      acc.toRaw + ((DEN_C : ℝ) * ONE_R ^ 2) •
        ∑ i ∈ Finset.range n, B_bilin (fwd.getD i Z6).toR (fwd.getD (n - 1 - i) Z6).toR := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro fwd rev acc hfl hrl hrev
    match n with
    | 0 => simp [convSymLoop]
    | 1 =>
      cases fwd with
      | nil => simp at hfl
      | cons a as =>
        simp [convSymLoop, V6.toRaw_add, bilinRaw_toRaw]
    | m + 2 =>
      cases fwd with
      | nil => simp at hfl
      | cons a as =>
        cases rev with
        | nil => simp at hrl
        | cons b bs =>
          have hbe : b = (a :: as).getD (m + 1) Z6 := by
            have := hrev 0 (by omega)
            simpa using this
          have hrev' : ∀ i < m, bs.getD i Z6 = as.getD (m - 1 - i) Z6 := by
            intro i hi
            have h1 := hrev (i + 1) (by omega)
            have hidx : m + 2 - 1 - (i + 1) = (m - 1 - i) + 1 := by omega
            rw [hidx] at h1
            simpa only [List.getD_cons_succ] using h1
          have hrec := ih m (by omega) as bs (vAdd acc (bilinSymRaw a b))
            (by simp at hfl; omega) (by simp at hrl; omega) hrev'
          simp only [convSymLoop]
          rw [hrec, V6.toRaw_add, bilinSymRaw_toRaw]
          have hsum_split :
              ∑ i ∈ Finset.range (m + 2), B_bilin ((a :: as).getD i Z6).toR ((a :: as).getD (m + 2 - 1 - i) Z6).toR =
              B_sym a.toR b.toR + ∑ i ∈ Finset.range m, B_bilin (as.getD i Z6).toR (as.getD (m - 1 - i) Z6).toR := by
            rw [Finset.sum_range_succ', Finset.sum_range_succ]
            have hbe2 : (a :: as).getD (m + 2 - 1 - 0) Z6 = b := hbe.symm
            have h0 : m + 2 - 1 - (m + 1) = 0 := by omega
            have hmid : ∑ k ∈ Finset.range m, B_bilin ((a :: as).getD (k + 1) Z6).toR ((a :: as).getD (m + 2 - 1 - (k + 1)) Z6).toR =
                ∑ k ∈ Finset.range m, B_bilin (as.getD k Z6).toR (as.getD (m - 1 - k) Z6).toR := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have hk' : k < m := Finset.mem_range.mp hk
              have hidx : m + 2 - 1 - (k + 1) = (m - 1 - k) + 1 := by omega
              rw [hidx]; rfl
            rw [hmid, h0, hbe2, List.getD_cons_zero]
            have hm1 : (a :: as).getD (m + 1) Z6 = b := hbe.symm
            rw [hm1]
            simp only [B_sym]; abel
          rw [hsum_split, smul_add]
          abel

lemma sumV6_toR (vs : List V6) (acc : V6) :
    (sumV6 vs acc).toR = acc.toR + ∑ r ∈ Finset.range vs.length, (vs.getD r Z6).toR := by
  induction vs generalizing acc with
  | nil => simp [sumV6]
  | cons v vs ih =>
    simp only [sumV6, List.length_cons, Finset.sum_range_succ']
    rw [ih, V6.toR_add]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    abel

lemma sumM6_apply (ms : List M6) (acc : M6) (v : Vec6) :
    (sumM6 ms acc).apply v = acc.apply v + ∑ r ∈ Finset.range ms.length, (ms.getD r ZM6).apply v := by
  induction ms generalizing acc with
  | nil => simp [sumM6]
  | cons m ms ih =>
    simp only [sumM6, List.length_cons, Finset.sum_range_succ']
    rw [ih, M6.apply_add]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    abel

lemma sumNat_eq (ns : List Nat) (acc : Nat) :
    sumNat ns acc = acc + ∑ i ∈ Finset.range ns.length, ns.getD i 0 := by
  induction ns generalizing acc with
  | nil => simp [sumNat]
  | cons n ns ih =>
    simp only [sumNat, nat_add_eq, List.length_cons, Finset.sum_range_succ']
    rw [ih]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    omega

lemma sum_drop_eq (bs : List Nat) (qLo : Nat) :
    ∑ i ∈ Finset.range (bs.drop qLo).length, (bs.drop qLo).getD i 0 =
      ∑ j ∈ (Finset.range bs.length).filter (fun j => qLo ≤ j), bs.getD j 0 := by
  by_cases hq : qLo ≤ bs.length
  · have hlen : (bs.drop qLo).length = bs.length - qLo := List.length_drop
    rw [hlen]
    have hfilt : (Finset.range bs.length).filter (fun j => qLo ≤ j) = Finset.Ico qLo bs.length := by
      ext j; simp [Finset.mem_Ico]; omega
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun j _ => j - qLo) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; omega
    · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_Ico] at hj1 hj2; omega
    · intro i hi; simp only [Finset.mem_range] at hi
      exact ⟨qLo + i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; simp only [Finset.mem_Ico] at hj
      have h1 : qLo + (j - qLo) = j := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop, h1]
  · have hnil : bs.drop qLo = [] := List.drop_eq_nil_of_le (le_of_not_ge hq)
    rw [hnil]
    simp only [List.length_nil, Finset.range_zero, Finset.sum_empty]
    symm
    refine Finset.sum_eq_zero fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    omega

lemma tailSumAux_eq (deg p0 : Nat) (as bs : List Nat) (acc : Nat) :
    tailSumAux deg p0 as bs acc =
      acc + ∑ i ∈ Finset.range as.length, as.getD i 0 *
        ∑ j ∈ (Finset.range bs.length).filter (fun j => deg ≤ p0 + i + j), bs.getD j 0 := by
  induction as generalizing p0 acc with
  | nil => simp [tailSumAux]
  | cons a as ih =>
    simp only [tailSumAux, nat_add_eq, nat_sub_eq, nat_mul_eq, List.length_cons, Finset.sum_range_succ']
    rw [ih, sumNat_eq, zero_add, sum_drop_eq]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
    have hcongr1 : (Finset.range bs.length).filter (fun j => deg - p0 ≤ j) =
        (Finset.range bs.length).filter (fun j => deg ≤ p0 + j) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have hcongr2 : ∀ k, p0 + 1 + k = p0 + (k + 1) := fun k => by omega
    simp_rw [hcongr1, hcongr2]
    omega

lemma getD_map {α β : Type*} (l : List α) (f : α → β) (da : α) (db : β) {i : Nat}
    (hi : i < l.length) : (l.map f).getD i db = f (l.getD i da) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi, List.getElem_map]

lemma le_of_not_not_ble {a b : Nat} (h : ¬ (!Nat.ble a b) = true) : a ≤ b := by
  cases hb : Nat.ble a b
  · simp [hb] at h
  · exact Nat.ble_eq.mp hb

lemma lt_of_not_ble {a b : Nat} (h : ¬ Nat.ble b a = true) : a < b := by
  by_contra hge
  exact h (Nat.ble_eq.mpr (le_of_not_gt hge))

lemma getD_reverse {α : Type*} (l : List α) (d : α) {i : Nat} (hi : i < l.length) :
    l.reverse.getD i d = l.getD (l.length - 1 - i) d := by
  have hi' : i < l.reverse.length := by simpa using hi
  have h1 : l.length - 1 - i < l.length := by omega
  rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ h1, List.getElem_reverse]

lemma sum_range_reverse {α : Type*} [AddCommMonoid α] (l : List V6) (f : V6 → α) :
    ∑ i ∈ Finset.range l.reverse.length, f (l.reverse.getD i Z6) =
      ∑ i ∈ Finset.range l.length, f (l.getD i Z6) := by
  rw [List.length_reverse]
  calc ∑ i ∈ Finset.range l.length, f (l.reverse.getD i Z6)
      = ∑ i ∈ Finset.range l.length, f (l.getD (l.length - 1 - i) Z6) :=
        Finset.sum_congr rfl fun i hi => by rw [getD_reverse l Z6 (Finset.mem_range.mp hi)]
    _ = ∑ i ∈ Finset.range l.length, f (l.getD i Z6) := Finset.sum_range_reflect (fun i => f (l.getD i Z6)) l.length

lemma sum_range_reverse_M6 {α : Type*} [AddCommMonoid α] (l : List M6) (f : M6 → α) :
    ∑ i ∈ Finset.range l.reverse.length, f (l.reverse.getD i ZM6) =
      ∑ i ∈ Finset.range l.length, f (l.getD i ZM6) := by
  rw [List.length_reverse]
  calc ∑ i ∈ Finset.range l.length, f (l.reverse.getD i ZM6)
      = ∑ i ∈ Finset.range l.length, f (l.getD (l.length - 1 - i) ZM6) :=
        Finset.sum_congr rfl fun i hi => by rw [getD_reverse l ZM6 (Finset.mem_range.mp hi)]
    _ = ∑ i ∈ Finset.range l.length, f (l.getD i ZM6) := Finset.sum_range_reflect (fun i => f (l.getD i ZM6)) l.length

def evalPolyV (cs : List V6) (s : ℝ) : Vec6 :=
  ∑ r ∈ Finset.range cs.length, (8 * s) ^ r • (cs.getD r Z6).toR

def evalPolyV' (cs : List V6) (s : ℝ) : Vec6 :=
  ∑ r ∈ Finset.range (cs.length - 1), (8 * s) ^ r • (((r + 1) * 8 : ℝ) • (cs.getD (r + 1) Z6).toR)

lemma hasDerivAt_evalPolyV (cs : List V6) (s : ℝ) :
    HasDerivAt (evalPolyV cs) (evalPolyV' cs s) s := by
  cases hlen : cs.length with
  | zero =>
    have h1 : evalPolyV cs = fun _ => 0 := by ext t; simp [evalPolyV, hlen]
    have h2 : evalPolyV' cs s = 0 := by simp [evalPolyV', hlen]
    rw [h1, h2]; exact hasDerivAt_const s 0
  | succ m =>
    have hfun : evalPolyV cs = fun t => (cs.getD 0 Z6).toR +
        ∑ r ∈ Finset.range m, (8 * t) ^ (r + 1) • (cs.getD (r + 1) Z6).toR := by
      ext t; simp [evalPolyV, hlen, Finset.sum_range_succ', add_comm]
    rw [hfun]
    have hsum : HasDerivAt (fun t => ∑ r ∈ Finset.range m, (8 * t) ^ (r + 1) • (cs.getD (r + 1) Z6).toR)
        (∑ r ∈ Finset.range m, (8 * s) ^ r • (((r + 1) * 8 : ℝ) • (cs.getD (r + 1) Z6).toR)) s := by
      refine HasDerivAt.fun_sum fun r _ => ?_
      have hpow : HasDerivAt (fun t : ℝ => (8 * t) ^ (r + 1)) (((r + 1 : ℕ) : ℝ) * (8 * s) ^ r * 8) s := by
        have h1 : HasDerivAt (fun t : ℝ => 8 * t) 8 s := by simpa using (hasDerivAt_id s).const_mul 8
        simpa [Nat.add_sub_cancel] using h1.fun_pow (r + 1)
      have hsm := hpow.smul_const (cs.getD (r + 1) Z6).toR
      convert hsm using 1
      rw [smul_smul]; congr 1; push_cast; ring
    simpa [evalPolyV', hlen] using hsum.const_add (cs.getD 0 Z6).toR

lemma evalPolyV_zero (cs : List V6) (h : 0 < cs.length) :
    evalPolyV cs 0 = (cs.getD 0 Z6).toR := by
  cases hlen : cs.length with
  | zero => omega
  | succ m => simp [evalPolyV, hlen, Finset.sum_range_succ']

lemma evalPolyV_eighth (cs : List V6) :
    evalPolyV cs (1 / 8) = (sumV6 cs.reverse Z6).toR := by
  rw [sumV6_toR, V6.toR_Z6, zero_add, sum_range_reverse]
  simp [evalPolyV]

def evalPolyM (ms : List M6) (s : ℝ) (v : Vec6) : Vec6 :=
  ∑ r ∈ Finset.range ms.length, (8 * s) ^ r • (ms.getD r ZM6).apply v

def evalPolyM' (ms : List M6) (s : ℝ) (v : Vec6) : Vec6 :=
  ∑ r ∈ Finset.range (ms.length - 1), (8 * s) ^ r • (((r + 1) * 8 : ℝ) • (ms.getD (r + 1) ZM6).apply v)

lemma hasDerivAt_evalPolyM (ms : List M6) (v : Vec6) (s : ℝ) :
    HasDerivAt (fun t => evalPolyM ms t v) (evalPolyM' ms s v) s := by
  cases hlen : ms.length with
  | zero =>
    have h1 : (fun t => evalPolyM ms t v) = fun _ => 0 := by ext t; simp [evalPolyM, hlen]
    have h2 : evalPolyM' ms s v = 0 := by simp [evalPolyM', hlen]
    rw [h1, h2]; exact hasDerivAt_const s 0
  | succ m =>
    have hfun : (fun t => evalPolyM ms t v) = fun t => (ms.getD 0 ZM6).apply v +
        ∑ r ∈ Finset.range m, (8 * t) ^ (r + 1) • (ms.getD (r + 1) ZM6).apply v := by
      ext t; simp [evalPolyM, hlen, Finset.sum_range_succ', add_comm]
    rw [hfun]
    have hsum : HasDerivAt (fun t => ∑ r ∈ Finset.range m, (8 * t) ^ (r + 1) • (ms.getD (r + 1) ZM6).apply v)
        (∑ r ∈ Finset.range m, (8 * s) ^ r • (((r + 1) * 8 : ℝ) • (ms.getD (r + 1) ZM6).apply v)) s := by
      refine HasDerivAt.fun_sum fun r _ => ?_
      have hpow : HasDerivAt (fun t : ℝ => (8 * t) ^ (r + 1)) (((r + 1 : ℕ) : ℝ) * (8 * s) ^ r * 8) s := by
        have h1 : HasDerivAt (fun t : ℝ => 8 * t) 8 s := by simpa using (hasDerivAt_id s).const_mul 8
        simpa [Nat.add_sub_cancel] using h1.fun_pow (r + 1)
      have hsm := hpow.smul_const ((ms.getD (r + 1) ZM6).apply v)
      convert hsm using 1
      rw [smul_smul]; congr 1; push_cast; ring
    simpa [evalPolyM', hlen] using hsum.const_add ((ms.getD 0 ZM6).apply v)

lemma evalPolyM_zero (ms : List M6) (v : Vec6) (h : 0 < ms.length) :
    evalPolyM ms 0 v = (ms.getD 0 ZM6).apply v := by
  cases hlen : ms.length with
  | zero => omega
  | succ m => simp [evalPolyM, hlen, Finset.sum_range_succ']

lemma evalPolyM_eighth (ms : List M6) (v : Vec6) :
    evalPolyM ms (1 / 8) v = (sumM6 ms.reverse ZM6).apply v := by
  rw [sumM6_apply, M6.apply_ZM6, zero_add, sum_range_reverse_M6 ms (fun M => M.apply v)]
  simp [evalPolyM]

/-! ### Exact Soundness of `taylorPInfo`, `taylorPhiInfo`, `taylorGInfo` -/

lemma taylorPLoop_inv (n : Nat) : ∀ (r : Nat) (revA fwdA : List V6),
    fwdA = revA.reverse → fwdA.length = r + 1 →
    (∀ k, 1 ≤ k → k < r →
      ‖(((k + 1 : ℕ) : ℝ) * 8) • (fwdA.getD (k + 1) Z6).toR -
        ∑ p ∈ Finset.range (k + 1), B_bilin (fwdA.getD p Z6).toR (fwdA.getD (k - p) Z6).toR‖ ≤
      (((k + 1 : ℕ) : ℝ) * 8) / ONE_R) →
    let res := taylorPLoop n r revA fwdA
    res.length = r + n + 1 ∧
    (∀ k < r + 1, res.reverse.getD k Z6 = fwdA.getD k Z6) ∧
    (∀ k, 1 ≤ k → k < r + n →
      ‖(((k + 1 : ℕ) : ℝ) * 8) • (res.reverse.getD (k + 1) Z6).toR -
        ∑ p ∈ Finset.range (k + 1), B_bilin (res.reverse.getD p Z6).toR (res.reverse.getD (k - p) Z6).toR‖ ≤
      (((k + 1 : ℕ) : ℝ) * 8) / ONE_R) := by
  induction n with
  | zero =>
    intro r revA fwdA hrev hlen hinv
    simp only [taylorPLoop]
    refine ⟨by rw [← List.length_reverse, ← hrev, hlen], fun k _ => by rw [← hrev], ?_⟩
    simpa [← hrev] using hinv
  | succ m ih =>
    intro r revA fwdA hrev hlen hinv
    simp only [taylorPLoop]
    set s := convSymLoop (r + 1) fwdA revA Z6
    set dNat := (r + 1) * H_DEN * (DEN_C * ONE_N)
    set next := vDiv s (Int.mul (Int.ofNat (Nat.mul (r + 1) H_DEN)) DEN_B)
    have hrev' : fwdA ++ [next] = (next :: revA).reverse := by simp [hrev]
    have hlen' : (fwdA ++ [next]).length = (r + 1) + 1 := by simp [hlen]
    have hget_old : ∀ k < r + 1, (fwdA ++ [next]).getD k Z6 = fwdA.getD k Z6 := by
      intro k hk
      rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega), List.getD_eq_getElem _ _ (by omega),
          List.getElem_append_left (by omega)]
    have hget_new : (fwdA ++ [next]).getD (r + 1) Z6 = next := by
      rw [List.getD_eq_getElem _ _ (by simp [hlen]), List.getElem_append_right (by omega)]
      simp [hlen]
    have hs_raw : s.toRaw = ((DEN_C : ℝ) * ONE_R ^ 2) •
        ∑ p ∈ Finset.range (r + 1), B_bilin (fwdA.getD p Z6).toR (fwdA.getD (r - p) Z6).toR := by
      have h := convSymLoop_toRaw (r + 1) fwdA revA Z6 (by omega)
        (by rw [← List.length_reverse, ← hrev, hlen]) (fun i hi => by
          have h2 := getD_reverse fwdA Z6 (i := i) (by omega)
          rw [hlen] at h2
          conv_lhs at h2 => rw [hrev, List.reverse_reverse]
          simpa [Nat.add_sub_cancel] using h2)
      simpa [s, V6.toRaw_Z6, Nat.add_sub_cancel] using h
    have hnext_bound :
        ‖(((r + 1 : ℕ) : ℝ) * 8) • next.toR -
          ∑ p ∈ Finset.range (r + 1), B_bilin (fwdA.getD p Z6).toR (fwdA.getD (r - p) Z6).toR‖ ≤
        (((r + 1 : ℕ) : ℝ) * 8) / ONE_R := by
      rw [pi_norm_le_iff_of_nonneg (div_nonneg (by positivity) ONE_R_pos.le)]
      intro h
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
      have hd_pos : 0 < dNat := by unfold dNat H_DEN DEN_C; have := ONE_N_pos; positivity
      have hd_eq : Int.mul (Int.ofNat (Nat.mul (r + 1) H_DEN)) DEN_B = Int.ofNat dNat := by
        unfold dNat DEN_B; rfl
      have hcoord : next.get h = Int.tdiv (s.get h) (Int.ofNat dNat) := by
        fin_cases h <;> simp only [next, vDiv, V6.get, hd_eq]
      have habs := abs_tdiv_mul_sub_le (s.get h) dNat hd_pos
      have hdR : (dNat : ℝ) = (((r + 1 : ℕ) : ℝ) * 8) * ((DEN_C : ℝ) * ONE_R) := by
        unfold dNat H_DEN DEN_C ONE_R; push_cast; ring
      have hO := ONE_R_pos
      have hdenom_pos : 0 < (DEN_C : ℝ) * ONE_R ^ 2 := by unfold DEN_C; positivity
      have hs_h : (s.get h : ℝ) = ((DEN_C : ℝ) * ONE_R ^ 2) *
          (∑ p ∈ Finset.range (r + 1), B_bilin (fwdA.getD p Z6).toR (fwdA.getD (r - p) Z6).toR) h := by
        have := congr_fun hs_raw h
        simpa [V6.toRaw, Pi.smul_apply, smul_eq_mul] using this
      have heq : (((r + 1 : ℕ) : ℝ) * 8) * next.toR h -
          (∑ p ∈ Finset.range (r + 1), B_bilin (fwdA.getD p Z6).toR (fwdA.getD (r - p) Z6).toR) h =
          ((dNat : ℝ) * (Int.tdiv (s.get h) (Int.ofNat dNat) : ℝ) - (s.get h : ℝ)) / ((DEN_C : ℝ) * ONE_R ^ 2) := by
        rw [V6.toR, hcoord, hs_h, hdR]
        field_simp [ONE_R_ne_zero, (show (DEN_C : ℝ) ≠ 0 by unfold DEN_C; norm_num)]
      rw [heq, abs_div, abs_of_pos hdenom_pos]
      calc |(dNat : ℝ) * (Int.tdiv (s.get h) (Int.ofNat dNat) : ℝ) - (s.get h : ℝ)| / ((DEN_C : ℝ) * ONE_R ^ 2)
          ≤ (dNat : ℝ) / ((DEN_C : ℝ) * ONE_R ^ 2) := div_le_div_of_nonneg_right habs hdenom_pos.le
        _ = (((r + 1 : ℕ) : ℝ) * 8) / ONE_R := by
            rw [hdR]; field_simp [ONE_R_ne_zero, (show (DEN_C : ℝ) ≠ 0 by unfold DEN_C; norm_num)]
    have hinv' : ∀ k, 1 ≤ k → k < r + 1 →
        ‖(((k + 1 : ℕ) : ℝ) * 8) • ((fwdA ++ [next]).getD (k + 1) Z6).toR -
          ∑ p ∈ Finset.range (k + 1), B_bilin ((fwdA ++ [next]).getD p Z6).toR ((fwdA ++ [next]).getD (k - p) Z6).toR‖ ≤
        (((k + 1 : ℕ) : ℝ) * 8) / ONE_R := by
      intro k hk1 hkr
      by_cases hlt : k < r
      · rw [hget_old (k + 1) (by omega)]
        have hsum_eq : ∑ p ∈ Finset.range (k + 1), B_bilin ((fwdA ++ [next]).getD p Z6).toR ((fwdA ++ [next]).getD (k - p) Z6).toR =
            ∑ p ∈ Finset.range (k + 1), B_bilin (fwdA.getD p Z6).toR (fwdA.getD (k - p) Z6).toR :=
          Finset.sum_congr rfl fun p hp => by
            have hp' : p < k + 1 := Finset.mem_range.mp hp
            rw [hget_old p (by omega), hget_old (k - p) (by omega)]
        rw [hsum_eq]
        exact hinv k hk1 hlt
      · have hkeq : k = r := by omega
        rw [hkeq, hget_new]
        have hsum_eq : ∑ p ∈ Finset.range (r + 1), B_bilin ((fwdA ++ [next]).getD p Z6).toR ((fwdA ++ [next]).getD (r - p) Z6).toR =
            ∑ p ∈ Finset.range (r + 1), B_bilin (fwdA.getD p Z6).toR (fwdA.getD (r - p) Z6).toR :=
          Finset.sum_congr rfl fun p hp => by
            have hp' : p < r + 1 := Finset.mem_range.mp hp
            rw [hget_old p (by omega), hget_old (r - p) (by omega)]
        rw [hsum_eq]
        exact hnext_bound
    have hrec := ih (r + 1) (next :: revA) (fwdA ++ [next]) hrev' hlen' hinv'
    refine ⟨by omega, fun k hk => ?_, fun k hk1 hkr => hrec.2.2 k hk1 (by omega)⟩
    rw [hrec.2.1 k (by omega), hget_old k hk]

private lemma tdiv_a1_coord (uk cT b0 : Int) (tVal fVal : ℝ)
    (ht : (cT : ℝ) / 100 = tVal)
    (hb0 : (b0 : ℝ) = ((DEN_C : ℝ) * ONE_R ^ 2) * fVal) :
    |8 * (((Int.tdiv (Int.add (Int.mul (Int.mul uk cT) DEN_B) (Int.mul 100 b0)) DEN_0 : Int) : ℝ) / ONE_R) -
      ((uk : ℝ) / ONE_R * tVal + fVal)| ≤ 8 / ONE_R := by
  have hO := ONE_R_pos
  have hd_pos : 0 < 800 * (DEN_C * ONE_N) := by unfold DEN_C ONE_N; decide
  have hden0 : DEN_0 = Int.ofNat (800 * (DEN_C * ONE_N)) := rfl
  have hdenom_pos : 0 < 100 * ((DEN_C : ℝ) * ONE_R ^ 2) := by unfold DEN_C; positivity
  set num := Int.add (Int.mul (Int.mul uk cT) DEN_B) (Int.mul 100 b0)
  have habs := abs_tdiv_mul_sub_le num (800 * (DEN_C * ONE_N)) hd_pos
  have hnumR : (num : ℝ) = ((uk : ℝ) * (cT : ℝ)) * ((DEN_C : ℝ) * ONE_R) +
      100 * (((DEN_C : ℝ) * ONE_R ^ 2) * fVal) := by
    simp only [num, DEN_B, ONE_R, int_add_eq, int_mul_eq, nat_mul_eq, Int.ofNat_eq_natCast]
    push_cast
    rw [hb0]
    unfold ONE_R; ring
  have hDc : (DEN_C : ℝ) ≠ 0 := by unfold DEN_C; norm_num
  have hON : (ONE_N : ℝ) ≠ 0 := ONE_R_ne_zero
  have heq : 8 * (((Int.tdiv num DEN_0 : Int) : ℝ) / ONE_R) - ((uk : ℝ) / ONE_R * tVal + fVal) =
      (((800 * (DEN_C * ONE_N) : Nat) : ℝ) * ((Int.tdiv num (Int.ofNat (800 * (DEN_C * ONE_N))) : Int) : ℝ) -
        (num : ℝ)) / (100 * ((DEN_C : ℝ) * ONE_R ^ 2)) := by
    rw [hden0, ← ht, hnumR]
    simp only [ONE_R, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hON, hDc]
    ring
  rw [heq, abs_div, abs_of_pos hdenom_pos]
  refine (div_le_div_of_nonneg_right habs hdenom_pos.le).trans_eq ?_
  simp only [ONE_R, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hON, hDc]
  ring

lemma taylorPInfo_sound (x : V6) (uk : Int) :
    let (xNext, fwdA, aNorms, rho, pb) := taylorPInfo x uk
    fwdA.length = 19 ∧ aNorms = fwdA.map vNorm ∧
    evalPolyV fwdA 0 = x.toR ∧
    evalPolyV fwdA (1 / 8) = xNext.toR ∧
    (∀ s ∈ Icc (0 : ℝ) (1 / 8), ‖evalPolyV fwdA s‖ ≤ (pb : ℝ) / ONE_R) ∧
    (∀ s ∈ Icc (0 : ℝ) (1 / 8),
      ‖evalPolyV' fwdA s - (((uk : ℝ) / ONE_R) • Tvec + F_euler (evalPolyV fwdA s))‖ ≤ (rho : ℝ) / ONE_R) := by
  simp only [taylorPInfo]
  set b00 := bilinRaw x x
  set a1 : V6 :=
    ⟨Int.tdiv (Int.add (Int.mul (Int.mul uk (-20)) DEN_B) (Int.mul 100 b00.x0)) DEN_0,
     Int.tdiv (Int.add (Int.mul (Int.mul uk 40) DEN_B) (Int.mul 100 b00.x1)) DEN_0,
     Int.tdiv (Int.add (Int.mul (Int.mul uk 100) DEN_B) (Int.mul 100 b00.x2)) DEN_0,
     Int.tdiv (Int.add (Int.mul (Int.mul uk 9) DEN_B) (Int.mul 100 b00.x3)) DEN_0,
     Int.tdiv (Int.add (Int.mul (Int.mul uk 25) DEN_B) (Int.mul 100 b00.x4)) DEN_0,
     Int.tdiv (Int.add (Int.mul (Int.mul uk (-5)) DEN_B) (Int.mul 100 b00.x5)) DEN_0⟩
  have hloop0 := taylorPLoop_inv 17 1 [a1, x] [x, a1] rfl rfl (fun k hk1 hlt => by omega)
  generalize hrevA : taylorPLoop 17 1 [a1, x] [x, a1] = revA at hloop0 ⊢
  set fwdA := revA.reverse
  have hlen : fwdA.length = 19 := by simp [fwdA, hloop0.1]
  have ha0 : fwdA.getD 0 Z6 = x := by simpa [fwdA] using hloop0.2.1 0 (by omega)
  have ha1 : fwdA.getD 1 Z6 = a1 := by simpa [fwdA] using hloop0.2.1 1 (by omega)
  have h0_bound : ‖(8 : ℝ) • a1.toR - (((uk : ℝ) / ONE_R) • Tvec + F_euler x.toR)‖ ≤ 8 / ONE_R := by
    have hO := ONE_R_pos
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro h
    rw [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Real.norm_eq_abs]
    have hb00_h : (b00.get h : ℝ) = ((DEN_C : ℝ) * ONE_R ^ 2) * F_euler x.toR h := by
      have := congr_fun (bilinRaw_toRaw x x) h
      simpa [b00, V6.toRaw, F_euler, Pi.smul_apply, smul_eq_mul] using this
    fin_cases h
    · simpa [a1, V6.toR, V6.get] using tdiv_a1_coord uk (-20) b00.x0 (Tvec 0) (F_euler x.toR 0) (by simp [Tvec]; norm_num) hb00_h
    · simpa [a1, V6.toR, V6.get] using tdiv_a1_coord uk 40 b00.x1 (Tvec 1) (F_euler x.toR 1) (by simp [Tvec]; norm_num) hb00_h
    · simpa [a1, V6.toR, V6.get] using tdiv_a1_coord uk 100 b00.x2 (Tvec 2) (F_euler x.toR 2) (by simp [Tvec]) hb00_h
    · simpa [a1, V6.toR, V6.get] using tdiv_a1_coord uk 9 b00.x3 (Tvec 3) (F_euler x.toR 3) (by simp [Tvec]) hb00_h
    · simpa [a1, V6.toR, V6.get] using tdiv_a1_coord uk 25 b00.x4 (Tvec 4) (F_euler x.toR 4) (by simp [Tvec]; norm_num) hb00_h
    · simpa [a1, V6.toR, V6.get] using tdiv_a1_coord uk (-5) b00.x5 (Tvec 5) (F_euler x.toR 5) (by simp [Tvec]; norm_num) hb00_h
  refine ⟨hlen, trivial, ?_, ?_, ?_, ?_⟩
  · rw [evalPolyV_zero fwdA (by omega), ha0]
  · rw [evalPolyV_eighth, show fwdA.reverse = revA by simp [fwdA]]
  · intro s hs
    have h8s : 0 ≤ 8 * s ∧ 8 * s ≤ 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    calc ‖evalPolyV fwdA s‖
        ≤ ∑ r ∈ Finset.range fwdA.length, ‖(8 * s) ^ r • (fwdA.getD r Z6).toR‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Finset.range fwdA.length, (vNorm (fwdA.getD r Z6) : ℝ) / ONE_R := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h8s.1 _)]
          calc (8 * s) ^ r * ‖(fwdA.getD r Z6).toR‖
              ≤ 1 * ((vNorm (fwdA.getD r Z6) : ℝ) / ONE_R) :=
                mul_le_mul (pow_le_one₀ h8s.1 h8s.2) (norm_V6_toR_le _) (norm_nonneg _) zero_le_one
            _ = (vNorm (fwdA.getD r Z6) : ℝ) / ONE_R := one_mul _
      _ = (sumNat (fwdA.map vNorm) 0 : ℝ) / ONE_R := by
          rw [sumNat_eq, zero_add, List.length_map, ← Finset.sum_div, Nat.cast_sum]
          congr 1; refine Finset.sum_congr rfl fun r hr => ?_
          have hr' : r < fwdA.length := Finset.mem_range.mp hr
          rw [getD_map fwdA vNorm Z6 0 hr']
  · intro s hs
    have h8s : 0 ≤ 8 * s ∧ 8 * s ≤ 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    -- Expand F_euler (evalPolyV fwdA s) as double sum
    have hF_exp : F_euler (evalPolyV fwdA s) =
        ∑ p ∈ Finset.range 19, ∑ q ∈ Finset.range 19,
          (8 * s) ^ (p + q) • B_bilin (fwdA.getD p Z6).toR (fwdA.getD q Z6).toR := by
      unfold F_euler evalPolyV
      rw [hlen]
      have hleft : ∀ (S : Finset ℕ) (f : ℕ → Vec6) (b : Vec6),
          B_bilin (∑ p ∈ S, f p) b = ∑ p ∈ S, B_bilin (f p) b := by
        intro S f b
        induction S using Finset.induction_on with
        | empty => ext h; fin_cases h <;> simp [B_bilin]
        | insert a s ha ih => simp [Finset.sum_insert ha, B_bilin_add_left, ih]
      have hright : ∀ (S : Finset ℕ) (a : Vec6) (f : ℕ → Vec6),
          B_bilin a (∑ q ∈ S, f q) = ∑ q ∈ S, B_bilin a (f q) := by
        intro S a f
        induction S using Finset.induction_on with
        | empty => ext h; fin_cases h <;> simp [B_bilin]
        | insert a' s ha ih => simp [Finset.sum_insert ha, B_bilin_add_right, ih]
      rw [hleft]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hright]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [B_bilin_smul_left, B_bilin_smul_right, smul_smul, pow_add]
    -- Split double sum into p+q < 18 and 18 <= p+q
    let term (p q : ℕ) : Vec6 := (8 * s) ^ (p + q) • B_bilin (fwdA.getD p Z6).toR (fwdA.getD q Z6).toR
    have hsplit : ∑ p ∈ Finset.range 19, ∑ q ∈ Finset.range 19, term p q =
        (∑ r ∈ Finset.range 18, (8 * s) ^ r • ∑ p ∈ Finset.range (r + 1), B_bilin (fwdA.getD p Z6).toR (fwdA.getD (r - p) Z6).toR) +
        (∑ p ∈ Finset.range 19, ∑ q ∈ (Finset.range 19).filter (fun q => 18 ≤ p + q), term p q) := by
      have hpart : ∀ p ∈ Finset.range 19, ∑ q ∈ Finset.range 19, term p q =
          (∑ q ∈ (Finset.range 19).filter (fun q => p + q < 18), term p q) +
          (∑ q ∈ (Finset.range 19).filter (fun q => 18 ≤ p + q), term p q) := by
        intro p _
        have := (Finset.sum_filter_add_sum_filter_not (Finset.range 19) (fun q => p + q < 18) (term p)).symm
        simpa only [not_lt] using this
      rw [Finset.sum_congr rfl hpart, Finset.sum_add_distrib]
      congr 1
      have hlow : ∑ x ∈ (Finset.range 19).sigma (fun p => (Finset.range 19).filter (fun q => p + q < 18)), term x.1 x.2 =
          ∑ x ∈ (Finset.range 18).sigma (fun r => Finset.range (r + 1)), term x.2 (x.1 - x.2) := by
        refine Finset.sum_bij (fun x _ => ⟨x.1 + x.2, x.1⟩) ?_ ?_ ?_ ?_
        · intro x hx; simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hx ⊢; omega
        · intro x1 hx1 x2 hx2 heq
          rcases x1 with ⟨p1, q1⟩; rcases x2 with ⟨p2, q2⟩
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq ⊢
          exact ⟨by omega, by omega⟩
        · intro y hy; rcases y with ⟨r, p⟩
          simp only [Finset.mem_sigma, Finset.mem_range] at hy
          refine ⟨⟨p, r - p⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range]; omega
          · simp only [Sigma.mk.inj_iff, heq_eq_eq]; exact ⟨by omega, trivial⟩
        · intro x _; dsimp; congr 1; omega
      rw [Finset.sum_sigma', hlow, ← Finset.sum_sigma' (Finset.range 18) (fun r => Finset.range (r + 1)) (fun r p => term p (r - p))]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' : p < r + 1 := Finset.mem_range.mp hp
      simp [term, Nat.add_sub_cancel' (by omega : p ≤ r)]
    have hdiff_eq : evalPolyV' fwdA s - (((uk : ℝ) / ONE_R) • Tvec + F_euler (evalPolyV fwdA s)) =
        (∑ r ∈ Finset.range 18, (8 * s) ^ r •
          ((((r + 1 : ℕ) : ℝ) * 8) • (fwdA.getD (r + 1) Z6).toR -
            (if r = 0 then ((uk : ℝ) / ONE_R) • Tvec + F_euler x.toR
             else ∑ p ∈ Finset.range (r + 1), B_bilin (fwdA.getD p Z6).toR (fwdA.getD (r - p) Z6).toR))) -
        (∑ p ∈ Finset.range 19, ∑ q ∈ (Finset.range 19).filter (fun q => 18 ≤ p + q), term p q) := by
      rw [hF_exp, hsplit]
      unfold evalPolyV'
      rw [hlen]
      have h18 : (19 : Nat) - 1 = 18 := rfl
      rw [h18]
      have hr0 : ∑ r ∈ Finset.range 18, (8 * s) ^ r •
          (if r = 0 then ((uk : ℝ) / ONE_R) • Tvec + F_euler x.toR
           else ∑ p ∈ Finset.range (r + 1), B_bilin (fwdA.getD p Z6).toR (fwdA.getD (r - p) Z6).toR) =
          ((uk : ℝ) / ONE_R) • Tvec +
            ∑ r ∈ Finset.range 18, (8 * s) ^ r • ∑ p ∈ Finset.range (r + 1), B_bilin (fwdA.getD p Z6).toR (fwdA.getD (r - p) Z6).toR := by
        conv_lhs => rw [Finset.sum_range_succ']
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [↓reduceIte, pow_zero, one_smul, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ite_false, Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self, ha0, F_euler]
        abel
      simp_rw [smul_sub, Finset.sum_sub_distrib, hr0]
      push_cast
      abel
    rw [hdiff_eq]
    have hlow_norm : ‖∑ r ∈ Finset.range 18, (8 * s) ^ r •
          ((((r + 1 : ℕ) : ℝ) * 8) • (fwdA.getD (r + 1) Z6).toR -
            (if r = 0 then ((uk : ℝ) / ONE_R) • Tvec + F_euler x.toR
             else ∑ p ∈ Finset.range (r + 1), B_bilin (fwdA.getD p Z6).toR (fwdA.getD (r - p) Z6).toR))‖ ≤
        (1368 : ℝ) / ONE_R := by
      calc _ ≤ ∑ r ∈ Finset.range 18, ‖(8 * s) ^ r •
            ((((r + 1 : ℕ) : ℝ) * 8) • (fwdA.getD (r + 1) Z6).toR -
              (if r = 0 then ((uk : ℝ) / ONE_R) • Tvec + F_euler x.toR
               else ∑ p ∈ Finset.range (r + 1), B_bilin (fwdA.getD p Z6).toR (fwdA.getD (r - p) Z6).toR))‖ := norm_sum_le _ _
        _ ≤ ∑ r ∈ Finset.range 18, (((r + 1 : ℕ) : ℝ) * 8) / ONE_R := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hr18 : r < 18 := Finset.mem_range.mp hr
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h8s.1 _)]
            calc (8 * s) ^ r * _ ≤ 1 * ((((r + 1 : ℕ) : ℝ) * 8) / ONE_R) := by
                  refine mul_le_mul (pow_le_one₀ h8s.1 h8s.2) ?_ (norm_nonneg _) zero_le_one
                  by_cases hr0 : r = 0
                  · subst hr0; rw [ha1]; simpa using h0_bound
                  · simp only [hr0, ↓reduceIte]
                    exact hloop0.2.2 r (by omega) (by omega)
              _ = (((r + 1 : ℕ) : ℝ) * 8) / ONE_R := one_mul _
        _ = (1368 : ℝ) / ONE_R := by
            rw [← Finset.sum_div]
            congr 1
            have : ∑ r ∈ Finset.range 18, (((r + 1 : ℕ) : ℝ) * 8) = 1368 := by
              norm_num [Finset.sum_range_succ]
            exact this
    have htail_norm : ‖∑ p ∈ Finset.range 19, ∑ q ∈ (Finset.range 19).filter (fun q => 18 ≤ p + q), term p q‖ ≤
        (cdiv (Nat.mul 9 (tailSumAux 18 0 (fwdA.map vNorm) (fwdA.map vNorm) 0)) (Nat.mul 2 ONE_N) : ℝ) / ONE_R := by
      have hstep1 : ‖∑ p ∈ Finset.range 19, ∑ q ∈ (Finset.range 19).filter (fun q => 18 ≤ p + q), term p q‖ ≤
          (9 / (2 * ONE_R ^ 2)) *
            ((∑ p ∈ Finset.range 19, vNorm (fwdA.getD p Z6) *
              ∑ q ∈ (Finset.range 19).filter (fun q => 18 ≤ p + q), vNorm (fwdA.getD q Z6) : Nat) : ℝ) := by
        calc _ ≤ ∑ p ∈ Finset.range 19, ∑ q ∈ (Finset.range 19).filter (fun q => 18 ≤ p + q), ‖term p q‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => norm_sum_le _ _)
          _ ≤ ∑ p ∈ Finset.range 19, ∑ q ∈ (Finset.range 19).filter (fun q => 18 ≤ p + q),
                (9 / (2 * ONE_R ^ 2)) * ((vNorm (fwdA.getD p Z6) : ℝ) * (vNorm (fwdA.getD q Z6) : ℝ)) := by
              refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
              simp only [term, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h8s.1 _)]
              calc (8 * s) ^ (p + q) * ‖B_bilin (fwdA.getD p Z6).toR (fwdA.getD q Z6).toR‖
                  ≤ 1 * ((9 / 2 : ℝ) * ((vNorm (fwdA.getD p Z6) : ℝ) / ONE_R) * ((vNorm (fwdA.getD q Z6) : ℝ) / ONE_R)) := by
                    refine mul_le_mul (pow_le_one₀ h8s.1 h8s.2) ?_ (norm_nonneg _) zero_le_one
                    exact (norm_B_bilin_le _ _).trans
                      (mul_le_mul (mul_le_mul_of_nonneg_left (norm_V6_toR_le _) (by norm_num))
                        (norm_V6_toR_le _) (norm_nonneg _)
                        (mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) ONE_R_pos.le)))
                _ = (9 / (2 * ONE_R ^ 2)) * ((vNorm (fwdA.getD p Z6) : ℝ) * (vNorm (fwdA.getD q Z6) : ℝ)) := by ring
          _ = (9 / (2 * ONE_R ^ 2)) *
                ((∑ p ∈ Finset.range 19, vNorm (fwdA.getD p Z6) *
                  ∑ q ∈ (Finset.range 19).filter (fun q => 18 ≤ p + q), vNorm (fwdA.getD q Z6) : Nat) : ℝ) := by
              simp only [Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
      have htail_eq : tailSumAux 18 0 (fwdA.map vNorm) (fwdA.map vNorm) 0 =
          ∑ p ∈ Finset.range 19, vNorm (fwdA.getD p Z6) *
            ∑ q ∈ (Finset.range 19).filter (fun q => 18 ≤ p + q), vNorm (fwdA.getD q Z6) := by
        rw [tailSumAux_eq, zero_add, List.length_map, hlen]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp' : p < 19 := Finset.mem_range.mp hp
        rw [getD_map fwdA vNorm Z6 0 (by omega)]
        congr 1
        refine Finset.sum_congr (by ext q; simp) fun q hq => ?_
        have hq' : q < 19 := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
        rw [getD_map fwdA vNorm Z6 0 (by omega)]
      rw [← htail_eq] at hstep1
      refine hstep1.trans ?_
      have hc := cdiv_le (9 * tailSumAux 18 0 (fwdA.map vNorm) (fwdA.map vNorm) 0) (2 * ONE_N)
        (by unfold ONE_N; decide)
      have hc' : (9 * (tailSumAux 18 0 (fwdA.map vNorm) (fwdA.map vNorm) 0 : ℝ)) / (2 * ONE_R) ≤
          (cdiv (Nat.mul 9 (tailSumAux 18 0 (fwdA.map vNorm) (fwdA.map vNorm) 0)) (Nat.mul 2 ONE_N) : ℝ) := by
        simpa [ONE_R, Nat.cast_mul] using hc
      have hdiv := div_le_div_of_nonneg_right hc' ONE_R_pos.le
      calc (9 / (2 * ONE_R ^ 2)) * (tailSumAux 18 0 (fwdA.map vNorm) (fwdA.map vNorm) 0 : ℝ)
          = (9 * (tailSumAux 18 0 (fwdA.map vNorm) (fwdA.map vNorm) 0 : ℝ)) / (2 * ONE_R) / ONE_R := by ring
        _ ≤ _ := hdiv
    calc ‖_ - _‖ ≤ _ + _ := norm_sub_le _ _
      _ ≤ (1368 : ℝ) / ONE_R + _ / ONE_R := add_le_add hlow_norm htail_norm
      _ = ((Nat.add 1368 _ : Nat) : ℝ) / ONE_R := by simp only [nat_add_eq]; push_cast; rw [add_div]

lemma mkJList_length (k : Nat) (as : List V6) (h : k ≤ as.length) :
    (mkJList k as).length = k := by
  induction k generalizing as with
  | zero => simp [mkJList]
  | succ k ih =>
    cases as with
    | nil => simp at h
    | cons a as => simp [mkJList, ih as (by simpa using h)]

lemma mkJList_getD (k : Nat) (as : List V6) (h : k ≤ as.length) :
    ∀ p < k, (mkJList k as).getD p (mkJ6 Z6) = mkJ6 (as.getD p Z6) := by
  induction k generalizing as with
  | zero => intro p hp; omega
  | succ k ih =>
    cases as with
    | nil => simp at h
    | cons a as =>
      intro p hp
      cases p with
      | zero => simp [mkJList]
      | succ p =>
        simp only [mkJList, List.getD_cons_succ]
        exact ih as (by simpa using h) p (by omega)

lemma applyJMat_col_toRaw (a : V6) (M : M6) (c : Fin 6) :
    ((applyJMat (mkJ6 a) M).col c).toRaw = ((DEN_C : ℝ) * ONE_R ^ 2) • B_sym a.toR (M.col c).toR := by
  fin_cases c <;>
    simp only [applyJMat, M6.col, applyJVec_mkJ6, bilinSymRaw_toRaw]

lemma convJMat_col_toRaw (js : List J6) (ms : List M6) (acc : M6) (c : Fin 6)
    (as : List V6) (hlen : ms.length ≤ js.length)
    (hjs : ∀ p < ms.length, js.getD p (mkJ6 Z6) = mkJ6 (as.getD p Z6)) :
    ((convJMat js ms acc).col c).toRaw =
      (acc.col c).toRaw + ((DEN_C : ℝ) * ONE_R ^ 2) •
        ∑ p ∈ Finset.range ms.length, B_sym (as.getD p Z6).toR ((ms.getD p ZM6).col c).toR := by
  induction ms generalizing js acc as with
  | nil => simp [convJMat]
  | cons m ms ih =>
    cases js with
    | nil => simp at hlen
    | cons j js =>
      have hj0 : j = mkJ6 (as.getD 0 Z6) := by simpa using hjs 0 (by simp)
      have hrec := ih js (mAdd acc (applyJMat j m)) as.tail (by simp at hlen; omega) (fun p hp => by
        have h1 := hjs (p + 1) (by simp; omega)
        simp only [List.getD_cons_succ] at h1
        rw [h1]
        congr 1
        cases as with
        | nil => simp
        | cons a as' => simp)
      simp only [convJMat, List.length_cons, Finset.sum_range_succ']
      rw [hrec]
      have hadd : ((mAdd acc (applyJMat j m)).col c).toRaw =
          (acc.col c).toRaw + ((applyJMat j m).col c).toRaw := by
        fin_cases c <;> simp [mAdd, M6.col, V6.toRaw_add]
      rw [hadd, hj0, applyJMat_col_toRaw]
      have htail : ∑ p ∈ Finset.range ms.length, B_sym (as.tail.getD p Z6).toR ((ms.getD p ZM6).col c).toR =
          ∑ p ∈ Finset.range ms.length, B_sym (as.getD (p + 1) Z6).toR ((ms.getD p ZM6).col c).toR := by
        refine Finset.sum_congr rfl fun p _ => ?_
        cases as <;> simp
      rw [htail, smul_add]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      abel

lemma convJVec_toRaw (js : List J6) (vs : List V6) (acc : V6)
    (as : List V6) (hlen : vs.length ≤ js.length)
    (hjs : ∀ p < vs.length, js.getD p (mkJ6 Z6) = mkJ6 (as.getD p Z6)) :
    (convJVec js vs acc).toRaw =
      acc.toRaw + ((DEN_C : ℝ) * ONE_R ^ 2) •
        ∑ p ∈ Finset.range vs.length, B_sym (as.getD p Z6).toR (vs.getD p Z6).toR := by
  induction vs generalizing js acc as with
  | nil => simp [convJVec]
  | cons v vs ih =>
    cases js with
    | nil => simp at hlen
    | cons j js =>
      have hj0 : j = mkJ6 (as.getD 0 Z6) := by simpa using hjs 0 (by simp)
      have hrec := ih js (vAdd acc (applyJVec j v)) as.tail (by simp at hlen; omega) (fun p hp => by
        have h1 := hjs (p + 1) (by simp; omega)
        simp only [List.getD_cons_succ] at h1
        rw [h1]
        congr 1
        cases as with
        | nil => simp
        | cons a as' => simp)
      simp only [convJVec, List.length_cons, Finset.sum_range_succ']
      rw [hrec, V6.toRaw_add, hj0, applyJVec_mkJ6, bilinSymRaw_toRaw]
      have htail : ∑ p ∈ Finset.range vs.length, B_sym (as.tail.getD p Z6).toR (vs.getD p Z6).toR =
          ∑ p ∈ Finset.range vs.length, B_sym (as.getD (p + 1) Z6).toR (vs.getD p Z6).toR := by
        refine Finset.sum_congr rfl fun p _ => ?_
        cases as <;> simp
      rw [htail, smul_add]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      abel

lemma B_sym_M6_apply (a : Vec6) (M : M6) (v : Vec6) :
    B_sym a (M.apply v) = ∑ c : Fin 6, v c • B_sym a (M.col c).toR := by
  have hM : M.apply v = ∑ c : Fin 6, v c • (M.col c).toR := by
    ext r
    simp only [M6.apply, M6.toMat, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, V6.toR, mul_comm]
  rw [hM]
  have hlin : ∀ (S : Finset (Fin 6)) (f : Fin 6 → Vec6),
      B_sym a (∑ c ∈ S, f c) = ∑ c ∈ S, B_sym a (f c) := by
    intro S f
    induction S using Finset.induction_on with
    | empty => ext h; fin_cases h <;> simp [B_sym, B_bilin]
    | insert x s hx ih => simp [Finset.sum_insert hx, B_sym_add_right, ih]
  rw [hlin]
  refine Finset.sum_congr rfl fun c _ => B_sym_smul_right _ _ _

lemma taylorPhiLoop_inv (dv : Nat) (as : List V6) (js : List J6)
    (hjs_len : js.length = dv)
    (hjs : ∀ p < dv, js.getD p (mkJ6 Z6) = mkJ6 (as.getD p Z6)) :
    ∀ (n r : Nat) (revW : List M6),
    r + n ≤ dv → revW.length = r + 1 →
    (∀ k < r, ∀ v : Vec6,
      ‖(((k + 1 : ℕ) : ℝ) * 8) • (revW.reverse.getD (k + 1) ZM6).apply v -
        ∑ p ∈ Finset.range (k + 1), B_sym (as.getD p Z6).toR ((revW.reverse.getD (k - p) ZM6).apply v)‖ ≤
      (6 * (((k + 1 : ℕ) : ℝ) * 8) / ONE_R) * ‖v‖) →
    let res := taylorPhiLoop n r js revW
    res.length = r + n + 1 ∧
    (∀ k < r + 1, res.reverse.getD k ZM6 = revW.reverse.getD k ZM6) ∧
    (∀ k < r + n, ∀ v : Vec6,
      ‖(((k + 1 : ℕ) : ℝ) * 8) • (res.reverse.getD (k + 1) ZM6).apply v -
        ∑ p ∈ Finset.range (k + 1), B_sym (as.getD p Z6).toR ((res.reverse.getD (k - p) ZM6).apply v)‖ ≤
      (6 * (((k + 1 : ℕ) : ℝ) * 8) / ONE_R) * ‖v‖) := by
  intro n
  induction n with
  | zero =>
    intro r revW _ hlen hinv
    dsimp only [taylorPhiLoop]
    exact ⟨by omega, fun _ _ => rfl, hinv⟩
  | succ m ih =>
    intro r revW hbd hlen hinv
    simp only [taylorPhiLoop]
    set s := convJMat js revW ZM6
    set dNat := (r + 1) * H_DEN * (DEN_C * ONE_N)
    set next := mDiv s (Int.mul (Int.ofNat (Nat.mul (r + 1) H_DEN)) DEN_B)
    have hlen' : (next :: revW).length = (r + 1) + 1 := by simp [hlen]
    have hget_old : ∀ k < r + 1, (next :: revW).reverse.getD k ZM6 = revW.reverse.getD k ZM6 := by
      intro k hk
      simp only [List.reverse_cons]
      rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega),
          List.getD_eq_getElem _ _ (by simp [hlen]; omega),
          List.getElem_append_left (by simp [hlen]; omega)]
    have hget_new : (next :: revW).reverse.getD (r + 1) ZM6 = next := by
      simp only [List.reverse_cons]
      rw [List.getD_eq_getElem _ _ (by simp [hlen]), List.getElem_append_right (by simp [hlen])]
      simp [hlen]
    have hnext_col : ∀ c : Fin 6,
        ‖(((r + 1 : ℕ) : ℝ) * 8) • (next.col c).toR -
          ∑ p ∈ Finset.range (r + 1), B_sym (as.getD p Z6).toR ((revW.reverse.getD (r - p) ZM6).col c).toR‖ ≤
        (((r + 1 : ℕ) : ℝ) * 8) / ONE_R := by
      intro c
      have hs_c := convJMat_col_toRaw js revW ZM6 c as (by omega) (fun p hp => hjs p (by omega))
      have hrev_sum : ∑ p ∈ Finset.range revW.length, B_sym (as.getD p Z6).toR ((revW.getD p ZM6).col c).toR =
          ∑ p ∈ Finset.range (r + 1), B_sym (as.getD p Z6).toR ((revW.reverse.getD (r - p) ZM6).col c).toR := by
        rw [hlen]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp' : p < r + 1 := Finset.mem_range.mp hp
        have hrg := getD_reverse revW ZM6 (by omega : r - p < revW.length)
        have hidx : revW.length - 1 - (r - p) = p := by omega
        rw [hidx] at hrg
        rw [hrg]
      have hzm : (ZM6.col c).toRaw = 0 := by fin_cases c <;> exact V6.toRaw_Z6
      rw [hzm, zero_add, hrev_sum] at hs_c
      rw [pi_norm_le_iff_of_nonneg (div_nonneg (by positivity) ONE_R_pos.le)]
      intro h
      have hO := ONE_R_pos
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
      have hd_pos : 0 < dNat := by unfold dNat H_DEN DEN_C; have := ONE_N_pos; positivity
      have hd_eq : Int.mul (Int.ofNat (Nat.mul (r + 1) H_DEN)) DEN_B = Int.ofNat dNat := by
        unfold dNat DEN_B; rfl
      have hcoord : (next.col c).get h = Int.tdiv ((s.col c).get h) (Int.ofNat dNat) := by
        fin_cases c <;> fin_cases h <;> simp only [next, mDiv, vDiv, M6.col, V6.get, hd_eq]
      have habs := abs_tdiv_mul_sub_le ((s.col c).get h) dNat hd_pos
      have hdR : (dNat : ℝ) = (((r + 1 : ℕ) : ℝ) * 8) * ((DEN_C : ℝ) * ONE_R) := by
        unfold dNat H_DEN DEN_C ONE_R; push_cast; ring
      have hdenom_pos : 0 < (DEN_C : ℝ) * ONE_R ^ 2 := by unfold DEN_C; positivity
      have hs_h : ((s.col c).get h : ℝ) = ((DEN_C : ℝ) * ONE_R ^ 2) *
          (∑ p ∈ Finset.range (r + 1), B_sym (as.getD p Z6).toR ((revW.reverse.getD (r - p) ZM6).col c).toR) h := by
        have := congr_fun hs_c h
        simpa [V6.toRaw, Pi.smul_apply, smul_eq_mul] using this
      have heq : (((r + 1 : ℕ) : ℝ) * 8) * (next.col c).toR h -
          (∑ p ∈ Finset.range (r + 1), B_sym (as.getD p Z6).toR ((revW.reverse.getD (r - p) ZM6).col c).toR) h =
          ((dNat : ℝ) * (Int.tdiv ((s.col c).get h) (Int.ofNat dNat) : ℝ) - ((s.col c).get h : ℝ)) / ((DEN_C : ℝ) * ONE_R ^ 2) := by
        rw [V6.toR, hcoord, hs_h, hdR]
        field_simp [ONE_R_ne_zero, (show (DEN_C : ℝ) ≠ 0 by unfold DEN_C; norm_num)]
      rw [heq, abs_div, abs_of_pos hdenom_pos]
      calc _ ≤ (dNat : ℝ) / ((DEN_C : ℝ) * ONE_R ^ 2) := div_le_div_of_nonneg_right habs hdenom_pos.le
        _ = (((r + 1 : ℕ) : ℝ) * 8) / ONE_R := by
            rw [hdR]; field_simp [ONE_R_ne_zero, (show (DEN_C : ℝ) ≠ 0 by unfold DEN_C; norm_num)]
    have hnext_vec : ∀ v : Vec6,
        ‖(((r + 1 : ℕ) : ℝ) * 8) • next.apply v -
          ∑ p ∈ Finset.range (r + 1), B_sym (as.getD p Z6).toR ((revW.reverse.getD (r - p) ZM6).apply v)‖ ≤
        (6 * (((r + 1 : ℕ) : ℝ) * 8) / ONE_R) * ‖v‖ := by
      intro v
      have hnext_lin : next.apply v = ∑ c : Fin 6, v c • (next.col c).toR := by
        ext row; simp only [M6.apply, M6.toMat, Matrix.mulVec, dotProduct, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, V6.toR, mul_comm]
      have hexp : (((r + 1 : ℕ) : ℝ) * 8) • next.apply v -
          ∑ p ∈ Finset.range (r + 1), B_sym (as.getD p Z6).toR ((revW.reverse.getD (r - p) ZM6).apply v) =
          ∑ c : Fin 6, v c • ((((r + 1 : ℕ) : ℝ) * 8) • (next.col c).toR -
            ∑ p ∈ Finset.range (r + 1), B_sym (as.getD p Z6).toR ((revW.reverse.getD (r - p) ZM6).col c).toR) := by
        rw [hnext_lin, Finset.smul_sum]
        simp_rw [B_sym_M6_apply]
        rw [Finset.sum_comm]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [smul_sub, Finset.smul_sum, smul_comm]
      rw [hexp]
      calc _ ≤ ∑ c : Fin 6, ‖v c • ((((r + 1 : ℕ) : ℝ) * 8) • (next.col c).toR -
              ∑ p ∈ Finset.range (r + 1), B_sym (as.getD p Z6).toR ((revW.reverse.getD (r - p) ZM6).col c).toR)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _c : Fin 6, ((((r + 1 : ℕ) : ℝ) * 8) / ONE_R) * ‖v‖ := by
            refine Finset.sum_le_sum fun c _ => ?_
            rw [norm_smul, Real.norm_eq_abs, mul_comm]
            have hO := ONE_R_pos
            exact mul_le_mul (hnext_col c) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v c)
              (abs_nonneg _) (by positivity)
        _ = (6 * (((r + 1 : ℕ) : ℝ) * 8) / ONE_R) * ‖v‖ := by simp [Finset.sum_const]; ring
    have hinv' : ∀ k < r + 1, ∀ v : Vec6,
        ‖(((k + 1 : ℕ) : ℝ) * 8) • ((next :: revW).reverse.getD (k + 1) ZM6).apply v -
          ∑ p ∈ Finset.range (k + 1), B_sym (as.getD p Z6).toR (((next :: revW).reverse.getD (k - p) ZM6).apply v)‖ ≤
        (6 * (((k + 1 : ℕ) : ℝ) * 8) / ONE_R) * ‖v‖ := by
      intro k hk v
      have hsum_eq : ∑ p ∈ Finset.range (k + 1), B_sym (as.getD p Z6).toR (((next :: revW).reverse.getD (k - p) ZM6).apply v) =
          ∑ p ∈ Finset.range (k + 1), B_sym (as.getD p Z6).toR ((revW.reverse.getD (k - p) ZM6).apply v) :=
        Finset.sum_congr rfl fun p hp => by
          have hp' : p < k + 1 := Finset.mem_range.mp hp
          rw [hget_old (k - p) (by omega)]
      rw [hsum_eq]
      by_cases hlt : k < r
      · rw [hget_old (k + 1) (by omega)]; exact hinv k hlt v
      · have hkeq : k = r := by omega
        subst hkeq; rw [hget_new]; exact hnext_vec v
    have hrec := ih (r + 1) (next :: revW) (by omega) hlen' hinv'
    refine ⟨by omega, fun k hk => ?_, fun k hk v => hrec.2.2 k (by omega) v⟩
    rw [hrec.2.1 k (by omega), hget_old k hk]

lemma taylorPhiInfo_sound (dv : Nat) (fwdA : List V6) (hdv_le : dv ≤ fwdA.length)
    (hdv_pos : 0 < dv) :
    let js := mkJList dv fwdA
    let (Aj, sigma) := taylorPhiInfo dv js (fwdA.map vNorm)
    ∃ fwdW : List M6,
      fwdW.length = dv + 1 ∧
      (∀ v : Vec6, evalPolyM fwdW 0 v = v) ∧
      (∀ v : Vec6, evalPolyM fwdW (1 / 8) v = Aj.apply v) ∧
      (∀ s ∈ Icc (0 : ℝ) (1 / 8), ∀ v : Vec6,
        ‖evalPolyM' fwdW s v - B_sym (evalPolyV fwdA s) (evalPolyM fwdW s v)‖ ≤
          ((sigma : ℝ) / ONE_R) * ‖v‖) := by
  simp only [taylorPhiInfo]
  set js := mkJList dv fwdA
  have hjs_len : js.length = dv := mkJList_length dv fwdA hdv_le
  have hjs_get : ∀ p < dv, js.getD p (mkJ6 Z6) = mkJ6 (fwdA.getD p Z6) := mkJList_getD dv fwdA hdv_le
  have hloop := taylorPhiLoop_inv dv fwdA js hjs_len hjs_get dv 0 [I6] (by omega) rfl (fun k hk => by omega)
  generalize hrevW : taylorPhiLoop dv 0 js [I6] = revW at hloop ⊢
  set fwdW := revW.reverse
  have hlenW : fwdW.length = dv + 1 := by simp [fwdW, hloop.1]
  have hW0 : fwdW.getD 0 ZM6 = I6 := by simpa [fwdW] using hloop.2.1 0 (by omega)
  refine ⟨fwdW, hlenW, ?_, ?_, ?_⟩
  · intro v; rw [evalPolyM_zero fwdW v (by omega), hW0, M6.apply_I6]
  · intro v; rw [evalPolyM_eighth, show fwdW.reverse = revW by simp [fwdW]]
  · intro s hs v
    have h8s : 0 ≤ 8 * s ∧ 8 * s ≤ 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    -- Expand B_sym (evalPolyV fwdA s) (evalPolyM fwdW s v)
    have hB_exp : B_sym (evalPolyV fwdA s) (evalPolyM fwdW s v) =
        ∑ p ∈ Finset.range fwdA.length, ∑ q ∈ Finset.range (dv + 1),
          (8 * s) ^ (p + q) • B_sym (fwdA.getD p Z6).toR ((fwdW.getD q ZM6).apply v) := by
      unfold evalPolyV evalPolyM
      rw [hlenW]
      have hleft : ∀ (S : Finset ℕ) (f : ℕ → Vec6) (b : Vec6),
          B_sym (∑ p ∈ S, f p) b = ∑ p ∈ S, B_sym (f p) b := by
        intro S f b
        induction S using Finset.induction_on with
        | empty => ext h; fin_cases h <;> simp [B_sym, B_bilin]
        | insert a s ha ih => simp [Finset.sum_insert ha, B_sym_add_left, ih]
      have hright : ∀ (S : Finset ℕ) (a : Vec6) (f : ℕ → Vec6),
          B_sym a (∑ q ∈ S, f q) = ∑ q ∈ S, B_sym a (f q) := by
        intro S a f
        induction S using Finset.induction_on with
        | empty => ext h; fin_cases h <;> simp [B_sym, B_bilin]
        | insert a' s ha ih => simp [Finset.sum_insert ha, B_sym_add_right, ih]
      rw [hleft]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hright]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [B_sym_smul_left, B_sym_smul_right, smul_smul, pow_add]
    let term (p q : ℕ) : Vec6 := (8 * s) ^ (p + q) • B_sym (fwdA.getD p Z6).toR ((fwdW.getD q ZM6).apply v)
    have hsplit : ∑ p ∈ Finset.range fwdA.length, ∑ q ∈ Finset.range (dv + 1), term p q =
        (∑ r ∈ Finset.range dv, (8 * s) ^ r • ∑ p ∈ Finset.range (r + 1), B_sym (fwdA.getD p Z6).toR ((fwdW.getD (r - p) ZM6).apply v)) +
        (∑ p ∈ Finset.range fwdA.length, ∑ q ∈ (Finset.range (dv + 1)).filter (fun q => dv ≤ p + q), term p q) := by
      have hpart : ∀ p ∈ Finset.range fwdA.length, ∑ q ∈ Finset.range (dv + 1), term p q =
          (∑ q ∈ (Finset.range (dv + 1)).filter (fun q => p + q < dv), term p q) +
          (∑ q ∈ (Finset.range (dv + 1)).filter (fun q => dv ≤ p + q), term p q) := by
        intro p _
        simpa only [not_lt] using (Finset.sum_filter_add_sum_filter_not (Finset.range (dv + 1)) (fun q => p + q < dv) (term p)).symm
      rw [Finset.sum_congr rfl hpart, Finset.sum_add_distrib]
      congr 1
      have hlow : ∑ x ∈ (Finset.range fwdA.length).sigma (fun p => (Finset.range (dv + 1)).filter (fun q => p + q < dv)), term x.1 x.2 =
          ∑ x ∈ (Finset.range dv).sigma (fun r => Finset.range (r + 1)), term x.2 (x.1 - x.2) := by
        refine Finset.sum_bij (fun x _ => ⟨x.1 + x.2, x.1⟩) ?_ ?_ ?_ ?_
        · intro x hx; simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hx ⊢; omega
        · intro x1 hx1 x2 hx2 heq
          rcases x1 with ⟨p1, q1⟩; rcases x2 with ⟨p2, q2⟩
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq ⊢
          exact ⟨by omega, by omega⟩
        · intro y hy; rcases y with ⟨r, p⟩
          simp only [Finset.mem_sigma, Finset.mem_range] at hy
          refine ⟨⟨p, r - p⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range]; omega
          · simp only [Sigma.mk.inj_iff, heq_eq_eq]; exact ⟨by omega, trivial⟩
        · intro x _; dsimp; congr 1; omega
      rw [Finset.sum_sigma', hlow, ← Finset.sum_sigma' (Finset.range dv) (fun r => Finset.range (r + 1)) (fun r p => term p (r - p))]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' : p < r + 1 := Finset.mem_range.mp hp
      simp [term, Nat.add_sub_cancel' (by omega : p ≤ r)]
    have hdiff_eq : evalPolyM' fwdW s v - B_sym (evalPolyV fwdA s) (evalPolyM fwdW s v) =
        (∑ r ∈ Finset.range dv, (8 * s) ^ r •
          ((((r + 1 : ℕ) : ℝ) * 8) • (fwdW.getD (r + 1) ZM6).apply v -
            ∑ p ∈ Finset.range (r + 1), B_sym (fwdA.getD p Z6).toR ((fwdW.getD (r - p) ZM6).apply v))) -
        (∑ p ∈ Finset.range fwdA.length, ∑ q ∈ (Finset.range (dv + 1)).filter (fun q => dv ≤ p + q), term p q) := by
      rw [hB_exp, hsplit]
      unfold evalPolyM'
      rw [hlenW, Nat.add_sub_cancel]
      simp_rw [smul_sub, Finset.sum_sub_distrib]
      push_cast; abel
    rw [hdiff_eq]
    have hlow_norm : ‖∑ r ∈ Finset.range dv, (8 * s) ^ r •
          ((((r + 1 : ℕ) : ℝ) * 8) • (fwdW.getD (r + 1) ZM6).apply v -
            ∑ p ∈ Finset.range (r + 1), B_sym (fwdA.getD p Z6).toR ((fwdW.getD (r - p) ZM6).apply v))‖ ≤
        (((Nat.mul 24 (Nat.mul dv (Nat.add dv 1)) : Nat) : ℝ) / ONE_R) * ‖v‖ := by
      calc _ ≤ ∑ r ∈ Finset.range dv, (6 * (((r + 1 : ℕ) : ℝ) * 8) / ONE_R) * ‖v‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
            have hr' : r < dv := Finset.mem_range.mp hr
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h8s.1 _)]
            calc (8 * s) ^ r * _ ≤ 1 * ((6 * (((r + 1 : ℕ) : ℝ) * 8) / ONE_R) * ‖v‖) :=
                  mul_le_mul (pow_le_one₀ h8s.1 h8s.2) (by simpa [fwdW] using hloop.2.2 r (by omega) v)
                    (norm_nonneg _) zero_le_one
              _ = _ := one_mul _
        _ = (((Nat.mul 24 (Nat.mul dv (Nat.add dv 1)) : Nat) : ℝ) / ONE_R) * ‖v‖ := by
            rw [← Finset.sum_mul, ← Finset.sum_div]
            congr 2
            have hsum_eq : ∑ r ∈ Finset.range dv, (6 * (((r + 1 : ℕ) : ℝ) * 8)) =
                48 * ∑ r ∈ Finset.range dv, ((r + 1 : ℕ) : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
            rw [hsum_eq, sum_range_succ_tri]; simp only [nat_mul_eq, nat_add_eq]; push_cast; ring
    have htail_norm : ‖∑ p ∈ Finset.range fwdA.length, ∑ q ∈ (Finset.range (dv + 1)).filter (fun q => dv ≤ p + q), term p q‖ ≤
        ((cdiv (Nat.mul 9 (tailSumAux dv 0 (fwdA.map vNorm) (fwdW.map mNorm) 0)) ONE_N : Nat) : ℝ) / ONE_R * ‖v‖ := by
      have hO := ONE_R_pos
      have hstep1 : ‖∑ p ∈ Finset.range fwdA.length, ∑ q ∈ (Finset.range (dv + 1)).filter (fun q => dv ≤ p + q), term p q‖ ≤
          (9 / ONE_R ^ 2) *
            ((∑ p ∈ Finset.range fwdA.length, vNorm (fwdA.getD p Z6) *
              ∑ q ∈ (Finset.range (dv + 1)).filter (fun q => dv ≤ p + q), mNorm (fwdW.getD q ZM6) : Nat) : ℝ) * ‖v‖ := by
        calc _ ≤ ∑ p ∈ Finset.range fwdA.length, ∑ q ∈ (Finset.range (dv + 1)).filter (fun q => dv ≤ p + q), ‖term p q‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => norm_sum_le _ _)
          _ ≤ ∑ p ∈ Finset.range fwdA.length, ∑ q ∈ (Finset.range (dv + 1)).filter (fun q => dv ≤ p + q),
                (9 / ONE_R ^ 2) * ((vNorm (fwdA.getD p Z6) : ℝ) * (mNorm (fwdW.getD q ZM6) : ℝ)) * ‖v‖ := by
              refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
              simp only [term, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h8s.1 _)]
              calc (8 * s) ^ (p + q) * ‖B_sym (fwdA.getD p Z6).toR ((fwdW.getD q ZM6).apply v)‖
                  ≤ 1 * (9 * ((vNorm (fwdA.getD p Z6) : ℝ) / ONE_R) * (((mNorm (fwdW.getD q ZM6) : ℝ) / ONE_R) * ‖v‖)) := by
                    refine mul_le_mul (pow_le_one₀ h8s.1 h8s.2) ?_ (norm_nonneg _) zero_le_one
                    exact (norm_B_sym_le _ _).trans
                      (mul_le_mul (mul_le_mul_of_nonneg_left (norm_V6_toR_le _) (by norm_num))
                        (norm_M6_apply_le _ _) (norm_nonneg _) (by positivity))
                _ = (9 / ONE_R ^ 2) * ((vNorm (fwdA.getD p Z6) : ℝ) * (mNorm (fwdW.getD q ZM6) : ℝ)) * ‖v‖ := by ring
          _ = _ := by
              simp only [Nat.cast_sum, Nat.cast_mul, Finset.mul_sum, Finset.sum_mul]
      have htail_eq : tailSumAux dv 0 (fwdA.map vNorm) (fwdW.map mNorm) 0 =
          ∑ p ∈ Finset.range fwdA.length, vNorm (fwdA.getD p Z6) *
            ∑ q ∈ (Finset.range (dv + 1)).filter (fun q => dv ≤ p + q), mNorm (fwdW.getD q ZM6) := by
        rw [tailSumAux_eq, zero_add, List.length_map, List.length_map, hlenW]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp' : p < fwdA.length := Finset.mem_range.mp hp
        rw [getD_map fwdA vNorm Z6 0 hp']
        congr 1
        refine Finset.sum_congr (by ext q; simp) fun q hq => ?_
        have hq' : q < dv + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
        rw [getD_map fwdW mNorm ZM6 0 (by omega)]
      rw [← htail_eq] at hstep1
      refine hstep1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have hc := cdiv_le (9 * tailSumAux dv 0 (fwdA.map vNorm) (fwdW.map mNorm) 0) ONE_N (by unfold ONE_N; decide)
      have hc' : (9 * (tailSumAux dv 0 (fwdA.map vNorm) (fwdW.map mNorm) 0 : ℝ)) / ONE_R ≤
          (cdiv (Nat.mul 9 (tailSumAux dv 0 (fwdA.map vNorm) (fwdW.map mNorm) 0)) ONE_N : ℝ) := by
        simpa [ONE_R, Nat.cast_mul] using hc
      calc (9 / ONE_R ^ 2) * (tailSumAux dv 0 (fwdA.map vNorm) (fwdW.map mNorm) 0 : ℝ)
          = (9 * (tailSumAux dv 0 (fwdA.map vNorm) (fwdW.map mNorm) 0 : ℝ)) / ONE_R / ONE_R := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hc' ONE_R_pos.le
    calc ‖_ - _‖ ≤ _ + _ := norm_sub_le _ _
      _ ≤ _ * ‖v‖ + _ * ‖v‖ := add_le_add hlow_norm htail_norm
      _ = (((Nat.add _ _ : Nat) : ℝ) / ONE_R) * ‖v‖ := by simp only [nat_add_eq]; push_cast; ring

lemma taylorGLoop_inv (dv : Nat) (as : List V6) (js : List J6)
    (hjs_len : js.length = dv)
    (hjs : ∀ p < dv, js.getD p (mkJ6 Z6) = mkJ6 (as.getD p Z6)) :
    ∀ (n r : Nat) (revG : List V6),
    r + n ≤ dv → revG.length = r + 1 →
    (∀ k, 1 ≤ k → k < r →
      ‖(((k + 1 : ℕ) : ℝ) * 8) • (revG.reverse.getD (k + 1) Z6).toR -
        ∑ p ∈ Finset.range (k + 1), B_sym (as.getD p Z6).toR (revG.reverse.getD (k - p) Z6).toR‖ ≤
      (((k + 1 : ℕ) : ℝ) * 8) / ONE_R) →
    let res := taylorGLoop n r js revG
    res.length = r + n + 1 ∧
    (∀ k < r + 1, res.reverse.getD k Z6 = revG.reverse.getD k Z6) ∧
    (∀ k, 1 ≤ k → k < r + n →
      ‖(((k + 1 : ℕ) : ℝ) * 8) • (res.reverse.getD (k + 1) Z6).toR -
        ∑ p ∈ Finset.range (k + 1), B_sym (as.getD p Z6).toR (res.reverse.getD (k - p) Z6).toR‖ ≤
      (((k + 1 : ℕ) : ℝ) * 8) / ONE_R) := by
  intro n
  induction n with
  | zero =>
    intro r revG _ hlen hinv
    dsimp only [taylorGLoop]
    exact ⟨by omega, fun _ _ => rfl, hinv⟩
  | succ m ih =>
    intro r revG hbd hlen hinv
    simp only [taylorGLoop]
    set s := convJVec js revG Z6
    set dNat := (r + 1) * H_DEN * (DEN_C * ONE_N)
    set next := vDiv s (Int.mul (Int.ofNat (Nat.mul (r + 1) H_DEN)) DEN_B)
    have hlen' : (next :: revG).length = (r + 1) + 1 := by simp [hlen]
    have hget_old : ∀ k < r + 1, (next :: revG).reverse.getD k Z6 = revG.reverse.getD k Z6 := by
      intro k hk
      simp only [List.reverse_cons]
      rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega),
          List.getD_eq_getElem _ _ (by simp [hlen]; omega),
          List.getElem_append_left (by simp [hlen]; omega)]
    have hget_new : (next :: revG).reverse.getD (r + 1) Z6 = next := by
      simp only [List.reverse_cons]
      rw [List.getD_eq_getElem _ _ (by simp [hlen]), List.getElem_append_right (by simp [hlen])]
      simp [hlen]
    have hnext_bound :
        ‖(((r + 1 : ℕ) : ℝ) * 8) • next.toR -
          ∑ p ∈ Finset.range (r + 1), B_sym (as.getD p Z6).toR (revG.reverse.getD (r - p) Z6).toR‖ ≤
        (((r + 1 : ℕ) : ℝ) * 8) / ONE_R := by
      have hs := convJVec_toRaw js revG Z6 as (by omega) (fun p hp => hjs p (by omega))
      have hrev_sum : ∑ p ∈ Finset.range revG.length, B_sym (as.getD p Z6).toR (revG.getD p Z6).toR =
          ∑ p ∈ Finset.range (r + 1), B_sym (as.getD p Z6).toR (revG.reverse.getD (r - p) Z6).toR := by
        rw [hlen]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp' : p < r + 1 := Finset.mem_range.mp hp
        have hrg := getD_reverse revG Z6 (by omega : r - p < revG.length)
        have hidx : revG.length - 1 - (r - p) = p := by omega
        rw [hidx] at hrg; rw [hrg]
      rw [V6.toRaw_Z6, zero_add, hrev_sum] at hs
      rw [pi_norm_le_iff_of_nonneg (div_nonneg (by positivity) ONE_R_pos.le)]
      intro h
      have hO := ONE_R_pos
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
      have hd_pos : 0 < dNat := by unfold dNat H_DEN DEN_C; have := ONE_N_pos; positivity
      have hd_eq : Int.mul (Int.ofNat (Nat.mul (r + 1) H_DEN)) DEN_B = Int.ofNat dNat := by
        unfold dNat DEN_B; rfl
      have hcoord : next.get h = Int.tdiv (s.get h) (Int.ofNat dNat) := by
        fin_cases h <;> simp only [next, vDiv, V6.get, hd_eq]
      have habs := abs_tdiv_mul_sub_le (s.get h) dNat hd_pos
      have hdR : (dNat : ℝ) = (((r + 1 : ℕ) : ℝ) * 8) * ((DEN_C : ℝ) * ONE_R) := by
        unfold dNat H_DEN DEN_C ONE_R; push_cast; ring
      have hdenom_pos : 0 < (DEN_C : ℝ) * ONE_R ^ 2 := by unfold DEN_C; positivity
      have hs_h : (s.get h : ℝ) = ((DEN_C : ℝ) * ONE_R ^ 2) *
          (∑ p ∈ Finset.range (r + 1), B_sym (as.getD p Z6).toR (revG.reverse.getD (r - p) Z6).toR) h := by
        have := congr_fun hs h
        simpa [V6.toRaw, Pi.smul_apply, smul_eq_mul] using this
      have heq : (((r + 1 : ℕ) : ℝ) * 8) * next.toR h -
          (∑ p ∈ Finset.range (r + 1), B_sym (as.getD p Z6).toR (revG.reverse.getD (r - p) Z6).toR) h =
          ((dNat : ℝ) * (Int.tdiv (s.get h) (Int.ofNat dNat) : ℝ) - (s.get h : ℝ)) / ((DEN_C : ℝ) * ONE_R ^ 2) := by
        rw [V6.toR, hcoord, hs_h, hdR]
        field_simp [ONE_R_ne_zero, (show (DEN_C : ℝ) ≠ 0 by unfold DEN_C; norm_num)]
      rw [heq, abs_div, abs_of_pos hdenom_pos]
      calc _ ≤ (dNat : ℝ) / ((DEN_C : ℝ) * ONE_R ^ 2) := div_le_div_of_nonneg_right habs hdenom_pos.le
        _ = (((r + 1 : ℕ) : ℝ) * 8) / ONE_R := by
            rw [hdR]; field_simp [ONE_R_ne_zero, (show (DEN_C : ℝ) ≠ 0 by unfold DEN_C; norm_num)]
    have hinv' : ∀ k, 1 ≤ k → k < r + 1 →
        ‖(((k + 1 : ℕ) : ℝ) * 8) • ((next :: revG).reverse.getD (k + 1) Z6).toR -
          ∑ p ∈ Finset.range (k + 1), B_sym (as.getD p Z6).toR ((next :: revG).reverse.getD (k - p) Z6).toR‖ ≤
        (((k + 1 : ℕ) : ℝ) * 8) / ONE_R := by
      intro k hk1 hk
      have hsum_eq : ∑ p ∈ Finset.range (k + 1), B_sym (as.getD p Z6).toR ((next :: revG).reverse.getD (k - p) Z6).toR =
          ∑ p ∈ Finset.range (k + 1), B_sym (as.getD p Z6).toR (revG.reverse.getD (k - p) Z6).toR :=
        Finset.sum_congr rfl fun p hp => by
          have hp' : p < k + 1 := Finset.mem_range.mp hp
          rw [hget_old (k - p) (by omega)]
      rw [hsum_eq]
      by_cases hlt : k < r
      · rw [hget_old (k + 1) (by omega)]; exact hinv k hk1 hlt
      · have hkeq : k = r := by omega
        subst hkeq; rw [hget_new]; exact hnext_bound
    have hrec := ih (r + 1) (next :: revG) (by omega) hlen' hinv'
    refine ⟨by omega, fun k hk => ?_, fun k hk1 hk => hrec.2.2 k hk1 (by omega)⟩
    rw [hrec.2.1 k (by omega), hget_old k hk]

private lemma tdiv_g1_coord (cT : Int) (tVal : ℝ) (ht : (cT : ℝ) / 100 = tVal) :
    |8 * (((Int.tdiv (Int.mul ONE cT) 800 : Int) : ℝ) / ONE_R) - tVal| ≤ 8 / ONE_R := by
  have hO := ONE_R_pos
  have hdenom_pos : (0 : ℝ) < 100 * ONE_R := by positivity
  have habs := abs_tdiv_mul_sub_le (Int.mul ONE cT) 800 (by norm_num)
  have hON : (ONE_N : ℝ) ≠ 0 := ONE_R_ne_zero
  have heq : 8 * (((Int.tdiv (Int.mul ONE cT) 800 : Int) : ℝ) / ONE_R) - tVal =
      (((800 : Nat) : ℝ) * ((Int.tdiv (Int.mul ONE cT) (Int.ofNat 800) : Int) : ℝ) -
        ((Int.mul ONE cT : Int) : ℝ)) / (100 * ONE_R) := by
    rw [← ht]
    simp only [ONE, ONE_R, int_mul_eq, Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast, Nat.cast_ofNat]
    field_simp [hON]
    ring
  rw [heq, abs_div, abs_of_pos hdenom_pos]
  refine (div_le_div_of_nonneg_right habs hdenom_pos.le).trans_eq ?_
  simp only [Nat.cast_ofNat]
  field_simp [ONE_R_ne_zero]
  ring

lemma taylorGInfo_sound (dv : Nat) (fwdA : List V6) (hdv_le : dv ≤ fwdA.length)
    (hdv_pos : 1 ≤ dv) :
    let js := mkJList dv fwdA
    let (gEnd, tau) := taylorGInfo dv js (fwdA.map vNorm)
    ∃ fwdG : List V6,
      fwdG.length = dv + 1 ∧
      evalPolyV fwdG 0 = 0 ∧
      evalPolyV fwdG (1 / 8) = gEnd.toR ∧
      (∀ s ∈ Icc (0 : ℝ) (1 / 8),
        ‖evalPolyV' fwdG s - (Tvec + B_sym (evalPolyV fwdA s) (evalPolyV fwdG s))‖ ≤
          (tau : ℝ) / ONE_R) := by
  simp only [taylorGInfo]
  set js := mkJList dv fwdA
  set g1 : V6 :=
    ⟨Int.tdiv (Int.mul ONE (-20)) 800, Int.tdiv (Int.mul ONE 40) 800,
     Int.tdiv (Int.mul ONE 100) 800, Int.tdiv (Int.mul ONE 9) 800,
     Int.tdiv (Int.mul ONE 25) 800, Int.tdiv (Int.mul ONE (-5)) 800⟩
  have hjs_len : js.length = dv := mkJList_length dv fwdA hdv_le
  have hjs_get : ∀ p < dv, js.getD p (mkJ6 Z6) = mkJ6 (fwdA.getD p Z6) := mkJList_getD dv fwdA hdv_le
  have hloop := taylorGLoop_inv dv fwdA js hjs_len hjs_get (dv - 1) 1 [g1, Z6] (by omega) rfl (fun k hk1 hlt => by omega)
  simp only [nat_sub_eq]
  generalize hrevG : taylorGLoop (dv - 1) 1 js [g1, Z6] = revG at hloop ⊢
  set fwdG := revG.reverse
  have hlenG : fwdG.length = dv + 1 := by
    have h1 : revG.length = 1 + (dv - 1) + 1 := hloop.1
    have h2 : fwdG.length = revG.length := List.length_reverse
    omega
  have hG0 : fwdG.getD 0 Z6 = Z6 := by
    have := hloop.2.1 0 (by omega)
    simpa [fwdG] using this
  have hG1 : fwdG.getD 1 Z6 = g1 := by
    have := hloop.2.1 1 (by omega)
    simpa [fwdG] using this
  have hg1_bound : ‖(8 : ℝ) • g1.toR - Tvec‖ ≤ 8 / ONE_R := by
    have hO := ONE_R_pos
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro h
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    fin_cases h
    · simpa [g1, V6.toR, V6.get] using tdiv_g1_coord (-20) (Tvec 0) (by simp [Tvec]; norm_num)
    · simpa [g1, V6.toR, V6.get] using tdiv_g1_coord 40 (Tvec 1) (by simp [Tvec]; norm_num)
    · simpa [g1, V6.toR, V6.get] using tdiv_g1_coord 100 (Tvec 2) (by simp [Tvec])
    · simpa [g1, V6.toR, V6.get] using tdiv_g1_coord 9 (Tvec 3) (by simp [Tvec])
    · simpa [g1, V6.toR, V6.get] using tdiv_g1_coord 25 (Tvec 4) (by simp [Tvec]; norm_num)
    · simpa [g1, V6.toR, V6.get] using tdiv_g1_coord (-5) (Tvec 5) (by simp [Tvec]; norm_num)
  refine ⟨fwdG, hlenG, ?_, ?_, ?_⟩
  · rw [evalPolyV_zero fwdG (by omega), hG0, V6.toR_Z6]
  · rw [evalPolyV_eighth, show fwdG.reverse = revG by simp [fwdG]]
  · intro s hs
    have h8s : 0 ≤ 8 * s ∧ 8 * s ≤ 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hB_exp : B_sym (evalPolyV fwdA s) (evalPolyV fwdG s) =
        ∑ p ∈ Finset.range fwdA.length, ∑ q ∈ Finset.range (dv + 1),
          (8 * s) ^ (p + q) • B_sym (fwdA.getD p Z6).toR (fwdG.getD q Z6).toR := by
      unfold evalPolyV
      rw [hlenG]
      have hleft : ∀ (S : Finset ℕ) (f : ℕ → Vec6) (b : Vec6),
          B_sym (∑ p ∈ S, f p) b = ∑ p ∈ S, B_sym (f p) b := by
        intro S f b
        induction S using Finset.induction_on with
        | empty => ext h; fin_cases h <;> simp [B_sym, B_bilin]
        | insert a s ha ih => simp [Finset.sum_insert ha, B_sym_add_left, ih]
      have hright : ∀ (S : Finset ℕ) (a : Vec6) (f : ℕ → Vec6),
          B_sym a (∑ q ∈ S, f q) = ∑ q ∈ S, B_sym a (f q) := by
        intro S a f
        induction S using Finset.induction_on with
        | empty => ext h; fin_cases h <;> simp [B_sym, B_bilin]
        | insert a' s ha ih => simp [Finset.sum_insert ha, B_sym_add_right, ih]
      rw [hleft]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hright]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [B_sym_smul_left, B_sym_smul_right, smul_smul, pow_add]
    let term (p q : ℕ) : Vec6 := (8 * s) ^ (p + q) • B_sym (fwdA.getD p Z6).toR (fwdG.getD q Z6).toR
    have hsplit : ∑ p ∈ Finset.range fwdA.length, ∑ q ∈ Finset.range (dv + 1), term p q =
        (∑ r ∈ Finset.range dv, (8 * s) ^ r • ∑ p ∈ Finset.range (r + 1), B_sym (fwdA.getD p Z6).toR (fwdG.getD (r - p) Z6).toR) +
        (∑ p ∈ Finset.range fwdA.length, ∑ q ∈ (Finset.range (dv + 1)).filter (fun q => dv ≤ p + q), term p q) := by
      have hpart : ∀ p ∈ Finset.range fwdA.length, ∑ q ∈ Finset.range (dv + 1), term p q =
          (∑ q ∈ (Finset.range (dv + 1)).filter (fun q => p + q < dv), term p q) +
          (∑ q ∈ (Finset.range (dv + 1)).filter (fun q => dv ≤ p + q), term p q) := by
        intro p _
        simpa only [not_lt] using (Finset.sum_filter_add_sum_filter_not (Finset.range (dv + 1)) (fun q => p + q < dv) (term p)).symm
      rw [Finset.sum_congr rfl hpart, Finset.sum_add_distrib]
      congr 1
      have hlow : ∑ x ∈ (Finset.range fwdA.length).sigma (fun p => (Finset.range (dv + 1)).filter (fun q => p + q < dv)), term x.1 x.2 =
          ∑ x ∈ (Finset.range dv).sigma (fun r => Finset.range (r + 1)), term x.2 (x.1 - x.2) := by
        refine Finset.sum_bij (fun x _ => ⟨x.1 + x.2, x.1⟩) ?_ ?_ ?_ ?_
        · intro x hx; simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hx ⊢; omega
        · intro x1 hx1 x2 hx2 heq
          rcases x1 with ⟨p1, q1⟩; rcases x2 with ⟨p2, q2⟩
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq ⊢
          exact ⟨by omega, by omega⟩
        · intro y hy; rcases y with ⟨r, p⟩
          simp only [Finset.mem_sigma, Finset.mem_range] at hy
          refine ⟨⟨p, r - p⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range]; omega
          · simp only [Sigma.mk.inj_iff, heq_eq_eq]; exact ⟨by omega, trivial⟩
        · intro x _; dsimp; congr 1; omega
      rw [Finset.sum_sigma', hlow, ← Finset.sum_sigma' (Finset.range dv) (fun r => Finset.range (r + 1)) (fun r p => term p (r - p))]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' : p < r + 1 := Finset.mem_range.mp hp
      simp [term, Nat.add_sub_cancel' (by omega : p ≤ r)]
    have hdiff_eq : evalPolyV' fwdG s - (Tvec + B_sym (evalPolyV fwdA s) (evalPolyV fwdG s)) =
        (∑ r ∈ Finset.range dv, (8 * s) ^ r •
          ((((r + 1 : ℕ) : ℝ) * 8) • (fwdG.getD (r + 1) Z6).toR -
            (if r = 0 then Tvec else ∑ p ∈ Finset.range (r + 1), B_sym (fwdA.getD p Z6).toR (fwdG.getD (r - p) Z6).toR))) -
        (∑ p ∈ Finset.range fwdA.length, ∑ q ∈ (Finset.range (dv + 1)).filter (fun q => dv ≤ p + q), term p q) := by
      rw [hB_exp, hsplit]
      unfold evalPolyV'
      rw [hlenG, Nat.add_sub_cancel]
      have hB0 : B_sym (fwdA.getD 0 Z6).toR (fwdG.getD 0 Z6).toR = 0 := by
        rw [hG0, V6.toR_Z6]; ext h; fin_cases h <;> simp [B_sym, B_bilin]
      have hr0 : ∑ r ∈ Finset.range dv, (8 * s) ^ r •
          (if r = 0 then Tvec else ∑ p ∈ Finset.range (r + 1), B_sym (fwdA.getD p Z6).toR (fwdG.getD (r - p) Z6).toR) =
          Tvec + ∑ r ∈ Finset.range dv, (8 * s) ^ r • ∑ p ∈ Finset.range (r + 1), B_sym (fwdA.getD p Z6).toR (fwdG.getD (r - p) Z6).toR := by
        cases hdv : dv with
        | zero => omega
        | succ m =>
          conv_lhs => rw [Finset.sum_range_succ']
          conv_rhs => rw [Finset.sum_range_succ']
          simp only [↓reduceIte, pow_zero, one_smul, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ite_false, Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self, hB0, add_zero]
          abel
      simp_rw [smul_sub, Finset.sum_sub_distrib, hr0]
      push_cast; abel
    rw [hdiff_eq]
    have hlow_norm : ‖∑ r ∈ Finset.range dv, (8 * s) ^ r •
          ((((r + 1 : ℕ) : ℝ) * 8) • (fwdG.getD (r + 1) Z6).toR -
            (if r = 0 then Tvec else ∑ p ∈ Finset.range (r + 1), B_sym (fwdA.getD p Z6).toR (fwdG.getD (r - p) Z6).toR))‖ ≤
        ((Nat.mul 4 (Nat.mul dv (Nat.add dv 1)) : Nat) : ℝ) / ONE_R := by
      calc _ ≤ ∑ r ∈ Finset.range dv, (((r + 1 : ℕ) : ℝ) * 8) / ONE_R := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
            have hr' : r < dv := Finset.mem_range.mp hr
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h8s.1 _)]
            calc (8 * s) ^ r * _ ≤ 1 * ((((r + 1 : ℕ) : ℝ) * 8) / ONE_R) := by
                  refine mul_le_mul (pow_le_one₀ h8s.1 h8s.2) ?_ (norm_nonneg _) zero_le_one
                  by_cases hr0 : r = 0
                  · subst hr0; rw [hG1]; simpa using hg1_bound
                  · simp only [hr0, ↓reduceIte]
                    exact hloop.2.2 r (by omega) (by omega)
              _ = _ := one_mul _
        _ = ((Nat.mul 4 (Nat.mul dv (Nat.add dv 1)) : Nat) : ℝ) / ONE_R := by
            rw [← Finset.sum_div]; congr 1
            have hsum_eq : ∑ r ∈ Finset.range dv, (((r + 1 : ℕ) : ℝ) * 8) =
                8 * ∑ r ∈ Finset.range dv, ((r + 1 : ℕ) : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
            rw [hsum_eq, sum_range_succ_tri]; simp only [nat_mul_eq, nat_add_eq]; push_cast; ring
    have htail_norm : ‖∑ p ∈ Finset.range fwdA.length, ∑ q ∈ (Finset.range (dv + 1)).filter (fun q => dv ≤ p + q), term p q‖ ≤
        ((cdiv (Nat.mul 9 (tailSumAux dv 0 (fwdA.map vNorm) (fwdG.map vNorm) 0)) ONE_N : Nat) : ℝ) / ONE_R := by
      have hO := ONE_R_pos
      have hstep1 : ‖∑ p ∈ Finset.range fwdA.length, ∑ q ∈ (Finset.range (dv + 1)).filter (fun q => dv ≤ p + q), term p q‖ ≤
          (9 / ONE_R ^ 2) *
            ((∑ p ∈ Finset.range fwdA.length, vNorm (fwdA.getD p Z6) *
              ∑ q ∈ (Finset.range (dv + 1)).filter (fun q => dv ≤ p + q), vNorm (fwdG.getD q Z6) : Nat) : ℝ) := by
        calc _ ≤ ∑ p ∈ Finset.range fwdA.length, ∑ q ∈ (Finset.range (dv + 1)).filter (fun q => dv ≤ p + q), ‖term p q‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => norm_sum_le _ _)
          _ ≤ ∑ p ∈ Finset.range fwdA.length, ∑ q ∈ (Finset.range (dv + 1)).filter (fun q => dv ≤ p + q),
                (9 / ONE_R ^ 2) * ((vNorm (fwdA.getD p Z6) : ℝ) * (vNorm (fwdG.getD q Z6) : ℝ)) := by
              refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
              simp only [term, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h8s.1 _)]
              calc (8 * s) ^ (p + q) * ‖B_sym (fwdA.getD p Z6).toR (fwdG.getD q Z6).toR‖
                  ≤ 1 * (9 * ((vNorm (fwdA.getD p Z6) : ℝ) / ONE_R) * ((vNorm (fwdG.getD q Z6) : ℝ) / ONE_R)) := by
                    refine mul_le_mul (pow_le_one₀ h8s.1 h8s.2) ?_ (norm_nonneg _) zero_le_one
                    exact (norm_B_sym_le _ _).trans
                      (mul_le_mul (mul_le_mul_of_nonneg_left (norm_V6_toR_le _) (by norm_num))
                        (norm_V6_toR_le _) (norm_nonneg _) (by positivity))
                _ = (9 / ONE_R ^ 2) * ((vNorm (fwdA.getD p Z6) : ℝ) * (vNorm (fwdG.getD q Z6) : ℝ)) := by ring
          _ = _ := by simp only [Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
      have htail_eq : tailSumAux dv 0 (fwdA.map vNorm) (fwdG.map vNorm) 0 =
          ∑ p ∈ Finset.range fwdA.length, vNorm (fwdA.getD p Z6) *
            ∑ q ∈ (Finset.range (dv + 1)).filter (fun q => dv ≤ p + q), vNorm (fwdG.getD q Z6) := by
        rw [tailSumAux_eq, zero_add, List.length_map, List.length_map, hlenG]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp' : p < fwdA.length := Finset.mem_range.mp hp
        rw [getD_map fwdA vNorm Z6 0 hp']
        congr 1
        refine Finset.sum_congr (by ext q; simp) fun q hq => ?_
        have hq' : q < dv + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
        rw [getD_map fwdG vNorm Z6 0 (by omega)]
      rw [← htail_eq] at hstep1
      refine hstep1.trans ?_
      have hc := cdiv_le (9 * tailSumAux dv 0 (fwdA.map vNorm) (fwdG.map vNorm) 0) ONE_N (by unfold ONE_N; decide)
      have hc' : (9 * (tailSumAux dv 0 (fwdA.map vNorm) (fwdG.map vNorm) 0 : ℝ)) / ONE_R ≤
          (cdiv (Nat.mul 9 (tailSumAux dv 0 (fwdA.map vNorm) (fwdG.map vNorm) 0)) ONE_N : ℝ) := by
        simpa [ONE_R, Nat.cast_mul] using hc
      calc (9 / ONE_R ^ 2) * (tailSumAux dv 0 (fwdA.map vNorm) (fwdG.map vNorm) 0 : ℝ)
          = (9 * (tailSumAux dv 0 (fwdA.map vNorm) (fwdG.map vNorm) 0 : ℝ)) / ONE_R / ONE_R := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hc' ONE_R_pos.le
    calc ‖_ - _‖ ≤ _ + _ := norm_sub_le _ _
      _ ≤ _ / ONE_R + _ / ONE_R := add_le_add hlow_norm htail_norm
      _ = ((Nat.add _ _ : Nat) : ℝ) / ONE_R := by simp only [nat_add_eq]; push_cast; rw [add_div]

/-! ### Part 3C: Parameterized Controls, 1-Step Theorem A & B, Block Soundness, and Banach Fixed Point -/

def uParam (uBase : List Int) (p : Vec6) (k : ℕ) : ℝ :=
  ((uBase.getD k 0 : ℝ) / ONE_R) +
    match fcOfBin k with
    | some 0 => p 0
    | some 1 => p 1
    | some 2 => p 2
    | some 3 => p 3
    | some 4 => p 4
    | some 5 => p 5
    | _ => 0

lemma uParam_zero (uBase : List Int) (k : ℕ) :
    uParam uBase 0 k = (uBase.getD k 0 : ℝ) / ONE_R := by
  unfold uParam fcOfBin
  split_ifs <;> simp

lemma uParam_early (uBase : List Int) (p : Vec6) {j : ℕ} (hj : j < 164) :
    uParam uBase p (j / 4) = uParam uBase 0 (j / 4) := by
  have hk : j / 4 < 41 := by omega
  have hfc : fcOfBin (j / 4) = none := by
    unfold fcOfBin
    split_ifs <;> simp only [beq_iff_eq] at * <;> omega
  simp [uParam, hfc]

lemma uParam_sub (uBase : List Int) (p q : Vec6) (k : ℕ) :
    uParam uBase p k - uParam uBase q k =
      match fcOfBin k with
      | some fc => if h : fc < 6 then (p - q) ⟨fc, h⟩ else 0
      | none => 0 := by
  unfold uParam fcOfBin
  split_ifs <;> simp

lemma fcOfBin_lt_six (k : ℕ) {fc : Nat} (h : fcOfBin k = some fc) : fc < 6 := by
  unfold fcOfBin at h
  split_ifs at h <;> cases h <;> omega

lemma one_step_A {u : ℕ → ℝ} {j : ℕ} (hj : j < 400) {dv : Nat} (hdv_pos : 0 < dv) (hdv_le : dv ≤ 19)
    {xCur xNext : V6} {uk : Int} {Aj wCur wNext M : M6} {rho sigma pb Z : Nat}
    (hu_eq : u (j / 4) = (uk : ℝ) / ONE_R)
    (hP : (taylorPInfo xCur uk).1 = xNext ∧ (taylorPInfo xCur uk).2.2.2.1 = rho ∧ (taylorPInfo xCur uk).2.2.2.2 = pb)
    (hPhi : taylorPhiInfo dv (mkJList dv (taylorPInfo xCur uk).2.1) (taylorPInfo xCur uk).2.2.1 = (Aj, sigma))
    (hW : wCur = matMul wNext Aj)
    (hinv : mSubINorm (matMul M wCur) ≤ INV_ERR_MAX)
    (hxExp : cdiv (Nat.mul 9 (Nat.add pb E_BOOT)) H_DEN < Nat.mul 16 ONE_N)
    (hEsup : mulUp (expUpperFp (cdiv (Nat.mul 9 (Nat.add pb E_BOOT)) H_DEN))
              (Nat.add (cdiv (Nat.mul 65536 (Nat.mul (mNorm M) Z)) (Nat.mul 65535 ONE_N)) (cdiv rho H_DEN)) < E_BOOT)
    (hZ : ‖wCur.apply (trajL u ((j : ℝ) / 8) - xCur.toR)‖ ≤ (Z : ℝ) / ONE_R) :
    let Ej := cdiv (Nat.mul 65536 (Nat.mul (mNorm M) Z)) (Nat.mul 65535 ONE_N)
    let Cg := expUpperFp (cdiv (Nat.mul 9 (Nat.add pb E_BOOT)) H_DEN)
    let Esup := mulUp Cg (Nat.add Ej (cdiv rho H_DEN))
    let innerA := Nat.add (Nat.add (mulUp sigma Ej) (cdiv (Nat.mul 9 (Nat.mul Esup Esup)) (Nat.mul 2 ONE_N))) rho
    let stepA := cdiv (Nat.mul Cg innerA) (Nat.mul H_DEN ONE_N)
    let Znext := Nat.add (Nat.add Z (mulUp (mNorm wNext) stepA)) (cdiv (Nat.mul 6 Ej) ONE_N)
    ‖wNext.apply (trajL u (((j + 1 : ℕ) : ℝ) / 8) - xNext.toR)‖ ≤ (Znext : ℝ) / ONE_R := by
  dsimp only
  have hO := ONE_R_pos
  set Ej := cdiv (Nat.mul 65536 (Nat.mul (mNorm M) Z)) (Nat.mul 65535 ONE_N)
  set xExp := cdiv (Nat.mul 9 (Nat.add pb E_BOOT)) H_DEN
  set Cg := expUpperFp xExp
  set Esup := mulUp Cg (Nat.add Ej (cdiv rho H_DEN))
  set innerA := Nat.add (Nat.add (mulUp sigma Ej) (cdiv (Nat.mul 9 (Nat.mul Esup Esup)) (Nat.mul 2 ONE_N))) rho
  set stepA := cdiv (Nat.mul Cg innerA) (Nat.mul H_DEN ONE_N)
  have hPsound := taylorPInfo_sound xCur uk
  rcases hPt : taylorPInfo xCur uk with ⟨xNext', fwdA, aNorms', rho', pb'⟩
  simp only [hPt] at hPsound hP hPhi
  rcases hP with ⟨hxN, hrho, hpb⟩
  rw [hxN, hrho, hpb] at hPsound
  rcases hPsound with ⟨hAlen, haNorms, hP0, hP1, hPpb, hPrho⟩
  have hPhiSound := taylorPhiInfo_sound dv fwdA (by rw [hAlen]; omega) hdv_pos
  dsimp only at hPhiSound
  rw [← haNorms, hPhi] at hPhiSound
  dsimp only at hPhiSound
  rcases hPhiSound with ⟨fwdW, _, hW0, hW1, hWdef⟩
  let tj : ℝ := (j : ℝ) / 8
  have ht1 : tj + 1 / 8 = ((j + 1 : ℕ) : ℝ) / 8 := by simp only [tj]; push_cast; ring
  let e : ℝ → Vec6 := fun s => trajL u (tj + s) - evalPolyV fwdA s
  let e' : ℝ → Vec6 := fun s => (u (j / 4) • Tvec + F_euler (trajL u (tj + s))) - evalPolyV' fwdA s
  have hsol := (trajL_spec u).2.2 j hj
  have he_deriv : ∀ s ∈ Icc (0 : ℝ) (1 / 8), HasDerivWithinAt e (e' s) (Icc 0 (1 / 8)) s := by
    intro s hs
    have hshift : HasDerivWithinAt (fun r : ℝ => tj + r) 1 (Icc 0 (1 / 8)) s := by
      simpa using (hasDerivWithinAt_id s (Icc 0 (1 / 8))).const_add tj
    have hmem : tj + s ∈ Icc ((j : ℝ) / 8) (((j + 1 : ℕ) : ℝ) / 8) := ⟨by dsimp [tj]; linarith [hs.1], by linarith [hs.2, ht1]⟩
    have hmaps : MapsTo (fun r : ℝ => tj + r) (Icc 0 (1 / 8)) (Icc ((j : ℝ) / 8) (((j + 1 : ℕ) : ℝ) / 8)) :=
      fun r hr => ⟨by dsimp [tj]; linarith [hr.1], by linarith [hr.2, ht1]⟩
    have hLcomp : HasDerivWithinAt (fun r => trajL u (tj + r)) (u (j / 4) • Tvec + F_euler (trajL u (tj + s))) (Icc 0 (1 / 8)) s := by
      simpa [Function.comp_def, one_smul] using (hsol (tj + s) hmem).scomp s hshift hmaps
    exact hLcomp.sub (hasDerivAt_evalPolyV fwdA s).hasDerivWithinAt
  have he_cont : ContinuousOn e (Icc 0 (1 / 8)) := fun s hs => (he_deriv s hs).continuousWithinAt
  have he_right : ∀ s ∈ Ico (0 : ℝ) (1 / 8), HasDerivWithinAt e (e' s) (Ici s) s :=
    fun s hs => (he_deriv s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
  have hEj_bound : ‖e 0‖ ≤ (Ej : ℝ) / ONE_R := by
    have h1 : ‖e 0‖ ≤ (65536 / 65535 : ℝ) * ((mNorm M : ℝ) / ONE_R) * ((Z : ℝ) / ONE_R) := by
      have h0 := norm_le_of_inv_err hinv (e := e 0)
      have he0 : e 0 = trajL u tj - xCur.toR := by simp [e, hP0]
      rw [he0] at h0 ⊢
      exact h0.trans (mul_le_mul_of_nonneg_left hZ (by positivity))
    refine h1.trans ?_
    have hc := cdiv_le (65536 * (mNorm M * Z)) (65535 * ONE_N) (by unfold ONE_N; decide)
    have hc' : (65536 * ((mNorm M : ℝ) * (Z : ℝ))) / (65535 * ONE_R) ≤ (Ej : ℝ) := by
      simpa only [Ej, ONE_R, nat_mul_eq, Nat.cast_mul, Nat.cast_ofNat] using hc
    calc (65536 / 65535 : ℝ) * ((mNorm M : ℝ) / ONE_R) * ((Z : ℝ) / ONE_R)
        = (65536 * ((mNorm M : ℝ) * (Z : ℝ))) / (65535 * ONE_R) / ONE_R := by ring
      _ ≤ (Ej : ℝ) / ONE_R := div_le_div_of_nonneg_right hc' ONE_R_pos.le
  have hCg_bound : Real.exp ((9 * ((pb : ℝ) / ONE_R) + 9 * ((E_BOOT : ℝ) / ONE_R)) * (1 / 8)) ≤ (Cg : ℝ) / ONE_R := by
    have hlexp : (9 * ((pb : ℝ) / ONE_R) + 9 * ((E_BOOT : ℝ) / ONE_R)) * (1 / 8) ≤ (xExp : ℝ) / ONE_R := by
      have hc := cdiv_le (9 * (pb + E_BOOT)) H_DEN (by unfold H_DEN; decide)
      have hc' : (9 * ((pb : ℝ) + (E_BOOT : ℝ))) / 8 ≤ (xExp : ℝ) := by
        simpa only [xExp, H_DEN, nat_mul_eq, nat_add_eq, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using hc
      calc (9 * ((pb : ℝ) / ONE_R) + 9 * ((E_BOOT : ℝ) / ONE_R)) * (1 / 8)
          = (9 * ((pb : ℝ) + (E_BOOT : ℝ))) / 8 / ONE_R := by ring
        _ ≤ (xExp : ℝ) / ONE_R := div_le_div_of_nonneg_right hc' ONE_R_pos.le
    exact (Real.exp_le_exp.mpr hlexp).trans (exp_le_expUpperFp xExp hxExp)
  have hEsup_ge : ((Cg : ℝ) / ONE_R) * ((Ej : ℝ) / ONE_R + ((rho : ℝ) / ONE_R) * (1 / 8)) ≤ (Esup : ℝ) / ONE_R := by
    have hrho8 : ((rho : ℝ) / ONE_R) * (1 / 8) ≤ (cdiv rho H_DEN : ℝ) / ONE_R := by
      have hc := cdiv_le rho H_DEN (by unfold H_DEN; decide)
      have hc' : (rho : ℝ) / 8 ≤ (cdiv rho H_DEN : ℝ) := by simpa only [H_DEN, Nat.cast_ofNat] using hc
      calc ((rho : ℝ) / ONE_R) * (1 / 8) = ((rho : ℝ) / 8) / ONE_R := by ring
        _ ≤ (cdiv rho H_DEN : ℝ) / ONE_R := div_le_div_of_nonneg_right hc' ONE_R_pos.le
    have hadd : (Ej : ℝ) / ONE_R + ((rho : ℝ) / ONE_R) * (1 / 8) ≤ ((Nat.add Ej (cdiv rho H_DEN) : Nat) : ℝ) / ONE_R := by
      simp only [nat_add_eq]; push_cast; rw [add_div]; linarith
    exact (mul_le_mul_of_nonneg_left hadd (by positivity)).trans (mulUp_le Cg (Nat.add Ej (cdiv rho H_DEN)))
  have hboot_strict : ((Cg : ℝ) / ONE_R) * ((Ej : ℝ) / ONE_R + ((rho : ℝ) / ONE_R) * (1 / 8)) < (E_BOOT : ℝ) / ONE_R := by
    have hlt : (Esup : ℝ) / ONE_R < (E_BOOT : ℝ) / ONE_R :=
      div_lt_div_of_pos_right (by exact_mod_cast hEsup) ONE_R_pos
    exact lt_of_le_of_lt hEsup_ge hlt
  have he_ode : ∀ s ∈ Ico (0 : ℝ) (1 / 8), ‖e s‖ ≤ (E_BOOT : ℝ) / ONE_R →
      ‖e' s‖ ≤ (9 * ((pb : ℝ) / ONE_R) + 9 * ((E_BOOT : ℝ) / ONE_R)) * ‖e s‖ + (rho : ℝ) / ONE_R := by
    intro s hs he_le
    have hsIcc : s ∈ Icc (0 : ℝ) (1 / 8) := ⟨hs.1, hs.2.le⟩
    have he'_eq : e' s = B_sym (evalPolyV fwdA s) (e s) + F_euler (e s) -
        (evalPolyV' fwdA s - (((uk : ℝ) / ONE_R) • Tvec + F_euler (evalPolyV fwdA s))) := by
      have hF : F_euler (trajL u (tj + s)) - F_euler (evalPolyV fwdA s) = B_sym (evalPolyV fwdA s) (e s) + F_euler (e s) := by
        have := F_euler_add (evalPolyV fwdA s) (e s)
        simpa [e, add_sub_cancel] using this
      simp only [e', hu_eq]
      have : ((uk : ℝ) / ONE_R) • Tvec + F_euler (trajL u (tj + s)) - evalPolyV' fwdA s =
          (F_euler (trajL u (tj + s)) - F_euler (evalPolyV fwdA s)) -
          (evalPolyV' fwdA s - (((uk : ℝ) / ONE_R) • Tvec + F_euler (evalPolyV fwdA s))) := by abel
      rw [this, hF]
    rw [he'_eq]
    have h1 : ‖B_sym (evalPolyV fwdA s) (e s)‖ ≤ 9 * ((pb : ℝ) / ONE_R) * ‖e s‖ :=
      (norm_B_sym_le _ _).trans (by gcongr; exact hPpb s hsIcc)
    have h2 : ‖F_euler (e s)‖ ≤ 9 * ((E_BOOT : ℝ) / ONE_R) * ‖e s‖ := by
      have := norm_F_euler_le (e s)
      nlinarith [norm_nonneg (e s)]
    have h3 := hPrho s hsIcc
    calc ‖B_sym (evalPolyV fwdA s) (e s) + F_euler (e s) - _‖
        ≤ ‖B_sym (evalPolyV fwdA s) (e s)‖ + ‖F_euler (e s)‖ + ‖_‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by linarith
  have he_sup_all : ∀ s ∈ Icc (0 : ℝ) (1 / 8), ‖e s‖ ≤ (Esup : ℝ) / ONE_R := by
    have hboot := bootstrap_ode_error (by norm_num) (by positivity) (by positivity) (by positivity)
      (by positivity) he_cont he_right hEj_bound he_ode hCg_bound hboot_strict
    intro s hs
    exact (hboot s hs).trans hEsup_ge
  -- Now bound eta(s) = e(s) - evalPolyM fwdW s (e 0)
  let η : ℝ → Vec6 := fun s => e s - evalPolyM fwdW s (e 0)
  let η' : ℝ → Vec6 := fun s => e' s - evalPolyM' fwdW s (e 0)
  have hη_deriv : ∀ s ∈ Ico (0 : ℝ) (1 / 8), HasDerivWithinAt η (η' s) (Ici s) s :=
    fun s hs => (he_right s hs).sub (hasDerivAt_evalPolyM fwdW (e 0) s).hasDerivWithinAt
  have hη_cont : ContinuousOn η (Icc 0 (1 / 8)) :=
    he_cont.sub (fun s _ => (hasDerivAt_evalPolyM fwdW (e 0) s).continuousAt.continuousWithinAt)
  have hη_0 : ‖η 0‖ ≤ 0 := by simp [η, hW0]
  have hη_ode : ∀ s ∈ Ico (0 : ℝ) (1 / 8),
      ‖η' s‖ ≤ (9 * ((pb : ℝ) / ONE_R)) * ‖η s‖ + (innerA : ℝ) / ONE_R := by
    intro s hs
    have hsIcc : s ∈ Icc (0 : ℝ) (1 / 8) := ⟨hs.1, hs.2.le⟩
    have hη'_eq : η' s = B_sym (evalPolyV fwdA s) (η s) -
        (evalPolyM' fwdW s (e 0) - B_sym (evalPolyV fwdA s) (evalPolyM fwdW s (e 0))) +
        F_euler (e s) - (evalPolyV' fwdA s - (((uk : ℝ) / ONE_R) • Tvec + F_euler (evalPolyV fwdA s))) := by
      have hF : F_euler (trajL u (tj + s)) - F_euler (evalPolyV fwdA s) = B_sym (evalPolyV fwdA s) (e s) + F_euler (e s) := by
        have := F_euler_add (evalPolyV fwdA s) (e s); simpa [e, add_sub_cancel] using this
      have hBη : B_sym (evalPolyV fwdA s) (η s) = B_sym (evalPolyV fwdA s) (e s) - B_sym (evalPolyV fwdA s) (evalPolyM fwdW s (e 0)) :=
        B_sym_sub_right _ _ _
      rw [hBη]
      simp only [η', e', hu_eq]
      have : ((uk : ℝ) / ONE_R) • Tvec + F_euler (trajL u (tj + s)) - evalPolyV' fwdA s =
          (F_euler (trajL u (tj + s)) - F_euler (evalPolyV fwdA s)) -
          (evalPolyV' fwdA s - (((uk : ℝ) / ONE_R) • Tvec + F_euler (evalPolyV fwdA s))) := by abel
      rw [this, hF]; abel
    rw [hη'_eq]
    have h1 : ‖B_sym (evalPolyV fwdA s) (η s)‖ ≤ 9 * ((pb : ℝ) / ONE_R) * ‖η s‖ :=
      (norm_B_sym_le _ _).trans (by gcongr; exact hPpb s hsIcc)
    have h2 : ‖evalPolyM' fwdW s (e 0) - B_sym (evalPolyV fwdA s) (evalPolyM fwdW s (e 0))‖ ≤
        (mulUp sigma Ej : ℝ) / ONE_R := by
      calc _ ≤ ((sigma : ℝ) / ONE_R) * ‖e 0‖ := hWdef s hsIcc (e 0)
        _ ≤ ((sigma : ℝ) / ONE_R) * ((Ej : ℝ) / ONE_R) := mul_le_mul_of_nonneg_left hEj_bound (by positivity)
        _ ≤ (mulUp sigma Ej : ℝ) / ONE_R := mulUp_le sigma Ej
    have h3 : ‖F_euler (e s)‖ ≤ (cdiv (Nat.mul 9 (Nat.mul Esup Esup)) (Nat.mul 2 ONE_N) : ℝ) / ONE_R := by
      have hfe : ‖F_euler (e s)‖ ≤ (9 / 2 : ℝ) * ((Esup : ℝ) / ONE_R) * ((Esup : ℝ) / ONE_R) :=
        (norm_F_euler_le (e s)).trans (by gcongr <;> exact he_sup_all s hsIcc)
      refine hfe.trans ?_
      have hc := cdiv_le (9 * (Esup * Esup)) (2 * ONE_N) (by unfold ONE_N; decide)
      have hc' : (9 * ((Esup : ℝ) * (Esup : ℝ))) / (2 * ONE_R) ≤ (cdiv (Nat.mul 9 (Nat.mul Esup Esup)) (Nat.mul 2 ONE_N) : ℝ) := by
        simpa only [ONE_R, nat_mul_eq, Nat.cast_mul, Nat.cast_ofNat] using hc
      calc (9 / 2 : ℝ) * ((Esup : ℝ) / ONE_R) * ((Esup : ℝ) / ONE_R)
          = (9 * ((Esup : ℝ) * (Esup : ℝ))) / (2 * ONE_R) / ONE_R := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hc' ONE_R_pos.le
    have h4 := hPrho s hsIcc
    have hsum_inner : (mulUp sigma Ej : ℝ) / ONE_R +
        (cdiv (Nat.mul 9 (Nat.mul Esup Esup)) (Nat.mul 2 ONE_N) : ℝ) / ONE_R + (rho : ℝ) / ONE_R =
        (innerA : ℝ) / ONE_R := by
      simp only [innerA, nat_add_eq]; push_cast; ring
    have htri : ‖B_sym (evalPolyV fwdA s) (η s) -
          (evalPolyM' fwdW s (e 0) - B_sym (evalPolyV fwdA s) (evalPolyM fwdW s (e 0))) +
          F_euler (e s) - (evalPolyV' fwdA s - (((uk : ℝ) / ONE_R) • Tvec + F_euler (evalPolyV fwdA s)))‖ ≤
        ‖B_sym (evalPolyV fwdA s) (η s)‖ +
        ‖evalPolyM' fwdW s (e 0) - B_sym (evalPolyV fwdA s) (evalPolyM fwdW s (e 0))‖ +
        ‖F_euler (e s)‖ + ‖evalPolyV' fwdA s - (((uk : ℝ) / ONE_R) • Tvec + F_euler (evalPolyV fwdA s))‖ := by
      calc _ ≤ ‖B_sym (evalPolyV fwdA s) (η s) - (evalPolyM' fwdW s (e 0) - B_sym (evalPolyV fwdA s) (evalPolyM fwdW s (e 0))) + F_euler (e s)‖ + ‖_‖ := norm_sub_le _ _
        _ ≤ ‖B_sym (evalPolyV fwdA s) (η s) - (evalPolyM' fwdW s (e 0) - B_sym (evalPolyV fwdA s) (evalPolyM fwdW s (e 0)))‖ + ‖F_euler (e s)‖ + ‖_‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ _ := add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
    linarith
  have hη_end : ‖η (1 / 8)‖ ≤ (stepA : ℝ) / ONE_R := by
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hη_cont hη_deriv hη_0 hη_ode
      (1 / 8) (right_mem_Icc.mpr (by norm_num))
    rw [sub_zero] at hgron
    have h1 : ‖η (1 / 8)‖ ≤ ((Cg : ℝ) / ONE_R) * (((innerA : ℝ) / ONE_R) * (1 / 8)) := by
      calc ‖η (1 / 8)‖ ≤ gronwallBound 0 (9 * ((pb : ℝ) / ONE_R)) ((innerA : ℝ) / ONE_R) (1 / 8) := hgron
        _ ≤ Real.exp ((9 * ((pb : ℝ) / ONE_R)) * (1 / 8)) * (0 + ((innerA : ℝ) / ONE_R) * (1 / 8)) :=
            gronwallBound_le_mul_exp le_rfl (by positivity) (by positivity) (by norm_num)
        _ ≤ ((Cg : ℝ) / ONE_R) * (((innerA : ℝ) / ONE_R) * (1 / 8)) := by
            rw [zero_add]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact (Real.exp_le_exp.mpr (by nlinarith [show (0 : ℝ) ≤ (E_BOOT : ℝ) / ONE_R by positivity])).trans hCg_bound
    refine h1.trans ?_
    have hc := cdiv_le (Cg * innerA) (H_DEN * ONE_N) (by unfold H_DEN ONE_N; decide)
    have hc' : ((Cg : ℝ) * (innerA : ℝ)) / (8 * ONE_R) ≤ (stepA : ℝ) := by
      simpa only [stepA, H_DEN, ONE_R, nat_mul_eq, Nat.cast_mul, Nat.cast_ofNat] using hc
    calc ((Cg : ℝ) / ONE_R) * (((innerA : ℝ) / ONE_R) * (1 / 8))
        = ((Cg : ℝ) * (innerA : ℝ)) / (8 * ONE_R) / ONE_R := by ring
      _ ≤ (stepA : ℝ) / ONE_R := div_le_div_of_nonneg_right hc' ONE_R_pos.le
  -- Combine into wNext.apply (e (1/8))
  have hη1 : η (1 / 8) = trajL u (((j + 1 : ℕ) : ℝ) / 8) - xNext.toR - Aj.apply (e 0) := by
    simp only [η, e, ht1, hP1, hW1]
  have hdecomp : wNext.apply (trajL u (((j + 1 : ℕ) : ℝ) / 8) - xNext.toR) =
      wCur.apply (e 0) + wNext.apply (η (1 / 8)) - (wCur.apply (e 0) - wNext.apply (Aj.apply (e 0))) := by
    have hlin : wNext.apply (η (1 / 8)) = wNext.apply (trajL u (((j + 1 : ℕ) : ℝ) / 8) - xNext.toR) -
        wNext.apply (Aj.apply (e 0)) := by
      rw [hη1]; simp only [M6.apply, Matrix.mulVec_sub]
    rw [hlin]; abel
  rw [hdecomp]
  have hterm1 : ‖wCur.apply (e 0)‖ ≤ (Z : ℝ) / ONE_R := by
    simpa [e, hP0] using hZ
  have hterm2 : ‖wNext.apply (η (1 / 8))‖ ≤ (mulUp (mNorm wNext) stepA : ℝ) / ONE_R := by
    calc _ ≤ ((mNorm wNext : ℝ) / ONE_R) * ‖η (1 / 8)‖ := norm_M6_apply_le _ _
      _ ≤ ((mNorm wNext : ℝ) / ONE_R) * ((stepA : ℝ) / ONE_R) := mul_le_mul_of_nonneg_left hη_end (by positivity)
      _ ≤ (mulUp (mNorm wNext) stepA : ℝ) / ONE_R := mulUp_le _ _
  have hterm3 : ‖wCur.apply (e 0) - wNext.apply (Aj.apply (e 0))‖ ≤ (cdiv (Nat.mul 6 Ej) ONE_N : ℝ) / ONE_R := by
    rw [hW]
    calc _ ≤ (6 / ONE_R) * ‖e 0‖ := norm_matMul_sub_le wNext Aj (e 0)
      _ ≤ (6 / ONE_R) * ((Ej : ℝ) / ONE_R) := mul_le_mul_of_nonneg_left hEj_bound (by positivity)
      _ ≤ (cdiv (Nat.mul 6 Ej) ONE_N : ℝ) / ONE_R := by
          have hc := cdiv_le (6 * Ej) ONE_N (by unfold ONE_N; decide)
          have hc' : (6 * (Ej : ℝ)) / ONE_R ≤ (cdiv (Nat.mul 6 Ej) ONE_N : ℝ) := by
            simpa only [ONE_R, nat_mul_eq, Nat.cast_mul, Nat.cast_ofNat] using hc
          calc (6 / ONE_R) * ((Ej : ℝ) / ONE_R) = (6 * (Ej : ℝ)) / ONE_R / ONE_R := by ring
            _ ≤ _ := div_le_div_of_nonneg_right hc' ONE_R_pos.le
  calc ‖wCur.apply (e 0) + wNext.apply (η (1 / 8)) - (wCur.apply (e 0) - wNext.apply (Aj.apply (e 0)))‖
      ≤ ‖wCur.apply (e 0)‖ + ‖wNext.apply (η (1 / 8))‖ + ‖wCur.apply (e 0) - wNext.apply (Aj.apply (e 0))‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (Z : ℝ) / ONE_R + (mulUp (mNorm wNext) stepA : ℝ) / ONE_R + (cdiv (Nat.mul 6 Ej) ONE_N : ℝ) / ONE_R := by linarith
    _ = ((Nat.add (Nat.add Z (mulUp (mNorm wNext) stepA)) (cdiv (Nat.mul 6 Ej) ONE_N) : Nat) : ℝ) / ONE_R := by
        simp only [nat_add_eq]; push_cast; ring

set_option maxHeartbeats 800000 in
lemma one_step_B {uBase : List Int} {j : ℕ} (hj : j < 400)
    {xCur xNext : V6} {Aj wCur wNext M V : M6} {rho sigma pb tau Z Lz : Nat} {gEnd : V6}
    (hP : (taylorPInfo xCur (uBase.getD (j / 4) 0)).1 = xNext ∧
          (taylorPInfo xCur (uBase.getD (j / 4) 0)).2.2.2.1 = rho ∧
          (taylorPInfo xCur (uBase.getD (j / 4) 0)).2.2.2.2 = pb)
    (hPhi : taylorPhiInfo 8 (mkJList 8 (taylorPInfo xCur (uBase.getD (j / 4) 0)).2.1)
              (taylorPInfo xCur (uBase.getD (j / 4) 0)).2.2.1 = (Aj, sigma))
    (hG : (match fcOfBin (j / 4) with
           | some _ => taylorGInfo 8 (mkJList 8 (taylorPInfo xCur (uBase.getD (j / 4) 0)).2.1)
                         (taylorPInfo xCur (uBase.getD (j / 4) 0)).2.2.1
           | none => (Z6, 0)) = (gEnd, tau))
    (hW : wCur = matMul wNext Aj)
    (hinv : mSubINorm (matMul M wCur) ≤ INV_ERR_MAX)
    (hxExp : cdiv (Nat.mul 9 (Nat.add pb E_BOOT)) H_DEN < Nat.mul 16 ONE_N)
    (hEpSup :
      let Ej := cdiv (Nat.mul 65536 (Nat.mul (mNorm M) Z)) (Nat.mul 65535 ONE_N)
      let Cg := expUpperFp (cdiv (Nat.mul 9 (Nat.add pb E_BOOT)) H_DEN)
      let Xij := cdiv (Nat.mul 65536 (Nat.mul (mNorm M) Lz)) (Nat.mul 65535 ONE_N)
      let Ep0 := Nat.add Ej (mulUp (Nat.add (mNorm V) Xij) DELTA_N)
      let chiDelta := match fcOfBin (j / 4) with | some _ => DELTA_N | none => 0
      mulUp Cg (Nat.add Ep0 (cdiv (Nat.add rho chiDelta) H_DEN)) < E_BOOT)
    (hZ : ‖wCur.apply (trajL (uParam uBase 0) ((j : ℝ) / 8) - xCur.toR)‖ ≤ (Z : ℝ) / ONE_R)
    (hLz : ∀ p q : Vec6, ‖p‖ ≤ (DELTA_N : ℝ) / ONE_R → ‖q‖ ≤ (DELTA_N : ℝ) / ONE_R →
      ‖wCur.apply (trajL (uParam uBase p) ((j : ℝ) / 8) - trajL (uParam uBase q) ((j : ℝ) / 8) - V.apply (p - q))‖ ≤
        ((Lz : ℝ) / ONE_R) * ‖p - q‖) :
    let Ej := cdiv (Nat.mul 65536 (Nat.mul (mNorm M) Z)) (Nat.mul 65535 ONE_N)
    let Cg := expUpperFp (cdiv (Nat.mul 9 (Nat.add pb E_BOOT)) H_DEN)
    let Xij := cdiv (Nat.mul 65536 (Nat.mul (mNorm M) Lz)) (Nat.mul 65535 ONE_N)
    let VpXi := Nat.add (mNorm V) Xij
    let Ep0 := Nat.add Ej (mulUp VpXi DELTA_N)
    let chiDelta := match fcOfBin (j / 4) with | some _ => DELTA_N | none => 0
    let EpSup := mulUp Cg (Nat.add Ep0 (cdiv (Nat.add rho chiDelta) H_DEN))
    let chiH := match fcOfBin (j / 4) with | some _ => Nat.div ONE_N H_DEN | none => 0
    let Dsup := mulUp Cg (Nat.add VpXi chiH)
    let innerB := Nat.add (Nat.add (mulUp sigma VpXi) tau) (cdiv (Nat.mul 9 (Nat.mul EpSup Dsup)) ONE_N)
    let stepB := Nat.add (cdiv (Nat.mul Cg innerB) (Nat.mul H_DEN ONE_N)) 6
    let LzNext := Nat.add (Nat.add Lz (mulUp (mNorm wNext) stepB)) (cdiv (Nat.mul 6 Xij) ONE_N)
    let Vnext := match fcOfBin (j / 4) with | some fc => addCol (matMul Aj V) fc gEnd | none => matMul Aj V
    ∀ p q : Vec6, ‖p‖ ≤ (DELTA_N : ℝ) / ONE_R → ‖q‖ ≤ (DELTA_N : ℝ) / ONE_R →
      ‖wNext.apply (trajL (uParam uBase p) (((j + 1 : ℕ) : ℝ) / 8) - trajL (uParam uBase q) (((j + 1 : ℕ) : ℝ) / 8) - Vnext.apply (p - q))‖ ≤
        ((LzNext : ℝ) / ONE_R) * ‖p - q‖ := by
  dsimp only
  have hO := ONE_R_pos
  set uk := uBase.getD (j / 4) 0
  set Ej := cdiv (Nat.mul 65536 (Nat.mul (mNorm M) Z)) (Nat.mul 65535 ONE_N)
  set xExp := cdiv (Nat.mul 9 (Nat.add pb E_BOOT)) H_DEN
  set Cg := expUpperFp xExp
  set Xij := cdiv (Nat.mul 65536 (Nat.mul (mNorm M) Lz)) (Nat.mul 65535 ONE_N)
  set VpXi := Nat.add (mNorm V) Xij
  set Ep0 := Nat.add Ej (mulUp VpXi DELTA_N)
  set chiDelta := match fcOfBin (j / 4) with | some _ => DELTA_N | none => 0
  set EpSup := mulUp Cg (Nat.add Ep0 (cdiv (Nat.add rho chiDelta) H_DEN))
  set chiH := match fcOfBin (j / 4) with | some _ => Nat.div ONE_N H_DEN | none => 0
  set Dsup := mulUp Cg (Nat.add VpXi chiH)
  set innerB := Nat.add (Nat.add (mulUp sigma VpXi) tau) (cdiv (Nat.mul 9 (Nat.mul EpSup Dsup)) ONE_N)
  set stepB := Nat.add (cdiv (Nat.mul Cg innerB) (Nat.mul H_DEN ONE_N)) 6
  set Vnext := match fcOfBin (j / 4) with | some fc => addCol (matMul Aj V) fc gEnd | none => matMul Aj V
  have hPsound := taylorPInfo_sound xCur uk
  rcases hPt : taylorPInfo xCur uk with ⟨xNext', fwdA, aNorms', rho', pb'⟩
  simp only [hPt] at hPsound hP hPhi hG
  rcases hP with ⟨hxN, hrho, hpb⟩
  rw [hxN, hrho, hpb] at hPsound
  rcases hPsound with ⟨hAlen, haNorms, hP0, hP1, hPpb, hPrho⟩
  have hPhiSound := taylorPhiInfo_sound 8 fwdA (by rw [hAlen]; omega) (by omega)
  dsimp only at hPhiSound
  rw [← haNorms, hPhi] at hPhiSound
  dsimp only at hPhiSound
  rcases hPhiSound with ⟨fwdW, _, hW0, hW1, hWdef⟩
  let tj : ℝ := (j : ℝ) / 8
  have ht1 : tj + 1 / 8 = ((j + 1 : ℕ) : ℝ) / 8 := by simp only [tj]; push_cast; ring
  have hCg_bound : Real.exp ((9 * ((pb : ℝ) / ONE_R) + 9 * ((E_BOOT : ℝ) / ONE_R)) * (1 / 8)) ≤ (Cg : ℝ) / ONE_R := by
    have hlexp : (9 * ((pb : ℝ) / ONE_R) + 9 * ((E_BOOT : ℝ) / ONE_R)) * (1 / 8) ≤ (xExp : ℝ) / ONE_R := by
      have hc := cdiv_le (9 * (pb + E_BOOT)) H_DEN (by unfold H_DEN; decide)
      have hc' : (9 * ((pb : ℝ) + (E_BOOT : ℝ))) / 8 ≤ (xExp : ℝ) := by
        simpa only [xExp, H_DEN, nat_mul_eq, nat_add_eq, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using hc
      calc (9 * ((pb : ℝ) / ONE_R) + 9 * ((E_BOOT : ℝ) / ONE_R)) * (1 / 8)
          = (9 * ((pb : ℝ) + (E_BOOT : ℝ))) / 8 / ONE_R := by ring
        _ ≤ (xExp : ℝ) / ONE_R := div_le_div_of_nonneg_right hc' ONE_R_pos.le
    exact (Real.exp_le_exp.mpr hlexp).trans (exp_le_expUpperFp xExp hxExp)
  have hEj_bound : ‖trajL (uParam uBase 0) tj - xCur.toR‖ ≤ (Ej : ℝ) / ONE_R := by
    have h0 := norm_le_of_inv_err hinv (e := trajL (uParam uBase 0) tj - xCur.toR)
    have h1 := h0.trans (mul_le_mul_of_nonneg_left hZ (by positivity))
    refine h1.trans ?_
    have hc := cdiv_le (65536 * (mNorm M * Z)) (65535 * ONE_N) (by unfold ONE_N; decide)
    have hc' : (65536 * ((mNorm M : ℝ) * (Z : ℝ))) / (65535 * ONE_R) ≤ (Ej : ℝ) := by
      simpa only [Ej, ONE_R, nat_mul_eq, Nat.cast_mul, Nat.cast_ofNat] using hc
    calc (65536 / 65535 : ℝ) * ((mNorm M : ℝ) / ONE_R) * ((Z : ℝ) / ONE_R)
        = (65536 * ((mNorm M : ℝ) * (Z : ℝ))) / (65535 * ONE_R) / ONE_R := by ring
      _ ≤ (Ej : ℝ) / ONE_R := div_le_div_of_nonneg_right hc' ONE_R_pos.le
  have hXi_bound : ∀ p q : Vec6, ‖p‖ ≤ (DELTA_N : ℝ) / ONE_R → ‖q‖ ≤ (DELTA_N : ℝ) / ONE_R →
      ‖trajL (uParam uBase p) tj - trajL (uParam uBase q) tj - V.apply (p - q)‖ ≤ ((Xij : ℝ) / ONE_R) * ‖p - q‖ := by
    intro p q hp hq
    have h0 := norm_le_of_inv_err hinv (e := trajL (uParam uBase p) tj - trajL (uParam uBase q) tj - V.apply (p - q))
    have h1 := h0.trans (mul_le_mul_of_nonneg_left (hLz p q hp hq) (by positivity))
    refine h1.trans ?_
    have hc := cdiv_le (65536 * (mNorm M * Lz)) (65535 * ONE_N) (by unfold ONE_N; decide)
    have hc' : (65536 * ((mNorm M : ℝ) * (Lz : ℝ))) / (65535 * ONE_R) ≤ (Xij : ℝ) := by
      simpa only [Xij, ONE_R, nat_mul_eq, Nat.cast_mul, Nat.cast_ofNat] using hc
    have h2 : (65536 / 65535 : ℝ) * ((mNorm M : ℝ) / ONE_R) * ((Lz : ℝ) / ONE_R) ≤ (Xij : ℝ) / ONE_R := by
      calc (65536 / 65535 : ℝ) * ((mNorm M : ℝ) / ONE_R) * ((Lz : ℝ) / ONE_R)
          = (65536 * ((mNorm M : ℝ) * (Lz : ℝ))) / (65535 * ONE_R) / ONE_R := by ring
        _ ≤ (Xij : ℝ) / ONE_R := div_le_div_of_nonneg_right hc' ONE_R_pos.le
    calc (65536 / 65535 : ℝ) * ((mNorm M : ℝ) / ONE_R) * (((Lz : ℝ) / ONE_R) * ‖p - q‖)
        = ((65536 / 65535 : ℝ) * ((mNorm M : ℝ) / ONE_R) * ((Lz : ℝ) / ONE_R)) * ‖p - q‖ := by ring
      _ ≤ ((Xij : ℝ) / ONE_R) * ‖p - q‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have hDiff0_bound : ∀ p q : Vec6, ‖p‖ ≤ (DELTA_N : ℝ) / ONE_R → ‖q‖ ≤ (DELTA_N : ℝ) / ONE_R →
      ‖trajL (uParam uBase p) tj - trajL (uParam uBase q) tj‖ ≤ ((VpXi : ℝ) / ONE_R) * ‖p - q‖ := by
    intro p q hp hq
    have hsplit : trajL (uParam uBase p) tj - trajL (uParam uBase q) tj =
        V.apply (p - q) + (trajL (uParam uBase p) tj - trajL (uParam uBase q) tj - V.apply (p - q)) := by abel
    rw [hsplit]
    calc _ ≤ ‖V.apply (p - q)‖ + ‖trajL (uParam uBase p) tj - trajL (uParam uBase q) tj - V.apply (p - q)‖ := norm_add_le _ _
      _ ≤ ((mNorm V : ℝ) / ONE_R) * ‖p - q‖ + ((Xij : ℝ) / ONE_R) * ‖p - q‖ :=
          add_le_add (norm_M6_apply_le V (p - q)) (hXi_bound p q hp hq)
      _ = ((VpXi : ℝ) / ONE_R) * ‖p - q‖ := by simp only [VpXi, nat_add_eq]; push_cast; ring
  -- Step 1: Bound ||L_p(tj + s) - P_j(s)|| <= EpSup / ONE_R for all p in closedBall 0 delta!
  have hEp_sup_all : ∀ p : Vec6, ‖p‖ ≤ (DELTA_N : ℝ) / ONE_R →
      ∀ s ∈ Icc (0 : ℝ) (1 / 8), ‖trajL (uParam uBase p) (tj + s) - evalPolyV fwdA s‖ ≤ (EpSup : ℝ) / ONE_R := by
    intro p hp
    let ep : ℝ → Vec6 := fun s => trajL (uParam uBase p) (tj + s) - evalPolyV fwdA s
    let ep' : ℝ → Vec6 := fun s => (uParam uBase p (j / 4) • Tvec + F_euler (trajL (uParam uBase p) (tj + s))) - evalPolyV' fwdA s
    have hsolp := (trajL_spec (uParam uBase p)).2.2 j hj
    have hep_deriv : ∀ s ∈ Icc (0 : ℝ) (1 / 8), HasDerivWithinAt ep (ep' s) (Icc 0 (1 / 8)) s := by
      intro s hs
      have hshift : HasDerivWithinAt (fun r : ℝ => tj + r) 1 (Icc 0 (1 / 8)) s := by
        simpa using (hasDerivWithinAt_id s (Icc 0 (1 / 8))).const_add tj
      have hmem : tj + s ∈ Icc ((j : ℝ) / 8) (((j + 1 : ℕ) : ℝ) / 8) := ⟨by dsimp [tj]; linarith [hs.1], by linarith [hs.2, ht1]⟩
      have hmaps : MapsTo (fun r : ℝ => tj + r) (Icc 0 (1 / 8)) (Icc ((j : ℝ) / 8) (((j + 1 : ℕ) : ℝ) / 8)) :=
        fun r hr => ⟨by dsimp [tj]; linarith [hr.1], by linarith [hr.2, ht1]⟩
      have hLcomp : HasDerivWithinAt (fun r => trajL (uParam uBase p) (tj + r))
          (uParam uBase p (j / 4) • Tvec + F_euler (trajL (uParam uBase p) (tj + s))) (Icc 0 (1 / 8)) s := by
        simpa [Function.comp_def, one_smul] using (hsolp (tj + s) hmem).scomp s hshift hmaps
      exact hLcomp.sub (hasDerivAt_evalPolyV fwdA s).hasDerivWithinAt
    have hep_cont : ContinuousOn ep (Icc 0 (1 / 8)) := fun s hs => (hep_deriv s hs).continuousWithinAt
    have hep_right : ∀ s ∈ Ico (0 : ℝ) (1 / 8), HasDerivWithinAt ep (ep' s) (Ici s) s :=
      fun s hs => (hep_deriv s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
    have hep0 : ‖ep 0‖ ≤ (Ep0 : ℝ) / ONE_R := by
      have h0 : ep 0 = (trajL (uParam uBase p) tj - trajL (uParam uBase 0) tj) + (trajL (uParam uBase 0) tj - xCur.toR) := by
        simp [ep, hP0]
      rw [h0]
      have hdiffp := hDiff0_bound p 0 hp (by simpa using div_nonneg (Nat.cast_nonneg _) ONE_R_pos.le)
      rw [sub_zero] at hdiffp
      calc _ ≤ ‖trajL (uParam uBase p) tj - trajL (uParam uBase 0) tj‖ + ‖trajL (uParam uBase 0) tj - xCur.toR‖ := norm_add_le _ _
        _ ≤ ((VpXi : ℝ) / ONE_R) * ((DELTA_N : ℝ) / ONE_R) + (Ej : ℝ) / ONE_R :=
            add_le_add (hdiffp.trans (mul_le_mul_of_nonneg_left hp (by positivity))) hEj_bound
        _ ≤ (mulUp VpXi DELTA_N : ℝ) / ONE_R + (Ej : ℝ) / ONE_R := add_le_add (mulUp_le VpXi DELTA_N) le_rfl
        _ = (Ep0 : ℝ) / ONE_R := by simp only [Ep0, nat_add_eq]; push_cast; ring
    have hu_diff : |uParam uBase p (j / 4) - (uk : ℝ) / ONE_R| ≤ (chiDelta : ℝ) / ONE_R := by
      rw [← uParam_zero uBase (j / 4), uParam_sub]
      cases hfc : fcOfBin (j / 4) with
      | none => simp [chiDelta, hfc]
      | some fc =>
        have hlt := fcOfBin_lt_six (j / 4) hfc
        simp only [chiDelta, hfc, hlt, ↓reduceDIte, sub_zero]
        have hcoord : |p ⟨fc, hlt⟩| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm p ⟨fc, hlt⟩
        exact hcoord.trans hp
    have hep_ode : ∀ s ∈ Ico (0 : ℝ) (1 / 8), ‖ep s‖ ≤ (E_BOOT : ℝ) / ONE_R →
        ‖ep' s‖ ≤ (9 * ((pb : ℝ) / ONE_R) + 9 * ((E_BOOT : ℝ) / ONE_R)) * ‖ep s‖ + ((Nat.add rho chiDelta : Nat) : ℝ) / ONE_R := by
      intro s hs hle
      have hsIcc : s ∈ Icc (0 : ℝ) (1 / 8) := ⟨hs.1, hs.2.le⟩
      have hep'_eq : ep' s = B_sym (evalPolyV fwdA s) (ep s) + F_euler (ep s) +
          (uParam uBase p (j / 4) - (uk : ℝ) / ONE_R) • Tvec -
          (evalPolyV' fwdA s - (((uk : ℝ) / ONE_R) • Tvec + F_euler (evalPolyV fwdA s))) := by
        have hF : F_euler (trajL (uParam uBase p) (tj + s)) - F_euler (evalPolyV fwdA s) =
            B_sym (evalPolyV fwdA s) (ep s) + F_euler (ep s) := by
          have := F_euler_add (evalPolyV fwdA s) (ep s); simpa [ep, add_sub_cancel] using this
        simp only [ep']
        have hsub : uParam uBase p (j / 4) • Tvec + F_euler (trajL (uParam uBase p) (tj + s)) - evalPolyV' fwdA s =
            (F_euler (trajL (uParam uBase p) (tj + s)) - F_euler (evalPolyV fwdA s)) +
            (uParam uBase p (j / 4) - (uk : ℝ) / ONE_R) • Tvec -
            (evalPolyV' fwdA s - (((uk : ℝ) / ONE_R) • Tvec + F_euler (evalPolyV fwdA s))) := by
          rw [sub_smul]; abel
        rw [hsub, hF]
      rw [hep'_eq]
      have h1 : ‖B_sym (evalPolyV fwdA s) (ep s)‖ ≤ 9 * ((pb : ℝ) / ONE_R) * ‖ep s‖ :=
        (norm_B_sym_le _ _).trans (by gcongr; exact hPpb s hsIcc)
      have h2 : ‖F_euler (ep s)‖ ≤ 9 * ((E_BOOT : ℝ) / ONE_R) * ‖ep s‖ := by
        have := norm_F_euler_le (ep s); nlinarith [norm_nonneg (ep s)]
      have h3 : ‖(uParam uBase p (j / 4) - (uk : ℝ) / ONE_R) • Tvec‖ ≤ (chiDelta : ℝ) / ONE_R := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |uParam uBase p (j / 4) - (uk : ℝ) / ONE_R| * ‖Tvec‖
            ≤ ((chiDelta : ℝ) / ONE_R) * 1 := mul_le_mul hu_diff norm_Tvec_le (norm_nonneg _) (by positivity)
          _ = (chiDelta : ℝ) / ONE_R := mul_one _
      have h4 := hPrho s hsIcc
      have htri : ‖B_sym (evalPolyV fwdA s) (ep s) + F_euler (ep s) +
            (uParam uBase p (j / 4) - (uk : ℝ) / ONE_R) • Tvec -
            (evalPolyV' fwdA s - (((uk : ℝ) / ONE_R) • Tvec + F_euler (evalPolyV fwdA s)))‖ ≤
          ‖B_sym (evalPolyV fwdA s) (ep s)‖ + ‖F_euler (ep s)‖ +
          ‖(uParam uBase p (j / 4) - (uk : ℝ) / ONE_R) • Tvec‖ +
          ‖evalPolyV' fwdA s - (((uk : ℝ) / ONE_R) • Tvec + F_euler (evalPolyV fwdA s))‖ := by
        calc _ ≤ ‖B_sym (evalPolyV fwdA s) (ep s) + F_euler (ep s) + (uParam uBase p (j / 4) - (uk : ℝ) / ONE_R) • Tvec‖ +
              ‖evalPolyV' fwdA s - (((uk : ℝ) / ONE_R) • Tvec + F_euler (evalPolyV fwdA s))‖ := norm_sub_le _ _
          _ ≤ ‖B_sym (evalPolyV fwdA s) (ep s) + F_euler (ep s)‖ +
              ‖(uParam uBase p (j / 4) - (uk : ℝ) / ONE_R) • Tvec‖ +
              ‖evalPolyV' fwdA s - (((uk : ℝ) / ONE_R) • Tvec + F_euler (evalPolyV fwdA s))‖ := add_le_add (norm_add_le _ _) le_rfl
          _ ≤ _ := add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      have hcast : ((Nat.add rho chiDelta : Nat) : ℝ) / ONE_R = (rho : ℝ) / ONE_R + (chiDelta : ℝ) / ONE_R := by
        simp only [nat_add_eq]; push_cast; rw [add_div]
      linarith
    have hEp_ge : ((Cg : ℝ) / ONE_R) * ((Ep0 : ℝ) / ONE_R + (((Nat.add rho chiDelta : Nat) : ℝ) / ONE_R) * (1 / 8)) ≤ (EpSup : ℝ) / ONE_R := by
      have hc := cdiv_le (Nat.add rho chiDelta) H_DEN (by unfold H_DEN; decide)
      have hc' : (((Nat.add rho chiDelta : Nat) : ℝ) / 8) ≤ (cdiv (Nat.add rho chiDelta) H_DEN : ℝ) := by
        simpa only [H_DEN, Nat.cast_ofNat] using hc
      have hadd : (Ep0 : ℝ) / ONE_R + (((Nat.add rho chiDelta : Nat) : ℝ) / ONE_R) * (1 / 8) ≤
          ((Nat.add Ep0 (cdiv (Nat.add rho chiDelta) H_DEN) : Nat) : ℝ) / ONE_R := by
        simp only [nat_add_eq]; push_cast
        conv_rhs => rw [add_div]
        have : (((rho : ℝ) + (chiDelta : ℝ)) / ONE_R) * (1 / 8) ≤ (cdiv (rho + chiDelta) H_DEN : ℝ) / ONE_R := by
          calc (((rho : ℝ) + (chiDelta : ℝ)) / ONE_R) * (1 / 8) =
              (((rho : ℝ) + (chiDelta : ℝ)) / 8) / ONE_R := by ring
            _ ≤ _ := div_le_div_of_nonneg_right (by simpa only [nat_add_eq, Nat.cast_add] using hc') ONE_R_pos.le
        linarith
      exact (mul_le_mul_of_nonneg_left hadd (by positivity)).trans (mulUp_le Cg _)
    have hboot_strict : ((Cg : ℝ) / ONE_R) * ((Ep0 : ℝ) / ONE_R + (((Nat.add rho chiDelta : Nat) : ℝ) / ONE_R) * (1 / 8)) < (E_BOOT : ℝ) / ONE_R := by
      exact lt_of_le_of_lt hEp_ge (div_lt_div_of_pos_right (by exact_mod_cast hEpSup) ONE_R_pos)
    have hboot := bootstrap_ode_error (by norm_num) (by positivity) (by positivity) (by positivity)
      (by positivity) hep_cont hep_right hep0 hep_ode hCg_bound hboot_strict
    intro s hs
    exact (hboot s hs).trans hEp_ge
  -- Step 2: Now fix p, q and bound Delta(s) = L_p(tj + s) - L_q(tj + s) and xi_{j+1} - Aj xi_j!
  intro p q hp hq
  let w : Vec6 := p - q
  let Δ : ℝ → Vec6 := fun s => trajL (uParam uBase p) (tj + s) - trajL (uParam uBase q) (tj + s)
  let Δ' : ℝ → Vec6 := fun s =>
    (uParam uBase p (j / 4) - uParam uBase q (j / 4)) • Tvec +
      (F_euler (trajL (uParam uBase p) (tj + s)) - F_euler (trajL (uParam uBase q) (tj + s)))
  have hΔ_deriv : ∀ s ∈ Icc (0 : ℝ) (1 / 8), HasDerivWithinAt Δ (Δ' s) (Icc 0 (1 / 8)) s := by
    intro s hs
    have hshift : HasDerivWithinAt (fun r : ℝ => tj + r) 1 (Icc 0 (1 / 8)) s := by
      simpa using (hasDerivWithinAt_id s (Icc 0 (1 / 8))).const_add tj
    have hmem : tj + s ∈ Icc ((j : ℝ) / 8) (((j + 1 : ℕ) : ℝ) / 8) := ⟨by dsimp [tj]; linarith [hs.1], by linarith [hs.2, ht1]⟩
    have hmaps : MapsTo (fun r : ℝ => tj + r) (Icc 0 (1 / 8)) (Icc ((j : ℝ) / 8) (((j + 1 : ℕ) : ℝ) / 8)) :=
      fun r hr => ⟨by dsimp [tj]; linarith [hr.1], by linarith [hr.2, ht1]⟩
    have hp_d : HasDerivWithinAt (fun r => trajL (uParam uBase p) (tj + r))
        (uParam uBase p (j / 4) • Tvec + F_euler (trajL (uParam uBase p) (tj + s))) (Icc 0 (1 / 8)) s := by
      simpa [Function.comp_def, one_smul] using ((trajL_spec (uParam uBase p)).2.2 j hj (tj + s) hmem).scomp s hshift hmaps
    have hq_d : HasDerivWithinAt (fun r => trajL (uParam uBase q) (tj + r))
        (uParam uBase q (j / 4) • Tvec + F_euler (trajL (uParam uBase q) (tj + s))) (Icc 0 (1 / 8)) s := by
      simpa [Function.comp_def, one_smul] using ((trajL_spec (uParam uBase q)).2.2 j hj (tj + s) hmem).scomp s hshift hmaps
    have hsub := hp_d.sub hq_d
    have hEqD : (uParam uBase p (j / 4) • Tvec + F_euler (trajL (uParam uBase p) (tj + s))) -
        (uParam uBase q (j / 4) • Tvec + F_euler (trajL (uParam uBase q) (tj + s))) = Δ' s := by
      simp only [Δ', sub_smul]; abel
    rwa [hEqD] at hsub
  have hΔ_cont : ContinuousOn Δ (Icc 0 (1 / 8)) := fun s hs => (hΔ_deriv s hs).continuousWithinAt
  have hΔ_right : ∀ s ∈ Ico (0 : ℝ) (1 / 8), HasDerivWithinAt Δ (Δ' s) (Ici s) s :=
    fun s hs => (hΔ_deriv s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
  have hmid_err : ∀ s ∈ Icc (0 : ℝ) (1 / 8),
      ‖(1 / 2 : ℝ) • (trajL (uParam uBase p) (tj + s) + trajL (uParam uBase q) (tj + s)) - evalPolyV fwdA s‖ ≤
        (EpSup : ℝ) / ONE_R := by
    intro s hs
    have heq : (1 / 2 : ℝ) • (trajL (uParam uBase p) (tj + s) + trajL (uParam uBase q) (tj + s)) - evalPolyV fwdA s =
        (1 / 2 : ℝ) • ((trajL (uParam uBase p) (tj + s) - evalPolyV fwdA s) +
                       (trajL (uParam uBase q) (tj + s) - evalPolyV fwdA s)) := by
      rw [smul_add, smul_add, smul_sub, smul_sub]; module
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [norm_add_le (trajL (uParam uBase p) (tj + s) - evalPolyV fwdA s)
      (trajL (uParam uBase q) (tj + s) - evalPolyV fwdA s), hEp_sup_all p hp s hs, hEp_sup_all q hq s hs]
  have hEp_lt_boot : (EpSup : ℝ) / ONE_R ≤ (E_BOOT : ℝ) / ONE_R :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_of_lt hEpSup) ONE_R_pos.le
  have hchi_w : |uParam uBase p (j / 4) - uParam uBase q (j / 4)| ≤ (if (fcOfBin (j / 4)).isSome then (1 : ℝ) else 0) * ‖w‖ := by
    rw [uParam_sub]
    cases hfc : fcOfBin (j / 4) with
    | none => simp
    | some fc =>
      have hlt := fcOfBin_lt_six (j / 4) hfc
      simp only [hlt, ↓reduceDIte, Option.isSome_some, one_mul]
      simpa [w, Real.norm_eq_abs] using norm_le_pi_norm (p - q) ⟨fc, hlt⟩
  have hchi_nn : 0 ≤ (if (fcOfBin (j / 4)).isSome then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have hΔ_sup : ∀ s ∈ Icc (0 : ℝ) (1 / 8), ‖Δ s‖ ≤ ((Dsup : ℝ) / ONE_R) * ‖w‖ := by
    have hΔ0 : ‖Δ 0‖ ≤ ((VpXi : ℝ) / ONE_R) * ‖w‖ := by simpa [Δ, w] using hDiff0_bound p q hp hq
    have hΔ_ode : ∀ s ∈ Ico (0 : ℝ) (1 / 8),
        ‖Δ' s‖ ≤ (9 * ((pb : ℝ) / ONE_R) + 9 * ((E_BOOT : ℝ) / ONE_R)) * ‖Δ s‖ +
          (if (fcOfBin (j / 4)).isSome then (1 : ℝ) else 0) * ‖w‖ := by
      intro s hs
      have hsIcc : s ∈ Icc (0 : ℝ) (1 / 8) := ⟨hs.1, hs.2.le⟩
      have hFsub : F_euler (trajL (uParam uBase p) (tj + s)) - F_euler (trajL (uParam uBase q) (tj + s)) =
          B_sym (evalPolyV fwdA s) (Δ s) +
          B_sym ((1 / 2 : ℝ) • (trajL (uParam uBase p) (tj + s) + trajL (uParam uBase q) (tj + s)) - evalPolyV fwdA s) (Δ s) := by
        rw [F_euler_sub, ← B_sym_add_left]
        congr 1; abel
      have hΔ'_eq : Δ' s = (uParam uBase p (j / 4) - uParam uBase q (j / 4)) • Tvec +
          B_sym (evalPolyV fwdA s) (Δ s) +
          B_sym ((1 / 2 : ℝ) • (trajL (uParam uBase p) (tj + s) + trajL (uParam uBase q) (tj + s)) - evalPolyV fwdA s) (Δ s) := by
        simp only [Δ', hFsub]; abel
      rw [hΔ'_eq]
      have h1 : ‖(uParam uBase p (j / 4) - uParam uBase q (j / 4)) • Tvec‖ ≤ (if (fcOfBin (j / 4)).isSome then (1 : ℝ) else 0) * ‖w‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        calc _ ≤ ((if (fcOfBin (j / 4)).isSome then (1 : ℝ) else 0) * ‖w‖) * 1 :=
              mul_le_mul hchi_w norm_Tvec_le (norm_nonneg _) (mul_nonneg hchi_nn (norm_nonneg _))
          _ = _ := mul_one _
      have h2 : ‖B_sym (evalPolyV fwdA s) (Δ s)‖ ≤ 9 * ((pb : ℝ) / ONE_R) * ‖Δ s‖ :=
        (norm_B_sym_le _ _).trans (by gcongr; exact hPpb s hsIcc)
      have h3 : ‖B_sym ((1 / 2 : ℝ) • (trajL (uParam uBase p) (tj + s) + trajL (uParam uBase q) (tj + s)) - evalPolyV fwdA s) (Δ s)‖ ≤
          9 * ((E_BOOT : ℝ) / ONE_R) * ‖Δ s‖ :=
        (norm_B_sym_le _ _).trans (by gcongr; exact (hmid_err s hsIcc).trans hEp_lt_boot)
      have htri : ‖(uParam uBase p (j / 4) - uParam uBase q (j / 4)) • Tvec + B_sym (evalPolyV fwdA s) (Δ s) +
            B_sym ((1 / 2 : ℝ) • (trajL (uParam uBase p) (tj + s) + trajL (uParam uBase q) (tj + s)) - evalPolyV fwdA s) (Δ s)‖ ≤
          ‖(uParam uBase p (j / 4) - uParam uBase q (j / 4)) • Tvec‖ +
          ‖B_sym (evalPolyV fwdA s) (Δ s)‖ +
          ‖B_sym ((1 / 2 : ℝ) • (trajL (uParam uBase p) (tj + s) + trajL (uParam uBase q) (tj + s)) - evalPolyV fwdA s) (Δ s)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      linarith
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hΔ_cont hΔ_right hΔ0 hΔ_ode s hs
    rw [sub_zero] at hgron
    have hchiH_eq : ((if (fcOfBin (j / 4)).isSome then (1 : ℝ) else 0) * (1 / 8)) = (chiH : ℝ) / ONE_R := by
      cases hfc : fcOfBin (j / 4) with
      | none => simp [chiH, hfc]
      | some _ =>
        simp only [chiH, hfc, Option.isSome_some, ↓reduceIte, one_mul]
        have hdiv : Nat.div ONE_N H_DEN * H_DEN = ONE_N := by unfold ONE_N H_DEN; decide
        have hr : (Nat.div ONE_N H_DEN : ℝ) * 8 = ONE_R := by unfold ONE_R; exact_mod_cast hdiv
        field_simp [ONE_R_ne_zero]; linarith
    have h1 : ‖Δ s‖ ≤ ((Cg : ℝ) / ONE_R) * (((Nat.add VpXi chiH : Nat) : ℝ) / ONE_R) * ‖w‖ := by
      calc ‖Δ s‖ ≤ gronwallBound (((VpXi : ℝ) / ONE_R) * ‖w‖) (9 * ((pb : ℝ) / ONE_R) + 9 * ((E_BOOT : ℝ) / ONE_R))
              ((if (fcOfBin (j / 4)).isSome then (1 : ℝ) else 0) * ‖w‖) s := hgron
        _ ≤ Real.exp ((9 * ((pb : ℝ) / ONE_R) + 9 * ((E_BOOT : ℝ) / ONE_R)) * s) *
              (((VpXi : ℝ) / ONE_R) * ‖w‖ + (if (fcOfBin (j / 4)).isSome then (1 : ℝ) else 0) * ‖w‖ * s) :=
            gronwallBound_le_mul_exp (by positivity) (by positivity) (by positivity) hs0
        _ ≤ ((Cg : ℝ) / ONE_R) * (((VpXi : ℝ) / ONE_R + (chiH : ℝ) / ONE_R) * ‖w‖) := by
            have hexp_s : Real.exp ((9 * ((pb : ℝ) / ONE_R) + 9 * ((E_BOOT : ℝ) / ONE_R)) * s) ≤ (Cg : ℝ) / ONE_R :=
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (by positivity))).trans hCg_bound
            have hlin : ((VpXi : ℝ) / ONE_R) * ‖w‖ + (if (fcOfBin (j / 4)).isSome then (1 : ℝ) else 0) * ‖w‖ * s ≤
                ((VpXi : ℝ) / ONE_R + (chiH : ℝ) / ONE_R) * ‖w‖ := by
              rw [← hchiH_eq]
              have : (if (fcOfBin (j / 4)).isSome then (1 : ℝ) else 0) * ‖w‖ * s ≤
                  (if (fcOfBin (j / 4)).isSome then (1 : ℝ) else 0) * ‖w‖ * (1 / 8) :=
                mul_le_mul_of_nonneg_left hs.2 (by positivity)
              linarith
            exact mul_le_mul hexp_s hlin (by positivity) (by positivity)
        _ = ((Cg : ℝ) / ONE_R) * (((Nat.add VpXi chiH : Nat) : ℝ) / ONE_R) * ‖w‖ := by simp only [nat_add_eq]; push_cast; ring
    exact h1.trans (mul_le_mul_of_nonneg_right (mulUp_le Cg (Nat.add VpXi chiH)) (norm_nonneg _))
  -- Step 3: Build G(s) w (0 if fcOfBin = none, else w_fc * g_j(s)) and bound etaB(s) = Delta(s) - Phi(s) Delta(0) - G(s) w
  have hG_exists : ∃ (G G' : ℝ → Vec6),
      G 0 = 0 ∧
      G (1 / 8) = (match fcOfBin (j / 4) with | some fc => if h : fc < 6 then w ⟨fc, h⟩ • gEnd.toR else 0 | none => 0) ∧
      (∀ s, HasDerivAt G (G' s) s) ∧
      (∀ s ∈ Icc (0 : ℝ) (1 / 8),
        ‖G' s - ((uParam uBase p (j / 4) - uParam uBase q (j / 4)) • Tvec + B_sym (evalPolyV fwdA s) (G s))‖ ≤
          ((tau : ℝ) / ONE_R) * ‖w‖) := by
    cases hfc : fcOfBin (j / 4) with
    | none =>
      simp only [hfc, Prod.mk.injEq] at hG
      refine ⟨fun _ => 0, fun _ => 0, rfl, rfl, fun s => hasDerivAt_const s 0, ?_⟩
      intro s _
      rw [uParam_sub, hfc]
      have hB0 : B_sym (evalPolyV fwdA s) 0 = 0 := by ext h; fin_cases h <;> simp [B_sym, B_bilin]
      simp [hB0]; positivity
    | some fc =>
      have hlt := fcOfBin_lt_six (j / 4) hfc
      simp only [hfc] at hG
      have hGs := taylorGInfo_sound 8 fwdA (by rw [hAlen]; omega) (by omega)
      dsimp only at hGs
      rw [← haNorms, hG] at hGs
      dsimp only at hGs
      rcases hGs with ⟨fwdG, _, hG0, hG1, hGdef⟩
      refine ⟨fun s => w ⟨fc, hlt⟩ • evalPolyV fwdG s, fun s => w ⟨fc, hlt⟩ • evalPolyV' fwdG s,
        by simp [hG0], by dsimp only; rw [hG1, dif_pos hlt], fun s => (hasDerivAt_evalPolyV fwdG s).const_smul (w ⟨fc, hlt⟩), ?_⟩
      intro s hs
      dsimp only
      rw [uParam_sub, hfc]
      dsimp only
      rw [dif_pos hlt]
      have hEq : w ⟨fc, hlt⟩ • evalPolyV' fwdG s - (w ⟨fc, hlt⟩ • Tvec + B_sym (evalPolyV fwdA s) (w ⟨fc, hlt⟩ • evalPolyV fwdG s)) =
          w ⟨fc, hlt⟩ • (evalPolyV' fwdG s - (Tvec + B_sym (evalPolyV fwdA s) (evalPolyV fwdG s))) := by
        rw [B_sym_smul_right, ← smul_add, ← smul_sub]
      rw [hEq, norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul (hGdef s hs) (by simpa [w, Real.norm_eq_abs] using norm_le_pi_norm (p - q) ⟨fc, hlt⟩)
        (abs_nonneg _) (by positivity)
  rcases hG_exists with ⟨G, G', hG0, hG1, hGderiv, hGdef⟩
  let ηB : ℝ → Vec6 := fun s => Δ s - evalPolyM fwdW s (Δ 0) - G s
  let ηB' : ℝ → Vec6 := fun s => Δ' s - evalPolyM' fwdW s (Δ 0) - G' s
  have hηB_deriv : ∀ s ∈ Ico (0 : ℝ) (1 / 8), HasDerivWithinAt ηB (ηB' s) (Ici s) s :=
    fun s hs => ((hΔ_right s hs).sub (hasDerivAt_evalPolyM fwdW (Δ 0) s).hasDerivWithinAt).sub (hGderiv s).hasDerivWithinAt
  have hηB_cont : ContinuousOn ηB (Icc 0 (1 / 8)) :=
    (hΔ_cont.sub (fun s _ => (hasDerivAt_evalPolyM fwdW (Δ 0) s).continuousAt.continuousWithinAt)).sub
      (fun s _ => (hGderiv s).continuousAt.continuousWithinAt)
  have hηB_0 : ‖ηB 0‖ ≤ 0 := by simp [ηB, hW0, hG0]
  have hηB_ode : ∀ s ∈ Ico (0 : ℝ) (1 / 8),
      ‖ηB' s‖ ≤ (9 * ((pb : ℝ) / ONE_R)) * ‖ηB s‖ + ((innerB : ℝ) / ONE_R) * ‖w‖ := by
    intro s hs
    have hsIcc : s ∈ Icc (0 : ℝ) (1 / 8) := ⟨hs.1, hs.2.le⟩
    have hFsub : F_euler (trajL (uParam uBase p) (tj + s)) - F_euler (trajL (uParam uBase q) (tj + s)) =
        B_sym (evalPolyV fwdA s) (Δ s) +
        B_sym ((1 / 2 : ℝ) • (trajL (uParam uBase p) (tj + s) + trajL (uParam uBase q) (tj + s)) - evalPolyV fwdA s) (Δ s) := by
      rw [F_euler_sub, ← B_sym_add_left]; congr 1; abel
    have hηB'_eq : ηB' s = B_sym (evalPolyV fwdA s) (ηB s) -
        (evalPolyM' fwdW s (Δ 0) - B_sym (evalPolyV fwdA s) (evalPolyM fwdW s (Δ 0))) -
        (G' s - ((uParam uBase p (j / 4) - uParam uBase q (j / 4)) • Tvec + B_sym (evalPolyV fwdA s) (G s))) +
        B_sym ((1 / 2 : ℝ) • (trajL (uParam uBase p) (tj + s) + trajL (uParam uBase q) (tj + s)) - evalPolyV fwdA s) (Δ s) := by
      have hBη : B_sym (evalPolyV fwdA s) (ηB s) =
          B_sym (evalPolyV fwdA s) (Δ s) - B_sym (evalPolyV fwdA s) (evalPolyM fwdW s (Δ 0)) -
          B_sym (evalPolyV fwdA s) (G s) := by
        simp only [ηB, B_sym_sub_right]
      rw [hBη]; simp only [ηB', Δ', hFsub]; abel
    rw [hηB'_eq]
    have h1 : ‖B_sym (evalPolyV fwdA s) (ηB s)‖ ≤ 9 * ((pb : ℝ) / ONE_R) * ‖ηB s‖ :=
      (norm_B_sym_le _ _).trans (by gcongr; exact hPpb s hsIcc)
    have h2 : ‖evalPolyM' fwdW s (Δ 0) - B_sym (evalPolyV fwdA s) (evalPolyM fwdW s (Δ 0))‖ ≤
        ((mulUp sigma VpXi : ℝ) / ONE_R) * ‖w‖ := by
      have hΔ0 : ‖Δ 0‖ ≤ ((VpXi : ℝ) / ONE_R) * ‖w‖ := by simpa [Δ, w] using hDiff0_bound p q hp hq
      calc _ ≤ ((sigma : ℝ) / ONE_R) * ‖Δ 0‖ := hWdef s hsIcc (Δ 0)
        _ ≤ ((sigma : ℝ) / ONE_R) * (((VpXi : ℝ) / ONE_R) * ‖w‖) := mul_le_mul_of_nonneg_left hΔ0 (by positivity)
        _ = (((sigma : ℝ) / ONE_R) * ((VpXi : ℝ) / ONE_R)) * ‖w‖ := by ring
        _ ≤ ((mulUp sigma VpXi : ℝ) / ONE_R) * ‖w‖ := mul_le_mul_of_nonneg_right (mulUp_le sigma VpXi) (norm_nonneg _)
    have h3 := hGdef s hsIcc
    have h4 : ‖B_sym ((1 / 2 : ℝ) • (trajL (uParam uBase p) (tj + s) + trajL (uParam uBase q) (tj + s)) - evalPolyV fwdA s) (Δ s)‖ ≤
        ((cdiv (Nat.mul 9 (Nat.mul EpSup Dsup)) ONE_N : ℝ) / ONE_R) * ‖w‖ := by
      have h4a : _ ≤ 9 * ((EpSup : ℝ) / ONE_R) * (((Dsup : ℝ) / ONE_R) * ‖w‖) :=
        (norm_B_sym_le _ _).trans (by gcongr; exact hmid_err s hsIcc; exact hΔ_sup s hsIcc)
      refine h4a.trans ?_
      have hc := cdiv_le (9 * (EpSup * Dsup)) ONE_N (by unfold ONE_N; decide)
      have hc' : (9 * ((EpSup : ℝ) * (Dsup : ℝ))) / ONE_R ≤ (cdiv (Nat.mul 9 (Nat.mul EpSup Dsup)) ONE_N : ℝ) := by
        simpa only [ONE_R, nat_mul_eq, Nat.cast_mul, Nat.cast_ofNat] using hc
      have h4b : 9 * ((EpSup : ℝ) / ONE_R) * ((Dsup : ℝ) / ONE_R) ≤ (cdiv (Nat.mul 9 (Nat.mul EpSup Dsup)) ONE_N : ℝ) / ONE_R := by
        calc 9 * ((EpSup : ℝ) / ONE_R) * ((Dsup : ℝ) / ONE_R)
            = (9 * ((EpSup : ℝ) * (Dsup : ℝ))) / ONE_R / ONE_R := by ring
          _ ≤ _ := div_le_div_of_nonneg_right hc' ONE_R_pos.le
      calc 9 * ((EpSup : ℝ) / ONE_R) * (((Dsup : ℝ) / ONE_R) * ‖w‖)
          = (9 * ((EpSup : ℝ) / ONE_R) * ((Dsup : ℝ) / ONE_R)) * ‖w‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h4b (norm_nonneg _)
    have hsum_inner : ((mulUp sigma VpXi : ℝ) / ONE_R) * ‖w‖ + ((tau : ℝ) / ONE_R) * ‖w‖ +
        ((cdiv (Nat.mul 9 (Nat.mul EpSup Dsup)) ONE_N : ℝ) / ONE_R) * ‖w‖ = ((innerB : ℝ) / ONE_R) * ‖w‖ := by
      simp only [innerB, nat_add_eq]; push_cast; ring
    have htri : ‖B_sym (evalPolyV fwdA s) (ηB s) -
          (evalPolyM' fwdW s (Δ 0) - B_sym (evalPolyV fwdA s) (evalPolyM fwdW s (Δ 0))) -
          (G' s - ((uParam uBase p (j / 4) - uParam uBase q (j / 4)) • Tvec + B_sym (evalPolyV fwdA s) (G s))) +
          B_sym ((1 / 2 : ℝ) • (trajL (uParam uBase p) (tj + s) + trajL (uParam uBase q) (tj + s)) - evalPolyV fwdA s) (Δ s)‖ ≤
        ‖B_sym (evalPolyV fwdA s) (ηB s)‖ + ‖evalPolyM' fwdW s (Δ 0) - B_sym (evalPolyV fwdA s) (evalPolyM fwdW s (Δ 0))‖ +
        ‖G' s - ((uParam uBase p (j / 4) - uParam uBase q (j / 4)) • Tvec + B_sym (evalPolyV fwdA s) (G s))‖ +
        ‖B_sym ((1 / 2 : ℝ) • (trajL (uParam uBase p) (tj + s) + trajL (uParam uBase q) (tj + s)) - evalPolyV fwdA s) (Δ s)‖ := by
      calc _ ≤ ‖B_sym (evalPolyV fwdA s) (ηB s) -
              (evalPolyM' fwdW s (Δ 0) - B_sym (evalPolyV fwdA s) (evalPolyM fwdW s (Δ 0))) -
              (G' s - ((uParam uBase p (j / 4) - uParam uBase q (j / 4)) • Tvec + B_sym (evalPolyV fwdA s) (G s)))‖ +
            ‖B_sym ((1 / 2 : ℝ) • (trajL (uParam uBase p) (tj + s) + trajL (uParam uBase q) (tj + s)) - evalPolyV fwdA s) (Δ s)‖ := norm_add_le _ _
        _ ≤ ‖B_sym (evalPolyV fwdA s) (ηB s) -
              (evalPolyM' fwdW s (Δ 0) - B_sym (evalPolyV fwdA s) (evalPolyM fwdW s (Δ 0)))‖ +
            ‖G' s - ((uParam uBase p (j / 4) - uParam uBase q (j / 4)) • Tvec + B_sym (evalPolyV fwdA s) (G s))‖ +
            ‖B_sym ((1 / 2 : ℝ) • (trajL (uParam uBase p) (tj + s) + trajL (uParam uBase q) (tj + s)) - evalPolyV fwdA s) (Δ s)‖ := add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ _ := add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
    linarith
  have hηB_end : ‖ηB (1 / 8)‖ ≤ ((cdiv (Nat.mul Cg innerB) (Nat.mul H_DEN ONE_N) : ℝ) / ONE_R) * ‖w‖ := by
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hηB_cont hηB_deriv hηB_0 hηB_ode
      (1 / 8) (right_mem_Icc.mpr (by norm_num))
    rw [sub_zero] at hgron
    have h1 : ‖ηB (1 / 8)‖ ≤ (((Cg : ℝ) / ONE_R) * (((innerB : ℝ) / ONE_R) * (1 / 8))) * ‖w‖ := by
      calc ‖ηB (1 / 8)‖ ≤ gronwallBound 0 (9 * ((pb : ℝ) / ONE_R)) (((innerB : ℝ) / ONE_R) * ‖w‖) (1 / 8) := hgron
        _ ≤ Real.exp ((9 * ((pb : ℝ) / ONE_R)) * (1 / 8)) * (0 + (((innerB : ℝ) / ONE_R) * ‖w‖) * (1 / 8)) :=
            gronwallBound_le_mul_exp le_rfl (by positivity) (by positivity) (by norm_num)
        _ ≤ ((Cg : ℝ) / ONE_R) * ((((innerB : ℝ) / ONE_R) * ‖w‖) * (1 / 8)) := by
            rw [zero_add]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact (Real.exp_le_exp.mpr (by nlinarith [show (0 : ℝ) ≤ (E_BOOT : ℝ) / ONE_R by positivity])).trans hCg_bound
        _ = _ := by ring
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hc := cdiv_le (Cg * innerB) (H_DEN * ONE_N) (by unfold H_DEN ONE_N; decide)
    have hc' : ((Cg : ℝ) * (innerB : ℝ)) / (8 * ONE_R) ≤ (cdiv (Nat.mul Cg innerB) (Nat.mul H_DEN ONE_N) : ℝ) := by
      simpa only [H_DEN, ONE_R, nat_mul_eq, Nat.cast_mul, Nat.cast_ofNat] using hc
    calc ((Cg : ℝ) / ONE_R) * (((innerB : ℝ) / ONE_R) * (1 / 8))
        = ((Cg : ℝ) * (innerB : ℝ)) / (8 * ONE_R) / ONE_R := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hc' ONE_R_pos.le
  -- Step 4: Relate xi_{j+1} - Aj xi_j to etaB(1/8) + (Aj V + G_end - Vnext) w
  let ξ0 : Vec6 := Δ 0 - V.apply w
  let ξ1 : Vec6 := Δ (1 / 8) - Vnext.apply w
  have hV_diff : ‖Vnext.apply w - Aj.apply (V.apply w) - G (1 / 8)‖ ≤ (6 / ONE_R) * ‖w‖ := by
    have hVeq : Vnext.apply w - Aj.apply (V.apply w) - G (1 / 8) = (matMul Aj V).apply w - Aj.apply (V.apply w) := by
      rw [hG1]
      cases hfc : fcOfBin (j / 4) with
      | none => simp [Vnext, hfc]
      | some fc =>
        simp only [Vnext, hfc, M6.apply_addCol]
        abel
    rw [hVeq]
    exact norm_matMul_sub_le Aj V w
  have hξ_step : ‖ξ1 - Aj.apply ξ0‖ ≤ ((stepB : ℝ) / ONE_R) * ‖w‖ := by
    have heq : ξ1 - Aj.apply ξ0 = ηB (1 / 8) - (Vnext.apply w - Aj.apply (V.apply w) - G (1 / 8)) := by
      have hlin : Aj.apply ξ0 = Aj.apply (Δ 0) - Aj.apply (V.apply w) := by
        simp only [ξ0, M6.apply, Matrix.mulVec_sub]
      rw [hlin]; simp only [ξ1, ηB, hW1]; abel
    rw [heq]
    calc ‖ηB (1 / 8) - (Vnext.apply w - Aj.apply (V.apply w) - G (1 / 8))‖
        ≤ ‖ηB (1 / 8)‖ + ‖Vnext.apply w - Aj.apply (V.apply w) - G (1 / 8)‖ := norm_sub_le _ _
      _ ≤ ((cdiv (Nat.mul Cg innerB) (Nat.mul H_DEN ONE_N) : ℝ) / ONE_R) * ‖w‖ + (6 / ONE_R) * ‖w‖ :=
          add_le_add hηB_end hV_diff
      _ = ((stepB : ℝ) / ONE_R) * ‖w‖ := by simp only [stepB, nat_add_eq]; push_cast; ring
  have hdecomp : wNext.apply ξ1 = wCur.apply ξ0 + wNext.apply (ξ1 - Aj.apply ξ0) - (wCur.apply ξ0 - wNext.apply (Aj.apply ξ0)) := by
    have hlin : wNext.apply (ξ1 - Aj.apply ξ0) = wNext.apply ξ1 - wNext.apply (Aj.apply ξ0) := by
      simp only [M6.apply, Matrix.mulVec_sub]
    rw [hlin]; abel
  have hgoal_eq : trajL (uParam uBase p) (((j + 1 : ℕ) : ℝ) / 8) - trajL (uParam uBase q) (((j + 1 : ℕ) : ℝ) / 8) - Vnext.apply (p - q) = ξ1 := by
    simp only [ξ1, Δ, w, ht1]
  rw [hgoal_eq, hdecomp]
  have hterm1 : ‖wCur.apply ξ0‖ ≤ ((Lz : ℝ) / ONE_R) * ‖w‖ := by simpa [ξ0, Δ, w] using hLz p q hp hq
  have hterm2 : ‖wNext.apply (ξ1 - Aj.apply ξ0)‖ ≤ ((mulUp (mNorm wNext) stepB : ℝ) / ONE_R) * ‖w‖ := by
    calc _ ≤ ((mNorm wNext : ℝ) / ONE_R) * ‖ξ1 - Aj.apply ξ0‖ := norm_M6_apply_le _ _
      _ ≤ ((mNorm wNext : ℝ) / ONE_R) * (((stepB : ℝ) / ONE_R) * ‖w‖) := mul_le_mul_of_nonneg_left hξ_step (by positivity)
      _ = (((mNorm wNext : ℝ) / ONE_R) * ((stepB : ℝ) / ONE_R)) * ‖w‖ := by ring
      _ ≤ ((mulUp (mNorm wNext) stepB : ℝ) / ONE_R) * ‖w‖ := mul_le_mul_of_nonneg_right (mulUp_le _ _) (norm_nonneg _)
  have hterm3 : ‖wCur.apply ξ0 - wNext.apply (Aj.apply ξ0)‖ ≤ ((cdiv (Nat.mul 6 Xij) ONE_N : ℝ) / ONE_R) * ‖w‖ := by
    rw [hW]
    have hξ0_le : ‖ξ0‖ ≤ ((Xij : ℝ) / ONE_R) * ‖w‖ := by simpa [ξ0, Δ, w] using hXi_bound p q hp hq
    calc _ ≤ (6 / ONE_R) * ‖ξ0‖ := norm_matMul_sub_le wNext Aj ξ0
      _ ≤ (6 / ONE_R) * (((Xij : ℝ) / ONE_R) * ‖w‖) := mul_le_mul_of_nonneg_left hξ0_le (by positivity)
      _ = ((6 * (Xij : ℝ)) / ONE_R / ONE_R) * ‖w‖ := by ring
      _ ≤ ((cdiv (Nat.mul 6 Xij) ONE_N : ℝ) / ONE_R) * ‖w‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hc := cdiv_le (6 * Xij) ONE_N (by unfold ONE_N; decide)
          have hc' : (6 * (Xij : ℝ)) / ONE_R ≤ (cdiv (Nat.mul 6 Xij) ONE_N : ℝ) := by
            simpa only [ONE_R, nat_mul_eq, Nat.cast_mul, Nat.cast_ofNat] using hc
          exact div_le_div_of_nonneg_right hc' ONE_R_pos.le
  calc ‖wCur.apply ξ0 + wNext.apply (ξ1 - Aj.apply ξ0) - (wCur.apply ξ0 - wNext.apply (Aj.apply ξ0))‖
      ≤ ‖wCur.apply ξ0‖ + ‖wNext.apply (ξ1 - Aj.apply ξ0)‖ + ‖wCur.apply ξ0 - wNext.apply (Aj.apply ξ0)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ((Lz : ℝ) / ONE_R) * ‖w‖ + ((mulUp (mNorm wNext) stepB : ℝ) / ONE_R) * ‖w‖ +
        ((cdiv (Nat.mul 6 Xij) ONE_N : ℝ) / ONE_R) * ‖w‖ := by linarith
    _ = (((Nat.add (Nat.add Lz (mulUp (mNorm wNext) stepB)) (cdiv (Nat.mul 6 Xij) ONE_N) : Nat) : ℝ) / ONE_R) * ‖w‖ := by
        simp only [nat_add_eq]; push_cast; ring

/-! ### Block Induction Lemmas -/

def EarlyStepOK (uBase : List Int) (j : Nat) (s : StepData) : Prop :=
  j < 400 ∧
  s.uk = uBase.getD (j / 4) 0 ∧
  (taylorPInfo s.xCur s.uk).1 = s.xNext ∧
  (taylorPInfo s.xCur s.uk).2.2.2.1 = s.rho ∧
  (taylorPInfo s.xCur s.uk).2.2.2.2 = s.pb ∧
  taylorPhiInfo 9 (mkJList 9 (taylorPInfo s.xCur s.uk).2.1) (taylorPInfo s.xCur s.uk).2.2.1 = (s.Aj, s.sigma)

def LateStepOK (uBase : List Int) (j : Nat) (s : StepData) : Prop :=
  j < 400 ∧
  s.uk = uBase.getD (j / 4) 0 ∧
  s.fc = fcOfBin (j / 4) ∧
  (taylorPInfo s.xCur s.uk).1 = s.xNext ∧
  (taylorPInfo s.xCur s.uk).2.2.2.1 = s.rho ∧
  (taylorPInfo s.xCur s.uk).2.2.2.2 = s.pb ∧
  taylorPhiInfo 8 (mkJList 8 (taylorPInfo s.xCur s.uk).2.1) (taylorPInfo s.xCur s.uk).2.2.1 = (s.Aj, s.sigma) ∧
  (match s.fc with
   | some _ => taylorGInfo 8 (mkJList 8 (taylorPInfo s.xCur s.uk).2.1) (taylorPInfo s.xCur s.uk).2.2.1
   | none => (Z6, 0)) = (s.gEnd, s.tau)

def ChainEarly (uBase : List Int) (j0 : Nat) (x0 xEnd : V6) : List StepData → Prop
  | [] => x0 = xEnd
  | s :: rest => s.xCur = x0 ∧ EarlyStepOK uBase j0 s ∧ ChainEarly uBase (j0 + 1) s.xNext xEnd rest

def ChainLate (uBase : List Int) (j0 : Nat) (x0 xEnd : V6) : List StepData → Prop
  | [] => x0 = xEnd
  | s :: rest => s.xCur = x0 ∧ LateStepOK uBase j0 s ∧ ChainLate uBase (j0 + 1) s.xNext xEnd rest

lemma buildEarlySteps_sound (uBase : List Int) :
    ∀ (n j0 : Nat) (xs : List V6) (steps : List StepData),
    j0 + n ≤ 400 →
    buildEarlySteps xs (mkEarlyUs uBase j0 n) = some steps →
    ∃ x0 xEnd, xs.head? = some x0 ∧ xs.getLast? = some xEnd ∧
      steps.length = n ∧ ChainEarly uBase j0 x0 xEnd steps := by
  intro n
  induction n with
  | zero =>
    intro j0 xs steps _ hbuild
    cases xs with
    | nil => simp [mkEarlyUs, buildEarlySteps] at hbuild
    | cons x rest =>
      cases rest with
      | nil =>
        simp only [mkEarlyUs, buildEarlySteps, Option.some.injEq] at hbuild
        subst hbuild
        exact ⟨x, x, rfl, rfl, rfl, rfl⟩
      | cons _ _ => simp [mkEarlyUs, buildEarlySteps] at hbuild
  | succ n ih =>
    intro j0 xs steps hbd hbuild
    cases xs with
    | nil => simp [mkEarlyUs, buildEarlySteps] at hbuild
    | cons x rest =>
      cases rest with
      | nil => simp [mkEarlyUs, buildEarlySteps] at hbuild
      | cons xn xs' =>
        simp only [mkEarlyUs, buildEarlySteps, nat_div_eq] at hbuild
        rcases hP : taylorPInfo x (uBase.getD (j0 / 4) 0) with ⟨xComp, fwdA, aNorms, rho, pb⟩
        rcases hPhi : taylorPhiInfo 9 (mkJList 9 fwdA) aNorms with ⟨Aj, sigma⟩
        simp only [hP, hPhi] at hbuild
        split at hbuild
        · rename_i hbeq
          cases hrec : buildEarlySteps (xn :: xs') (mkEarlyUs uBase (j0 + 1) n) with
          | none => simp [hrec] at hbuild
          | some restSteps =>
            simp only [hrec, Option.some.injEq] at hbuild
            subst hbuild
            rcases ih (j0 + 1) (xn :: xs') restSteps (by omega) hrec with ⟨x1, xEnd, hx1, hxEnd, hlen, hch⟩
            simp only [List.head?_cons, Option.some.injEq] at hx1
            subst hx1
            have hlast : (x :: xn :: xs').getLast? = some xEnd := by
              simpa [List.getLast?_cons_cons] using hxEnd
            refine ⟨x, xEnd, rfl, hlast, by simp [hlen], rfl, ?_, hch⟩
            refine ⟨by omega, rfl, ?_, ?_, ?_, ?_⟩
            · rw [hP]; exact beqV6_eq_true hbeq
            · rw [hP]
            · rw [hP]
            · rw [hP]; exact hPhi
        · simp at hbuild

lemma buildLateSteps_sound (uBase : List Int) :
    ∀ (n j0 : Nat) (xs : List V6) (steps : List StepData),
    j0 + n ≤ 400 →
    buildLateSteps xs (mkLateUs uBase j0 n) = some steps →
    ∃ x0 xEnd, xs.head? = some x0 ∧ xs.getLast? = some xEnd ∧
      steps.length = n ∧ ChainLate uBase j0 x0 xEnd steps := by
  intro n
  induction n with
  | zero =>
    intro j0 xs steps _ hbuild
    cases xs with
    | nil => simp [mkLateUs, buildLateSteps] at hbuild
    | cons x rest =>
      cases rest with
      | nil =>
        simp only [mkLateUs, buildLateSteps, Option.some.injEq] at hbuild
        subst hbuild
        exact ⟨x, x, rfl, rfl, rfl, rfl⟩
      | cons _ _ => simp [mkLateUs, buildLateSteps] at hbuild
  | succ n ih =>
    intro j0 xs steps hbd hbuild
    cases xs with
    | nil => simp [mkLateUs, buildLateSteps] at hbuild
    | cons x rest =>
      cases rest with
      | nil => simp [mkLateUs, buildLateSteps] at hbuild
      | cons xn xs' =>
        simp only [mkLateUs, buildLateSteps, nat_div_eq] at hbuild
        rcases hP : taylorPInfo x (uBase.getD (j0 / 4) 0) with ⟨xComp, fwdA, aNorms, rho, pb⟩
        rcases hPhi : taylorPhiInfo 8 (mkJList 8 fwdA) aNorms with ⟨Aj, sigma⟩
        rcases hG : (match fcOfBin (j0 / 4) with | some _ => taylorGInfo 8 (mkJList 8 fwdA) aNorms | none => (Z6, 0)) with ⟨gEnd, tau⟩
        simp only [hP, hPhi, hG] at hbuild
        split at hbuild
        · rename_i hbeq
          cases hrec : buildLateSteps (xn :: xs') (mkLateUs uBase (j0 + 1) n) with
          | none => simp [hrec] at hbuild
          | some restSteps =>
            simp only [hrec, Option.some.injEq] at hbuild
            subst hbuild
            rcases ih (j0 + 1) (xn :: xs') restSteps (by omega) hrec with ⟨x1, xEnd, hx1, hxEnd, hlen, hch⟩
            simp only [List.head?_cons, Option.some.injEq] at hx1
            subst hx1
            have hlast : (x :: xn :: xs').getLast? = some xEnd := by
              simpa [List.getLast?_cons_cons] using hxEnd
            refine ⟨x, xEnd, rfl, hlast, by simp [hlen], rfl, ?_, hch⟩
            refine ⟨by omega, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hP]; exact beqV6_eq_true hbeq
            · rw [hP]
            · rw [hP]
            · rw [hP]; exact hPhi
            · rw [hP]; exact hG
        · simp at hbuild

lemma checkEarlyFwd_sound (uBase : List Int) :
    ∀ (steps : List StepData) (j0 : Nat) (x0 xEnd : V6) (wEnd M : M6) (zIn zEnd : Nat),
    ChainEarly uBase j0 x0 xEnd steps →
    checkEarlyFwd steps (buildWBack steps wEnd).2 M zIn = some zEnd →
    ‖(buildWBack steps wEnd).1.apply (trajL (uParam uBase 0) ((j0 : ℝ) / 8) - x0.toR)‖ ≤ (zIn : ℝ) / ONE_R →
    ‖wEnd.apply (trajL (uParam uBase 0) (((j0 + steps.length : ℕ) : ℝ) / 8) - xEnd.toR)‖ ≤ (zEnd : ℝ) / ONE_R := by
  intro steps
  induction steps with
  | nil =>
    intro j0 x0 xEnd wEnd M zIn zEnd hch hfwd hZ
    simp only [ChainEarly] at hch
    subst hch
    simp only [buildWBack, checkEarlyFwd, Option.some.injEq, List.length_nil, Nat.add_zero] at hfwd ⊢
    subst hfwd
    exact hZ
  | cons s rest ih =>
    intro j0 x0 xEnd wEnd M zIn zEnd hch hfwd hZ
    rcases hch with ⟨hx0, hok, hrest⟩
    subst hx0
    simp only [buildWBack] at hfwd hZ
    set wNext := (buildWBack rest wEnd).1
    set wsRest := (buildWBack rest wEnd).2
    set wCur := matMul wNext s.Aj
    simp only [checkEarlyFwd] at hfwd
    by_cases hinvB : (!(Nat.ble (mSubINorm (matMul M wCur)) INV_ERR_MAX)) = true
    · rw [if_pos hinvB] at hfwd; cases hfwd
    rw [if_neg hinvB] at hfwd
    by_cases hxExpB : Nat.ble (Nat.mul 16 ONE_N) (cdiv (Nat.mul 9 (Nat.add s.pb E_BOOT)) H_DEN) = true
    · rw [if_pos hxExpB] at hfwd; cases hfwd
    rw [if_neg hxExpB] at hfwd
    by_cases hEsupB : Nat.ble E_BOOT (mulUp (expUpperFp (cdiv (Nat.mul 9 (Nat.add s.pb E_BOOT)) H_DEN))
        (Nat.add (cdiv (Nat.mul 65536 (Nat.mul (mNorm M) zIn)) (Nat.mul 65535 ONE_N)) (cdiv s.rho H_DEN))) = true
    · rw [if_pos hEsupB] at hfwd; cases hfwd
    rw [if_neg hEsupB] at hfwd
    have hinv : mSubINorm (matMul M wCur) ≤ INV_ERR_MAX := le_of_not_not_ble hinvB
    have hxExp : cdiv (Nat.mul 9 (Nat.add s.pb E_BOOT)) H_DEN < Nat.mul 16 ONE_N := lt_of_not_ble hxExpB
    have hEsup : mulUp (expUpperFp (cdiv (Nat.mul 9 (Nat.add s.pb E_BOOT)) H_DEN))
        (Nat.add (cdiv (Nat.mul 65536 (Nat.mul (mNorm M) zIn)) (Nat.mul 65535 ONE_N)) (cdiv s.rho H_DEN)) < E_BOOT :=
      lt_of_not_ble hEsupB
    have hstep := one_step_A hok.1 (by omega) (by omega)
      (by rw [uParam_zero, hok.2.1]) ⟨hok.2.2.1, hok.2.2.2.1, hok.2.2.2.2.1⟩ hok.2.2.2.2.2
      rfl hinv hxExp hEsup hZ
    have hrec := ih (j0 + 1) s.xNext xEnd wEnd (matMul s.Aj M) _ zEnd hrest hfwd hstep
    have hidx : j0 + (s :: rest).length = j0 + 1 + rest.length := by simp; omega
    rw [hidx]
    exact hrec

lemma checkEarlyBlock_sound (uBase : List Int) (n j0 : Nat) (xs : List V6)
    (wStart wEnd mStart : M6) (zIn zOut : Nat) (x0 xEnd : V6)
    (hbd : j0 + n ≤ 400)
    (hx0 : xs.head? = some x0) (hxEnd : xs.getLast? = some xEnd)
    (hchk : checkEarlyBlock xs (mkEarlyUs uBase j0 n) wStart wEnd mStart zIn zOut = true)
    (hZin : ‖wStart.apply (trajL (uParam uBase 0) ((j0 : ℝ) / 8) - x0.toR)‖ ≤ (zIn : ℝ) / ONE_R) :
    ‖wEnd.apply (trajL (uParam uBase 0) (((j0 + n : ℕ) : ℝ) / 8) - xEnd.toR)‖ ≤ (zOut : ℝ) / ONE_R := by
  unfold checkEarlyBlock at hchk
  cases hbuild : buildEarlySteps xs (mkEarlyUs uBase j0 n) with
  | none => simp [hbuild] at hchk
  | some steps =>
    simp only [hbuild] at hchk
    rcases buildEarlySteps_sound uBase n j0 xs steps hbd hbuild with ⟨x0', xEnd', hx0', hxEnd', hlen, hch⟩
    rw [hx0] at hx0'; cases hx0'
    rw [hxEnd] at hxEnd'; cases hxEnd'
    split at hchk
    · simp at hchk
    · rename_i hwEq
      have hw0 : (buildWBack steps wEnd).1 = wStart := by
        apply beqM6_eq_true
        cases h : beqM6 (buildWBack steps wEnd).1 wStart
        · simp [h] at hwEq
        · rfl
      cases hfwd : checkEarlyFwd steps (buildWBack steps wEnd).2 mStart zIn with
      | none => simp [hfwd] at hchk
      | some zEnd =>
        simp only [hfwd] at hchk
        have hle : zEnd ≤ zOut := Nat.ble_eq.mp hchk
        have hres := checkEarlyFwd_sound uBase steps j0 x0 xEnd wEnd mStart zIn zEnd hch hfwd (by rw [hw0]; exact hZin)
        rw [hlen] at hres
        exact hres.trans (div_le_div_of_nonneg_right (by exact_mod_cast hle) ONE_R_pos.le)

lemma checkLateFwd_sound (uBase : List Int) :
    ∀ (steps : List StepData) (j0 : Nat) (x0 xEnd : V6) (wEnd M V vFinal : M6) (zIn zEnd lzIn lzEnd : Nat),
    ChainLate uBase j0 x0 xEnd steps →
    checkLateFwd steps (buildWBack steps wEnd).2 M V zIn lzIn = some (vFinal, zEnd, lzEnd) →
    ‖(buildWBack steps wEnd).1.apply (trajL (uParam uBase 0) ((j0 : ℝ) / 8) - x0.toR)‖ ≤ (zIn : ℝ) / ONE_R →
    (∀ p q : Vec6, ‖p‖ ≤ (DELTA_N : ℝ) / ONE_R → ‖q‖ ≤ (DELTA_N : ℝ) / ONE_R →
      ‖(buildWBack steps wEnd).1.apply (trajL (uParam uBase p) ((j0 : ℝ) / 8) - trajL (uParam uBase q) ((j0 : ℝ) / 8) - V.apply (p - q))‖ ≤
        ((lzIn : ℝ) / ONE_R) * ‖p - q‖) →
    ‖wEnd.apply (trajL (uParam uBase 0) (((j0 + steps.length : ℕ) : ℝ) / 8) - xEnd.toR)‖ ≤ (zEnd : ℝ) / ONE_R ∧
    (∀ p q : Vec6, ‖p‖ ≤ (DELTA_N : ℝ) / ONE_R → ‖q‖ ≤ (DELTA_N : ℝ) / ONE_R →
      ‖wEnd.apply (trajL (uParam uBase p) (((j0 + steps.length : ℕ) : ℝ) / 8) - trajL (uParam uBase q) (((j0 + steps.length : ℕ) : ℝ) / 8) - vFinal.apply (p - q))‖ ≤
        ((lzEnd : ℝ) / ONE_R) * ‖p - q‖) := by
  intro steps
  induction steps with
  | nil =>
    intro j0 x0 xEnd wEnd M V vFinal zIn zEnd lzIn lzEnd hch hfwd hZ hLz
    simp only [ChainLate] at hch; subst hch
    simp only [buildWBack, checkLateFwd, Option.some.injEq, Prod.mk.injEq, List.length_nil, Nat.add_zero] at hfwd ⊢
    rcases hfwd with ⟨rfl, rfl, rfl⟩
    exact ⟨hZ, hLz⟩
  | cons s rest ih =>
    intro j0 x0 xEnd wEnd M V vFinal zIn zEnd lzIn lzEnd hch hfwd hZ hLz
    rcases hch with ⟨hx0, hok, hrest⟩
    subst hx0
    simp only [buildWBack] at hfwd hZ hLz
    set wNext := (buildWBack rest wEnd).1
    set wsRest := (buildWBack rest wEnd).2
    set wCur := matMul wNext s.Aj
    simp only [checkLateFwd] at hfwd
    by_cases hinvB : (!(Nat.ble (mSubINorm (matMul M wCur)) INV_ERR_MAX)) = true
    · rw [if_pos hinvB] at hfwd; cases hfwd
    rw [if_neg hinvB] at hfwd
    by_cases hxExpB : Nat.ble (Nat.mul 16 ONE_N) (cdiv (Nat.mul 9 (Nat.add s.pb E_BOOT)) H_DEN) = true
    · rw [if_pos hxExpB] at hfwd; cases hfwd
    rw [if_neg hxExpB] at hfwd
    by_cases hEsupB : Nat.ble E_BOOT (mulUp (expUpperFp (cdiv (Nat.mul 9 (Nat.add s.pb E_BOOT)) H_DEN))
        (Nat.add (cdiv (Nat.mul 65536 (Nat.mul (mNorm M) zIn)) (Nat.mul 65535 ONE_N)) (cdiv s.rho H_DEN))) = true
    · rw [if_pos hEsupB] at hfwd; cases hfwd
    rw [if_neg hEsupB] at hfwd
    by_cases hEpSupB : Nat.ble E_BOOT (mulUp (expUpperFp (cdiv (Nat.mul 9 (Nat.add s.pb E_BOOT)) H_DEN))
        (Nat.add (Nat.add (cdiv (Nat.mul 65536 (Nat.mul (mNorm M) zIn)) (Nat.mul 65535 ONE_N))
          (mulUp (Nat.add (mNorm V) (cdiv (Nat.mul 65536 (Nat.mul (mNorm M) lzIn)) (Nat.mul 65535 ONE_N))) DELTA_N))
          (cdiv (Nat.add s.rho (match s.fc with | some _ => DELTA_N | none => 0)) H_DEN))) = true
    · rw [if_pos hEpSupB] at hfwd; cases hfwd
    rw [if_neg hEpSupB] at hfwd
    have hinv : mSubINorm (matMul M wCur) ≤ INV_ERR_MAX := le_of_not_not_ble hinvB
    have hxExp : cdiv (Nat.mul 9 (Nat.add s.pb E_BOOT)) H_DEN < Nat.mul 16 ONE_N := lt_of_not_ble hxExpB
    have hEsup : mulUp (expUpperFp (cdiv (Nat.mul 9 (Nat.add s.pb E_BOOT)) H_DEN))
        (Nat.add (cdiv (Nat.mul 65536 (Nat.mul (mNorm M) zIn)) (Nat.mul 65535 ONE_N)) (cdiv s.rho H_DEN)) < E_BOOT :=
      lt_of_not_ble hEsupB
    have hEpSup :
        let Ej := cdiv (Nat.mul 65536 (Nat.mul (mNorm M) zIn)) (Nat.mul 65535 ONE_N)
        let Cg := expUpperFp (cdiv (Nat.mul 9 (Nat.add s.pb E_BOOT)) H_DEN)
        let Xij := cdiv (Nat.mul 65536 (Nat.mul (mNorm M) lzIn)) (Nat.mul 65535 ONE_N)
        let Ep0 := Nat.add Ej (mulUp (Nat.add (mNorm V) Xij) DELTA_N)
        let chiDelta := match fcOfBin (j0 / 4) with | some _ => DELTA_N | none => 0
        mulUp Cg (Nat.add Ep0 (cdiv (Nat.add s.rho chiDelta) H_DEN)) < E_BOOT := by
      dsimp only
      rw [← hok.2.2.1]
      exact lt_of_not_ble hEpSupB
    have hstepA := one_step_A hok.1 (by omega) (by omega)
      (by rw [uParam_zero, hok.2.1]) ⟨hok.2.2.2.1, hok.2.2.2.2.1, hok.2.2.2.2.2.1⟩ hok.2.2.2.2.2.2.1
      rfl hinv hxExp hEsup hZ
    have hP_uk : (taylorPInfo s.xCur (uBase.getD (j0 / 4) 0)).1 = s.xNext ∧
        (taylorPInfo s.xCur (uBase.getD (j0 / 4) 0)).2.2.2.1 = s.rho ∧
        (taylorPInfo s.xCur (uBase.getD (j0 / 4) 0)).2.2.2.2 = s.pb := by
      rw [← hok.2.1]; exact ⟨hok.2.2.2.1, hok.2.2.2.2.1, hok.2.2.2.2.2.1⟩
    have hPhi_uk := hok.2.2.2.2.2.2.1
    rw [hok.2.1] at hPhi_uk
    have hG_uk := hok.2.2.2.2.2.2.2
    rw [hok.2.1, hok.2.2.1] at hG_uk
    have hstepB := one_step_B hok.1 hP_uk hPhi_uk hG_uk rfl hinv hxExp hEpSup hZ hLz
    rw [← hok.2.2.1] at hstepB
    have hrec := ih (j0 + 1) s.xNext xEnd wEnd (matMul s.Aj M) _ vFinal _ zEnd _ lzEnd hrest hfwd hstepA hstepB
    have hidx : j0 + (s :: rest).length = j0 + 1 + rest.length := by simp; omega
    rw [hidx]
    exact hrec

lemma checkLateBlock_sound (uBase : List Int) (n j0 : Nat) (xs : List V6)
    (wStart wEnd mStart vStart vEnd : M6) (zIn zOut lzIn lzOut : Nat) (x0 xEnd : V6)
    (hbd : j0 + n ≤ 400)
    (hx0 : xs.head? = some x0) (hxEnd : xs.getLast? = some xEnd)
    (hchk : checkLateBlock xs (mkLateUs uBase j0 n) wStart wEnd mStart vStart vEnd zIn zOut lzIn lzOut = true)
    (hZin : ‖wStart.apply (trajL (uParam uBase 0) ((j0 : ℝ) / 8) - x0.toR)‖ ≤ (zIn : ℝ) / ONE_R)
    (hLzin : ∀ p q : Vec6, ‖p‖ ≤ (DELTA_N : ℝ) / ONE_R → ‖q‖ ≤ (DELTA_N : ℝ) / ONE_R →
      ‖wStart.apply (trajL (uParam uBase p) ((j0 : ℝ) / 8) - trajL (uParam uBase q) ((j0 : ℝ) / 8) - vStart.apply (p - q))‖ ≤
        ((lzIn : ℝ) / ONE_R) * ‖p - q‖) :
    ‖wEnd.apply (trajL (uParam uBase 0) (((j0 + n : ℕ) : ℝ) / 8) - xEnd.toR)‖ ≤ (zOut : ℝ) / ONE_R ∧
    (∀ p q : Vec6, ‖p‖ ≤ (DELTA_N : ℝ) / ONE_R → ‖q‖ ≤ (DELTA_N : ℝ) / ONE_R →
      ‖wEnd.apply (trajL (uParam uBase p) (((j0 + n : ℕ) : ℝ) / 8) - trajL (uParam uBase q) (((j0 + n : ℕ) : ℝ) / 8) - vEnd.apply (p - q))‖ ≤
        ((lzOut : ℝ) / ONE_R) * ‖p - q‖) := by
  unfold checkLateBlock at hchk
  cases hbuild : buildLateSteps xs (mkLateUs uBase j0 n) with
  | none => simp [hbuild] at hchk
  | some steps =>
    simp only [hbuild] at hchk
    rcases buildLateSteps_sound uBase n j0 xs steps hbd hbuild with ⟨x0', xEnd', hx0', hxEnd', hlen, hch⟩
    rw [hx0] at hx0'; cases hx0'
    rw [hxEnd] at hxEnd'; cases hxEnd'
    split at hchk
    · simp at hchk
    · rename_i hwEq
      have hw0 : (buildWBack steps wEnd).1 = wStart := by
        apply beqM6_eq_true
        cases h : beqM6 (buildWBack steps wEnd).1 wStart
        · simp [h] at hwEq
        · rfl
      cases hfwd : checkLateFwd steps (buildWBack steps wEnd).2 mStart vStart zIn lzIn with
      | none => simp [hfwd] at hchk
      | some res =>
        rcases res with ⟨vFinal, zEnd, lzEnd⟩
        simp only [hfwd, Bool.and_eq_true] at hchk
        rcases hchk with ⟨⟨hvEq, hzLe⟩, hlzLe⟩
        have hv : vFinal = vEnd := beqM6_eq_true hvEq
        subst hv
        have hz : zEnd ≤ zOut := Nat.ble_eq.mp hzLe
        have hlz : lzEnd ≤ lzOut := Nat.ble_eq.mp hlzLe
        have hres := checkLateFwd_sound uBase steps j0 x0 xEnd wEnd mStart vStart vFinal zIn zEnd lzIn lzEnd
          hch hfwd (by rw [hw0]; exact hZin) (by rw [hw0]; exact hLzin)
        rw [hlen] at hres
        refine ⟨hres.1.trans (div_le_div_of_nonneg_right (by exact_mod_cast hz) ONE_R_pos.le), fun p q hp hq => ?_⟩
        exact (hres.2 p q hp hq).trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by exact_mod_cast hlz) ONE_R_pos.le) (norm_nonneg _))

/-! ### Part 3D: Banach Fixed Point Theorem -> Local Ball Reachability -/

lemma intLe_eq_true {a b : Int} (h : intLe a b = true) : a ≤ b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact Int.ofNat_le.mpr (Nat.ble_eq.mp h)
    | negSucc n => cases h
  | negSucc m =>
    cases b with
    | ofNat n => exact Int.le_trans (Int.negSucc_le_zero m) (Int.natCast_nonneg n)
    | negSucc n => have := Nat.ble_eq.mp h; simp only [Int.negSucc_eq]; omega

lemma checkControlsNonneg_sound : ∀ (us : List Int), checkControlsNonneg us = true → ∀ k : Nat, 0 ≤ us.getD k 0 := by
  intro us
  induction us with
  | nil => intro _ k; simp
  | cons u us ih =>
    intro h k
    simp only [checkControlsNonneg, Bool.and_eq_true] at h
    cases k with
    | zero => simpa using intLe_eq_true h.1
    | succ k => simpa using ih h.2 k

lemma banach_of_cert (uBase : List Int) (xEnd : V6) (vFinal bMat : M6) (zEnd lzEnd : Nat)
    (hEndA : ‖trajL (uParam uBase 0) 50 - xEnd.toR‖ ≤ (zEnd : ℝ) / ONE_R)
    (hEndB : ∀ p q : Vec6, ‖p‖ ≤ (DELTA_N : ℝ) / ONE_R → ‖q‖ ≤ (DELTA_N : ℝ) / ONE_R →
      ‖trajL (uParam uBase p) 50 - trajL (uParam uBase q) 50 - vFinal.apply (p - q)‖ ≤
        ((lzEnd : ℝ) / ONE_R) * ‖p - q‖)
    (hFin : checkFinal uBase xEnd vFinal bMat zEnd lzEnd = true) :
    ∀ y : Vec6, ‖y‖ ≤ (R_BALL_N : ℝ) / ONE_R → CanReach M0 T0 0 (omegaOfL y) := by
  simp only [checkFinal, Bool.and_eq_true] at hFin
  have hO := ONE_R_pos
  rcases hFin with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hkapB, habB⟩, hselfB⟩, hctrl⟩, hu41B⟩, hu45B⟩, hu59B⟩, hu63B⟩, hu72B⟩, hu95B⟩
  have hu41 : Int.ofNat DELTA_N ≤ uBase.getD 41 0 := intLe_eq_true hu41B
  have hu45 : Int.ofNat DELTA_N ≤ uBase.getD 45 0 := intLe_eq_true hu45B
  have hu59 : Int.ofNat DELTA_N ≤ uBase.getD 59 0 := intLe_eq_true hu59B
  have hu63 : Int.ofNat DELTA_N ≤ uBase.getD 63 0 := intLe_eq_true hu63B
  have hu72 : Int.ofNat DELTA_N ≤ uBase.getD 72 0 := intLe_eq_true hu72B
  have hu95 : Int.ofNat DELTA_N ≤ uBase.getD 95 0 := intLe_eq_true hu95B
  have hkapN : 2 * (Nat.add (Nat.add (mSubINorm (matMul bMat vFinal)) 6) (mulUp (mNorm bMat) lzEnd)) ≤ ONE_N :=
    Nat.ble_eq.mp hkapB
  have habN : 2 * (Nat.add (mSubINorm (matMul vFinal bMat)) 6) ≤ ONE_N := Nat.ble_eq.mp habB
  have hselfN : 2 * mulUp (mNorm bMat) (Nat.add (Nat.add (vNorm xEnd) zEnd) R_BALL_N) ≤ DELTA_N :=
    Nat.ble_eq.mp hselfB
  have hctrl_all := checkControlsNonneg_sound uBase hctrl
  let δ : ℝ := (DELTA_N : ℝ) / ONE_R
  have hδ_nonneg : 0 ≤ δ := by positivity
  let S : Set Vec6 := closedBall 0 δ
  intro y hy
  let Ψ : Vec6 → Vec6 := fun p => trajL (uParam uBase p) 50
  let Φ : Vec6 → Vec6 := fun p => p - bMat.apply (Ψ p - y)
  have hΦ_lip : ∀ p ∈ S, ∀ q ∈ S, ‖Φ p - Φ q‖ ≤ (1 / 2 : ℝ) * ‖p - q‖ := by
    intro p hp q hq
    have hp' : ‖p‖ ≤ δ := by simpa [S, mem_closedBall_zero_iff] using hp
    have hq' : ‖q‖ ≤ δ := by simpa [S, mem_closedBall_zero_iff] using hq
    have hdecomp : Φ p - Φ q =
        -(bMat.apply (vFinal.apply (p - q)) - (p - q)) -
        bMat.apply (Ψ p - Ψ q - vFinal.apply (p - q)) := by
      have hlin : bMat.apply (Ψ p - y) - bMat.apply (Ψ q - y) =
          bMat.apply (vFinal.apply (p - q)) + bMat.apply (Ψ p - Ψ q - vFinal.apply (p - q)) := by
        simp only [M6.apply, ← Matrix.mulVec_sub, ← Matrix.mulVec_add]
        congr 1; abel
      simp only [Φ]
      have : p - bMat.apply (Ψ p - y) - (q - bMat.apply (Ψ q - y)) =
          (p - q) - (bMat.apply (Ψ p - y) - bMat.apply (Ψ q - y)) := by abel
      rw [this, hlin]; abel
    rw [hdecomp]
    have h1 := norm_apply_mul_sub_I_le bMat vFinal (p - q)
    have h2 : ‖bMat.apply (Ψ p - Ψ q - vFinal.apply (p - q))‖ ≤ ((mulUp (mNorm bMat) lzEnd : ℝ) / ONE_R) * ‖p - q‖ := by
      calc _ ≤ ((mNorm bMat : ℝ) / ONE_R) * ‖Ψ p - Ψ q - vFinal.apply (p - q)‖ := norm_M6_apply_le _ _
        _ ≤ ((mNorm bMat : ℝ) / ONE_R) * (((lzEnd : ℝ) / ONE_R) * ‖p - q‖) :=
            mul_le_mul_of_nonneg_left (hEndB p q hp' hq') (by positivity)
        _ = (((mNorm bMat : ℝ) / ONE_R) * ((lzEnd : ℝ) / ONE_R)) * ‖p - q‖ := by ring
        _ ≤ ((mulUp (mNorm bMat) lzEnd : ℝ) / ONE_R) * ‖p - q‖ :=
            mul_le_mul_of_nonneg_right (mulUp_le _ _) (norm_nonneg _)
    have hkap_half : (((mSubINorm (matMul bMat vFinal) + 6 : Nat) : ℝ) / ONE_R) + ((mulUp (mNorm bMat) lzEnd : ℝ) / ONE_R) ≤ 1 / 2 := by
      have hr : (2 : ℝ) * (((mSubINorm (matMul bMat vFinal) + 6 : Nat) : ℝ) + (mulUp (mNorm bMat) lzEnd : ℝ)) ≤ ONE_R := by
        unfold ONE_R; exact_mod_cast hkapN
      rw [← add_div, div_le_div_iff₀ ONE_R_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    calc ‖-(bMat.apply (vFinal.apply (p - q)) - (p - q)) - bMat.apply (Ψ p - Ψ q - vFinal.apply (p - q))‖
        ≤ ‖bMat.apply (vFinal.apply (p - q)) - (p - q)‖ + ‖bMat.apply (Ψ p - Ψ q - vFinal.apply (p - q))‖ := by
          simpa only [norm_neg] using norm_sub_le (-(bMat.apply (vFinal.apply (p - q)) - (p - q))) _
      _ ≤ ((((mSubINorm (matMul bMat vFinal) + 6 : Nat) : ℝ) / ONE_R) + ((mulUp (mNorm bMat) lzEnd : ℝ) / ONE_R)) * ‖p - q‖ := by
          linarith
      _ ≤ (1 / 2 : ℝ) * ‖p - q‖ := mul_le_mul_of_nonneg_right hkap_half (norm_nonneg _)
  have hΦ0 : ‖Φ 0‖ ≤ δ / 2 := by
    have hΨ0 : ‖Ψ 0‖ ≤ ((Nat.add (vNorm xEnd) zEnd : Nat) : ℝ) / ONE_R := by
      have hsp : Ψ 0 = xEnd.toR + (Ψ 0 - xEnd.toR) := by abel
      rw [hsp]
      calc _ ≤ ‖xEnd.toR‖ + ‖Ψ 0 - xEnd.toR‖ := norm_add_le _ _
        _ ≤ (vNorm xEnd : ℝ) / ONE_R + (zEnd : ℝ) / ONE_R := add_le_add (norm_V6_toR_le xEnd) hEndA
        _ = ((Nat.add (vNorm xEnd) zEnd : Nat) : ℝ) / ONE_R := by simp only [nat_add_eq]; push_cast; rw [add_div]
    have hsub : ‖Ψ 0 - y‖ ≤ ((Nat.add (Nat.add (vNorm xEnd) zEnd) R_BALL_N : Nat) : ℝ) / ONE_R := by
      calc ‖Ψ 0 - y‖ ≤ ‖Ψ 0‖ + ‖y‖ := norm_sub_le _ _
        _ ≤ ((Nat.add (vNorm xEnd) zEnd : Nat) : ℝ) / ONE_R + (R_BALL_N : ℝ) / ONE_R := add_le_add hΨ0 hy
        _ = ((Nat.add (Nat.add (vNorm xEnd) zEnd) R_BALL_N : Nat) : ℝ) / ONE_R := by simp only [nat_add_eq]; push_cast; ring
    have hΦ0_eq : ‖Φ 0‖ = ‖bMat.apply (Ψ 0 - y)‖ := by simp [Φ]
    rw [hΦ0_eq]
    have h1 : ‖bMat.apply (Ψ 0 - y)‖ ≤ (mulUp (mNorm bMat) (Nat.add (Nat.add (vNorm xEnd) zEnd) R_BALL_N) : ℝ) / ONE_R :=
      (norm_M6_apply_le _ _).trans
        ((mul_le_mul_of_nonneg_left hsub (by positivity)).trans (mulUp_le _ _))
    refine h1.trans ?_
    have hr : (2 : ℝ) * (mulUp (mNorm bMat) (Nat.add (Nat.add (vNorm xEnd) zEnd) R_BALL_N) : ℝ) ≤ (DELTA_N : ℝ) := by
      exact_mod_cast hselfN
    have hdiv : 2 * ((mulUp (mNorm bMat) (Nat.add (Nat.add (vNorm xEnd) zEnd) R_BALL_N) : ℝ) / ONE_R) ≤ (DELTA_N : ℝ) / ONE_R := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hr ONE_R_pos.le
    dsimp only [δ]; linarith
  have hmaps : MapsTo Φ S S := by
    intro p hp
    rw [mem_closedBall_zero_iff]
    have hp' : ‖p‖ ≤ δ := by simpa [S, mem_closedBall_zero_iff] using hp
    have h0S : (0 : Vec6) ∈ S := mem_closedBall_self hδ_nonneg
    have hlip0 := hΦ_lip p hp 0 h0S
    rw [sub_zero] at hlip0
    have hsp : Φ p = (Φ p - Φ 0) + Φ 0 := by abel
    rw [hsp]
    calc ‖(Φ p - Φ 0) + Φ 0‖ ≤ ‖Φ p - Φ 0‖ + ‖Φ 0‖ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * ‖p‖ + δ / 2 := add_le_add hlip0 hΦ0
      _ ≤ (1 / 2 : ℝ) * δ + δ / 2 := by linarith
      _ = δ := by ring
  let Knn : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hcontr : ContractingWith Knn (hmaps.restrict Φ S S) := by
    refine ⟨by change (1 / 2 : ℝ) < 1; norm_num, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    change ‖Φ p.1 - Φ q.1‖ ≤ (1 / 2 : ℝ) * ‖p.1 - q.1‖
    exact hΦ_lip p.1 p.2 q.1 q.2
  have hfix := hcontr.exists_fixedPoint' (s := S) isClosed_closedBall.isComplete hmaps (mem_closedBall_self hδ_nonneg)
    (edist_ne_top 0 (Φ 0))
  rcases hfix with ⟨pstar, hpstarS, hfixpt, _, _⟩
  have hBp_zero : bMat.apply (Ψ pstar - y) = 0 := by
    have h1 : pstar - bMat.apply (Ψ pstar - y) = pstar := hfixpt
    rwa [sub_eq_self] at h1
  have hΨ_eq_y : Ψ pstar = y := by
    have hv := norm_apply_mul_sub_I_le vFinal bMat (Ψ pstar - y)
    rw [hBp_zero] at hv
    have hv0 : vFinal.apply 0 = 0 := by simp [M6.apply]
    rw [hv0, zero_sub, norm_neg] at hv
    have hab_half : ((mSubINorm (matMul vFinal bMat) + 6 : Nat) : ℝ) / ONE_R ≤ 1 / 2 := by
      have hr : (2 : ℝ) * ((mSubINorm (matMul vFinal bMat) + 6 : Nat) : ℝ) ≤ ONE_R := by
        unfold ONE_R; exact_mod_cast habN
      rw [div_le_div_iff₀ ONE_R_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hnorm0 : ‖Ψ pstar - y‖ ≤ 0 := by
      have := hv.trans (mul_le_mul_of_nonneg_right hab_half (norm_nonneg _))
      linarith
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0)
  have hpstar_le : ‖pstar‖ ≤ δ := by simpa [S, mem_closedBall_zero_iff] using hpstarS
  have hu_nonneg : ∀ k < 100, 0 ≤ uParam uBase pstar k := by
    intro k _
    have hcoord : ∀ i : Fin 6, -δ ≤ pstar i := fun i => by
      have := norm_le_pi_norm pstar i
      rw [Real.norm_eq_abs] at this
      linarith [(abs_le.mp (this.trans hpstar_le)).1]
    unfold uParam fcOfBin
    split_ifs with h41 h45 h59 h63 h72 h95
    · rw [beq_iff_eq.mp h41]; change 0 ≤ (uBase.getD 41 0 : ℝ) / ONE_R + pstar 0; have : δ ≤ (uBase.getD 41 0 : ℝ) / ONE_R := div_le_div_of_nonneg_right (by exact_mod_cast hu41) ONE_R_pos.le; linarith [hcoord 0]
    · rw [beq_iff_eq.mp h45]; change 0 ≤ (uBase.getD 45 0 : ℝ) / ONE_R + pstar 1; have : δ ≤ (uBase.getD 45 0 : ℝ) / ONE_R := div_le_div_of_nonneg_right (by exact_mod_cast hu45) ONE_R_pos.le; linarith [hcoord 1]
    · rw [beq_iff_eq.mp h59]; change 0 ≤ (uBase.getD 59 0 : ℝ) / ONE_R + pstar 2; have : δ ≤ (uBase.getD 59 0 : ℝ) / ONE_R := div_le_div_of_nonneg_right (by exact_mod_cast hu59) ONE_R_pos.le; linarith [hcoord 2]
    · rw [beq_iff_eq.mp h63]; change 0 ≤ (uBase.getD 63 0 : ℝ) / ONE_R + pstar 3; have : δ ≤ (uBase.getD 63 0 : ℝ) / ONE_R := div_le_div_of_nonneg_right (by exact_mod_cast hu63) ONE_R_pos.le; linarith [hcoord 3]
    · rw [beq_iff_eq.mp h72]; change 0 ≤ (uBase.getD 72 0 : ℝ) / ONE_R + pstar 4; have : δ ≤ (uBase.getD 72 0 : ℝ) / ONE_R := div_le_div_of_nonneg_right (by exact_mod_cast hu72) ONE_R_pos.le; linarith [hcoord 4]
    · rw [beq_iff_eq.mp h95]; change 0 ≤ (uBase.getD 95 0 : ℝ) / ONE_R + pstar 5; have : δ ≤ (uBase.getD 95 0 : ℝ) / ONE_R := div_le_div_of_nonneg_right (by exact_mod_cast hu95) ONE_R_pos.le; linarith [hcoord 5]
    · change 0 ≤ (uBase.getD k 0 : ℝ) / ONE_R + 0; rw [add_zero]; exact div_nonneg (by exact_mod_cast hctrl_all k) ONE_R_pos.le
  rw [← hΨ_eq_y]
  exact canReach_of_trajL (uParam uBase pstar) hu_nonneg

end Soundness

/-! ### Part 4: Concrete Pure-Int Certificate Data & Final Global Controllability Proof -/

section ConcreteCert

open OMA.S_mo_448773 Set Metric Filter

def uBaseData : List Int := [
  58501542986760629256192,0,0,883137872528844783616,9217607429331741573120,9123067865953980121088,12272849416539886059520,1152921504606846976,6351444568879119990784,0,
  47308981020037358813184,0,0,801863823983089712889856,1602602396577683143131136,0,0,0,0,0,
  1657522965371134905679872,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,
  0,153130510812236066309697,20611930659361210236928,32922826485553122246656,34262521273906278432768,51920637510383112163139,57481207455183569682432,157162800743491559227392,165226333746711846977536,2236667718937283133440,
  1813545526746570293248,48934600341533013049344,1354682767913045196800,456015042717146184417280,10638006723007377047552,985747886438854164480,1253225675507642662912,1955354871813212471296,5806112697200081371136,384177339987614571378651,
  15224328468333414318080,3998331777976545312768,194157745983316064993280,57082881187474565325065,4623215233473456373760,19960530009258341695488,8211106955809964163072,40386840306377849569280,7593141029340694183936,1204802972314155089920,
  31552002816575581192192,7612740694919010582528,103941412964588020984206,3533704411619985981440,312184626252928203620352,7249570420967853785088,1498797955988901068800,3404577203104019120128,3290437974147941269504,14240886424903773847552,
  4090565498345093070848,4466417908846925185024,3734312753421577355264,3564833292244370849792,5813030226227722452992,0,2461487412335618293760,1939213970748716613632,1231320166920112570368,350488137400481480704,
  0,0,2728965201404406792192,20934748680651127390208,5377225897486334296064,59172937166751296756157,19464773762277397495808,23933497514133536374784,43347542730208232603648,2142882166223534559330304
]

def xCkpt_0 : V6 := Z6
def xCkpt_20 : V6 := ⟨-7244299695523676365541,13949101185027012671067,34099186118961630712647,3154855284812191733521,8650397632795321369423,-1806486461108064418047⟩
def xCkpt_40 : V6 := ⟨-10975282535963521491520,20091171509755591626841,47436035181973403101700,4583449422096675096575,12313163967360182137951,-2729831348941436108372⟩
def xCkpt_60 : V6 := ⟨-348805716623608240181895,572274149146742025592541,1213418285812196785670000,134879697142492226174007,338798033624486366570368,-86741041048532812143084⟩
def xCkpt_80 : V6 := ⟨-1062377678404067564759514,560107228989011143539133,-383946761414372186758972,625540282387507187910171,85751064073992763254284,-271315811461080781800117⟩
def xCkpt_100 : V6 := ⟨-1164475672187057210495651,-234036506531325348757471,933543878029751144723327,488866410508318091149548,-533808895475131380998002,-165322809382032375078102⟩
def xCkpt_120 : V6 := ⟨-291217205965281452713586,-2613223320047779300734,1618363552969071163371501,319222661145543068322013,-164390820141275739510761,-26691881251851583375755⟩
def xCkpt_140 : V6 := ⟨-30730307992448140457572,131558427451238183567228,1647016066042084149597281,312314164343748519317736,-67019308064786847697866,-24681305853510903404665⟩
def xCkpt_164 : V6 := ⟨217821137723574599234618,1103365646609812257142660,1184832187154403039388015,210237197391506485074871,-287580749157387763463756,-194841753475532238138461⟩
def xCkpt_184 : V6 := ⟨274974033916468065618059,1018728324473204273268317,-1332924361281448538353722,-292112977495273973036842,-164119202529197760269325,-188546843408279677382814⟩
def xCkpt_204 : V6 := ⟨679255701417427575538511,130984835710354526143560,-1344991078491538212709594,-325453373400234531910712,357482371457544813448937,-3312878721450590435438⟩
def xCkpt_224 : V6 := ⟨1131985146087232995215406,-318507021891335931921926,365890091547438817913790,-509483138522312879135990,561942696778197532170291,178268513792862490276401⟩
def xCkpt_244 : V6 := ⟨360109090592294329037479,-1023178225935498590738484,-617135117603299184565143,-402787269175558456737752,-196886988712197750543289,236779939455689591617014⟩
def xCkpt_264 : V6 := ⟨-400673124307521509159318,-272407711276102442552667,-998267319716545521363293,-230718867663686118208505,-387862361629315731258452,29530223031364425600679⟩
def xCkpt_284 : V6 := ⟨-968884394336384950634006,1590973661398346995201,-6616573281558812518415,-359813511595792754812525,-546988334357452898423601,-111171059221925838043794⟩
def xCkpt_304 : V6 := ⟨-611992680921061784702961,1034471910090634215829381,60223560836152616391814,-400302071635538731122064,105490034108355211876657,-251760586987642845607788⟩
def xCkpt_324 : V6 := ⟨-50021391612279831261572,524740615824267193334671,-1145285773191196537219717,-121322116058539530334928,245788568585522173621066,-79449172435946090287973⟩
def xCkpt_344 : V6 := ⟨620818511752938070826379,409851888952952215384650,-946391392653142908874054,-153619713920364787435426,421457569628022622587401,60334362454650253998751⟩
def xCkpt_364 : V6 := ⟨1039712018851399593585894,45656467722202062816768,372800047679839297967744,-553995333730662783361063,272311249064616886442953,218407280632027529260016⟩
def xCkpt_384 : V6 := ⟨641896021880219306566751,-757283241210022707887594,-604632027015543084171540,-266064795491453457752647,-355042434657244109296701,168880026742682016135373⟩
def xCkpt_400 : V6 := ⟨-112,-38,-60,-16,40,23⟩

def xsBlock0 : List V6 := [
  xCkpt_0,
  ⟨-1462977012356194691330,2925332759342311305075,7312469980389047238255,658217214415127617304,1828257221968995290263,-365738570697089566002⟩,
  ⟨-2928584854127926019522,5852200054316184403508,14623601449705034287953,1316883939837887187189,3657018751810739038061,-732100812674056408550⟩,
  ⟨-4399455371768602977153,8782140797469498821109,21932050126217979701943,1976451569143583921318,5486790326617562088473,-1099710943112132697333⟩,
  ⟨-5878222448481435201268,11716702649968350866321,29236460168323164579359,2637375264790454377932,7318080536483695960418,-1469194272845131751017⟩,
  ⟨-5899281981191247484779,11729034339745746344250,29225678870265546639376,2640995225766899472322,7322133068626884607837,-1474190568099238391539⟩,
  ⟨-5920349675225826256995,11741400975637904842278,29214851201518053639681,2644630306000216773627,7326196972186431026171,-1479191247782987414922⟩,
  ⟨-5941425544116461943021,11753802521517514355976,29203977052330281983436,2648280539883086886671,7330272213936614358437,-1484196321321726521315⟩,
  ⟨-5962509601228472844830,11766238940926323694820,29193056312622790196977,2651945961905384665525,7334358760456037779483,-1489205798095680625284⟩,
  ⟨-5983601859760447286160,11778710197073048575418,29182088871987746226049,2655626606653910144763,7338456578126735698565,-1494219687439669593582⟩,
  ⟨-6004702332743484345809,11791216252831270040482,29171074619689584267385,2659322508812116166369,7342565633133278317722,-1499237998642824744042⟩,
  ⟨-6025811033040433188565,11803757070737325212655,29160013444665671215104,2663033703159832676599,7346685891461873557066,-1504260740948304103888⟩,
  ⟨-6046927973345131003149,11816332612988190392621,29148905235526982801800,2666760224572987667044,7350817318899466358363,-1509287923553006425776⟩,
  ⟨-6090211300345200328706,11873146796581292602596,29248100760968457108744,2680451288217187757376,7382573403112147365151,-1519858105695349393290⟩,
  ⟨-6133662750035743460985,11930090336557706295971,29347165643667993533484,2694185730088452522325,7414371704752428498204,-1530470762883993001392⟩,
  ⟨-6177283060217255827215,11987164074921038710151,29446098748869992856802,2707963921598698286188,7446212474688417847501,-1541126114329389570165⟩,
  ⟨-6221072969801433706296,12044368856491043820243,29544898933372949418511,2721786236870506572447,7478095964046544472593,-1551824379955395041706⟩,
  ⟨-6474168761843594700463,12518888056823732866887,30684969281274526952611,2829551549770715632469,7770625417116809507046,-1614840288683390484448⟩,
  ⟨-6729027243266221968662,12994486870493623492133,31824068642429884391788,2937642135916489092747,8063509158314578303139,-1678278391798713256068⟩,
  ⟨-6985715240465661154519,13471209643738580791614,32962155113080161567970,3046071979987088672879,8356761684068489196990,-1742154993455861859054⟩,
  xCkpt_20
]
def xsBlock1 : List V6 := [
  xCkpt_20,
  ⟨-7502473955868080238272,14423473718781796113692,35223306312045212873942,3262941108680385194430,8941475429068895378193,-1870695921781129665104⟩,
  ⟨-7762657569710200878383,14899093344329537383859,36346295038317499800814,3371405709237871912711,9232962181859468390894,-1935388097533822556375⟩,
  ⟨-8024916498085651597639,15376005479625155564265,37468108350874550500153,3480263728493481104006,9524872694529848685442,-2000579233135052506628⟩,
  ⟨-8289316833010147646520,15854256055153435172177,38588701536420279159507,3589530057622094294895,9817221924569611237583,-2066285645506891765249⟩,
  ⟨-8635055823110196212034,16491611375565053670500,40101547649788965649209,3734723362067466019981,10208531460611255359356,-2152301926588821462417⟩,
  ⟨-8983876895996726956028,17130882692998060738119,41612652655780129664256,3880499468716586541961,10600469095117338730014,-2239058977765561574317⟩,
  ⟨-9335899326535876416718,17772151760458789694998,43121937543235076976346,4026884705359390342396,10993061463561282185128,-2326586148404788987105⟩,
  ⟨-9691242661065339851867,18415501393664818143727,44629321710285889143440,4173905916936959222261,11386335520685703191748,-2414912937553541911492⟩,
  ⟨-9741509388635222103092,18446396680487489857434,44601677675141989982081,4183226416454590838203,11396488458031001190604,-2426959641451023067545⟩,
  ⟨-9791807023544168259600,18477416442692029163439,44573856202059003931198,4192604659858893765500,11406680226514114565690,-2439023050980964823085⟩,
  ⟨-9842135621751066633444,18508560438487637389117,44545856636699458669664,4202040851454870055464,11416910616705570923010,-2451103213554383252408⟩,
  ⟨-9892495237646287877518,18539828422833939521250,44517678322013446116899,4211535196333917747077,11427179417319121451082,-2463200176141105306002⟩,
  ⟨-10102532104082951487190,18889271513563848527527,45282628977429313226879,4292688959914298383435,11636109259330486734229,-2515215579350379144253⟩,
  ⟨-10314400020896718943689,19239929780224890668661,46046424428944249521995,4374228134318333405607,11845435410748533412558,-2567678123045271710224⟩,
  ⟨-10528132327365902386586,19591830369860749631200,46809035157182972455623,4456162484018337940153,12055166514051282162013,-2620596446741905319519⟩,
  ⟨-10743762446698506257629,19945000725548690047572,47570431115601469639983,4538501944191429496655,12265311288682158291053,-2673979238255847351361⟩,
  ⟨-10801585478235289781484,19981318248604978129595,47537167699181112262946,4549629738891998805756,12277206147232639654450,-2687911019984616789984⟩,
  ⟨-10859446465108554860169,20017786121315603178664,47503681159328497209360,4560830066983005487243,12289146742366507718225,-2701863593890143629435⟩,
  ⟨-10917345465670760396874,20054403993410109932943,47469970615124248882476,4572103202891383016484,12301132781010265485705,-2715837017815703726679⟩,
  xCkpt_40
]
def xsBlock2 : List V6 := [
  xCkpt_40,
  ⟨-12223333308674835072781,22498027633138816724214,53311469301150925885230,5128444489734333516394,13805118831956749099890,-3041287863642625007778⟩,
  ⟨-13487286034388520578439,24914741795870346696393,59177954018585084864647,5676435612033459425225,15300302927731902936265,-3356565522927204398628⟩,
  ⟨-14768887188414238721833,27342422336278822017296,65034463521361572276698,6227765729076825280822,16799078354793279889317,-3676086450235847294937⟩,
  ⟨-16069888930548920279481,29782200457487163102791,70879938942550915230469,6782788536351818454409,18301814240094185188180,-4000275887950330420242⟩,
  ⟨-16198514861149294507567,29863210600239326322267,70805542718665258400142,6807672761353662846651,18328325299779562045743,-4031295492928027260733⟩,
  ⟨-16327266640222672901079,29944717715474086153186,70730403482084878671395,6832798477928883155151,18354986753913490838883,-4062384189384648346659⟩,
  ⟨-16456144539674839177082,30026720036886281252610,70654516855887403511165,6858167048802870870696,18381797134761844714824,-4093542258417547773421⟩,
  ⟨-16585148814195413042076,30109215761772511319970,70577878436323188925611,6883779844357062735757,18408754954238212936077,-4124769976157674709172⟩,
  ⟨-16714279701082410797229,30192203050514783744160,70500483793042289477612,6909638242540750945411,18435858703689689489015,-4156067613697957160855⟩,
  ⟨-16843537420066295636428,30275680026060352793537,70422328469328211985287,6935743628780585733467,18463106853681530006028,-4187435437021003134385⟩,
  ⟨-16972922173133540077141,30359644773397785452960,70343407982338573257259,6962097395887732120787,18490497853780702899828,-4218873706926119545225⟩,
  ⟨-17102434144349723739685,30444095339029289781630,70263717823352783140207,6988700943962642358585,18518030132338361475893,-4250382678955649450340⟩,
  ⟨-37540224467050726797779,70782142717409354354389,170272601023224470449541,16084647885137801661909,43656376834667103111917,-9356268118814156944572⟩,
  ⟨-58832792744076130280252,111641044125956352601117,269814123254594382507526,25337198466522113546680,68965494720539078253878,-14666759985235798335273⟩,
  ⟨-81481331480752536006196,153337503967991592758411,368596927750546335213150,34843792036677879211084,94549025929926445808113,-20302806962712295917186⟩,
  ⟨-105994471999910589869325,196217926935764346372299,466286286693658929480410,44715976472702121449085,120519685355720565567542,-26389443813279169945288⟩,
  ⟨-154334849245411582446246,281587622371971360996104,661777760753084831667441,64361604024146538568566,172313799766189958749643,-38404491357704316364595⟩,
  ⟨-209472425848108671537582,371476594480244717849029,852936882455078158121634,85452056913995119171088,225576157500970667884959,-52082567861673674830731⟩,
  ⟨-273549746239662208347181,467670858990331805459174,1037728012031920732882206,108659222938102357980131,280863861228480780462882,-67987005756869345990518⟩,
  xCkpt_60
]
def xsBlock3 : List V6 := [
  xCkpt_60,
  ⟨-390703321173568701645065,602895413404170138168201,1180586643794052898217833,145757045689928222180259,348440850904983634640599,-97338499234403662783203⟩,
  ⟨-433252940628116269631198,635596253494971343719651,1142398608872923605085956,158352875562713539701762,358421493863993647883962,-108355085383089963263506⟩,
  ⟨-476366402639042527430472,669930273035733401951395,1098335684549792744140919,172821876314299596547980,368456352354506827853726,-119780773891132927036001⟩,
  ⟨-519907464257822532138199,705324020893908451060066,1047888665959572629454619,189312087755647599930387,378202406512803991793715,-131587178766162939549479⟩,
  ⟨-563688743398309172899962,741059986319766078383787,990589134986566749129352,207954207509186497011767,387252243479292666353799,-143724475832852959589545⟩,
  ⟨-607471027409422748007394,776263836100381794992572,926049404672776233061429,228848289395752217264008,395131701640659529070863,-156118612249950278764505⟩,
  ⟨-650965974635128631870426,809898997848136522596475,854010669298419712507353,252048010216592618194392,401301514921299453608484,-168669200240327542237120⟩,
  ⟨-693843213899041129155117,840772166019529954801775,774397846816823371056184,277543112048390145642053,405164437315462623207972,-181248581990269062576837⟩,
  ⟨-735742632660393140783305,867553375223302630176409,687377935890559434793722,305241172978766659191324,406079224881514120661298,-193702599051270770854401⟩,
  ⟨-776292158690748387485088,888813696174133504028648,593416816347339849662973,334950459169222327401543,403382441216183758977624,-205853565699306072447502⟩,
  ⟨-815130553300997349031861,903082149896604783173214,493327637475353976940721,366366148012830042266732,396418267052958826317287,-217505796288031855657787⟩,
  ⟨-851933694128883828568429,908921036672742646687683,388302762887040783865492,399062520331606195747584,384575346290313232663085,-228453751761317447669440⟩,
  ⟨-886441686882367806964621,905015727851727660678847,279921244443933936025884,432493618168544282588256,367328320491718359783749,-238492462733988400111740⟩,
  ⟨-918483170399618712483873,890271589157195055124302,170125442304694067853026,466004218806770827860812,344280357730853128660589,-247429414204183756601355⟩,
  ⟨-947992689720750645575311,863907897233994736302562,61163813561976735889316,498851770650570930503993,315202032098227273935717,-255096643821213391801949⟩,
  ⟨-975017290311469605035370,825537271161472730035167,-44498350898697603464401,530238333806761404369069,280061714237323135715999,-261361539691908450930511⟩,
  ⟨-999709655433849124267522,775219935528956981411397,-144293312034727622185444,559349901886235002829481,239043400742055504831658,-266134835900891212219979⟩,
  ⟨-1022307040497157857107922,713485184160036351683667,-235679204872079012025790,585399176020746346613632,192549581998723967353338,-269374640745695972435059⟩,
  ⟨-1043097574681057895088937,641317146967794283505732,-316268930271756609022029,607667286779241473651135,141188964721695437227928,-271085945465846467109985⟩,
  xCkpt_80
]
def xsBlock4 : List V6 := [
  xCkpt_80,
  ⟨-1123644749717299850154560,560596496491761509145937,-238230012134661454036401,659908144130197418565095,80291135969641697053171,-281681679645763073115799⟩,
  ⟨-1187402341296997131769990,566807844335240368619277,-94674044426971855831723,694790640291300091619121,74697811578561416547260,-293003618855691535335718⟩,
  ⟨-1253781403102691920656667,578948113288891961769329,46029873245410513451450,730322555976455859400063,68989504766098111791775,-305257138506164413178794⟩,
  ⟨-1322960772199016593399707,597196303269074254758381,183104554011544808088119,766660227270967890352062,63133427348799597888034,-318441744094483038867438⟩,
  ⟨-1350363802535921015419884,530646558998022088277785,118679411829927480119654,782082653862443217924581,3175715014813215542900,-320528391907736313721093⟩,
  ⟨-1374070988103931795908005,455579779751820260122610,71460473918283588831948,791627929591466853802027,-60170071776915858790002,-320201426258812599936168⟩,
  ⟨-1393918681800719004862923,374619245052393798126117,43331942590554817895660,794873146580509440067478,-125228290639040308359634,-317526083666871221679297⟩,
  ⟨-1409650293929547529458668,290674634195045356272373,35324944859320472534200,791695108049319084074930,-190208375012271032368841,-312635361598650058555057⟩,
  ⟨-1420906025743569881111417,206725177681366496490159,47556593090599784980160,782274828783953488831393,-253313989731845549744045,-305715615326326485428419⟩,
  ⟨-1427239885148196933550753,125607143923260598298858,79246144276478209003977,767075803187090320297993,-312849528381535872292352,-296991370643311813731347⟩,
  ⟨-1428162490070341340229346,49828462497985759364554,128801300702040792915658,746800192001603019226033,-367314783988955317928701,-286711281838533620886700⟩,
  ⟨-1423202526625975681814396,-18572777371348367504964,193961237331831436414719,722329050073392251120149,-415480698162638905117188,-275136287426000639154252⟩,
  ⟨-1411975776313085065456575,-78116375567006956931628,271978925364213317118569,694653667252120078473063,-456441319022191903208385,-262530175825318934185796⟩,
  ⟨-1394249232978517431205551,-127912165353307354219361,359823339984037966419917,664805203815252012671728,-489639381134238808224617,-249152204373479089347376⟩,
  ⟨-1369989197236604527758823,-167640189398052326349234,454381953974438803175841,633789217120456461990314,-514865315478314320152435,-235251199062964221241344⟩,
  ⟨-1339385869143829504860844,-197488000951593239620372,552645553540138540130756,602530484597978444637549,-532231968480732327811406,-221060641573490969602960⟩,
  ⟨-1302851826649555221596840,-218057678653779610539681,651860901723735350299232,571831831898265695540874,-542129608683643796400515,-206794487406462137577919⟩,
  ⟨-1260996620323606235553361,-230256648393025879503012,749641827916556231007272,542348670450893087268628,-545167530082694552470344,-192643708099195755222442⟩,
  ⟨-1214583430295809333624674,-235185853103481297649441,844035196979341896919042,514578934406362416764918,-542109359747575395926438,-178773709408095544585501⟩,
  xCkpt_100
]
def xsBlock5 : List V6 := [
  xCkpt_100,
  ⟨-1111581529975413005273797,-228003246655979322219518,1017113313795014475893540,465414327011489851594548,-521152073060822789322514,-152401885864229104208316⟩,
  ⟨-1056803037612030031293950,-218217753958981504009669,1094090976744018162181853,444305608744760207608883,-505008851164149726605805,-140095173605536192770202⟩,
  ⟨-1000994178127477954244464,-205703525689994461176060,1164168781280265310880228,425526352335283634461136,-486196844013681817957830,-128462061055915451285192⟩,
  ⟨-944930169854177362711590,-191349962048846795090268,1227317729891650440607436,408989652266650835314116,-465456805389623825061582,-117539643939837161395900⟩,
  ⟨-889288143682899717458768,-175902390305617014229787,1283722272921400471504725,394557698487679407662471,-443438800589252771550552,-107345752206242882924668⟩,
  ⟨-834638028189130344100683,-159964048596260910128787,1333719652810668276492515,382060877641370109666557,-420697163700566205109864,-97882175187296806745890⟩,
  ⟨-781441688833289675248887,-144006147695725648578872,1377747360141795551974655,371313311095611180168929,-397692068704489131052723,-89137852339126006028632⟩,
  ⟨-730058115963227371787352,-128382658702064848662173,1416300044141504027481269,362124789661043743978143,-374795621589820038467508,-81091856563890645444528⟩,
  ⟨-680752568409958033991873,-113347198727921750530186,1449895914583052644237319,354309407580556003375857,-352300669252391883898674,-73716059232243207161362⟩,
  ⟨-633707898576143097445453,-99070131086737793735378,1479051838666907282663831,347691381598219054840494,-330430901120303000049811,-66977420950645668374758⟩,
  ⟨-589036685282041835389276,-85654656218165279052066,1504265897245628827054101,342108604132825070415606,-309351206581607987749182,-60839895085682817345213⟩,
  ⟨-546793197202238787495040,-73151197360758964335464,1526006015343589134006314,337414463534112730107983,-289177595126673029670381,-55265961072897437946712⟩,
  ⟨-506984554849977032531664,-61569772923536306963194,1544703321444645833717185,333478403556919269364186,-269986264041244178393905,-50217822922959133924960⟩,
  ⟨-469580733303133858753905,-50890310371985514953425,1560749035950439947853178,330185614009283279578050,-251821606641791316752955,-45658317484479393047507⟩,
  ⟨-434523249941254551049510,-41071018698017830281332,1574493881647428517133539,327436161706070634980819,-234703099275480304616014,-41551579530002108494298⟩,
  ⟨-401732519918796655079753,-32055024174772247763804,1586249208938543534375441,325143794963426095415674,-218631099162405896426352,-37863508921660694980106⟩,
  ⟨-371113949419855464897078,-23775510225529098783664,1596289213499969478616504,323234590371199513229867,-203591640066621593911002,-34562080826467464025995⟩,
  ⟨-342562885764377092567001,-16159605368487020076581,1604853783147917865129759,321645558665287085365899,-189560339981870600134274,-31617534520160546424766⟩,
  ⟨-315968565510639575336354,-9131247054229653859469,1612151640831546486684060,320323286495262869001240,-176505543686736038184787,-29002470629357045221415⟩,
  xCkpt_120
]
def xsBlock6 : List V6 := [
  xCkpt_120,
  ⟨-268194378859462235410024,3471435239454822346608,1623645450156701805529544,318305703929356492955912,-153176925270126060526691,-24663132550050417295717⟩,
  ⟨-246786792289009036881558,9198569868322686329922,1628131364733472775293151,317540523197413000166469,-142823328111807203482845,-22895915249809321693753⟩,
  ⟨-226883591670741125332133,14642397955669267513963,1631936130892018511283382,316900388074074103053083,-133289384802907155303629,-21372175008460279285961⟩,
  ⟨-208377274562471136916595,19875314372678712504347,1635157821674279912709036,316362917822199300971346,-124535231728593246470340,-20076031794284212444185⟩,
  ⟨-191164298998128144179126,24967916979662091811515,1637879916384845309313302,315909378093433957969636,-116522457128308795383575,-18993695168975512378866⟩,
  ⟨-175145451181601688454958,29989200031123250706320,1640173204190246412128958,315524073442376397208817,-109214599825945669402145,-18113380598959252175200⟩,
  ⟨-160226026257763610231034,35006872694706775837137,1642097436893441294755353,315193824776411265836966,-102577514641321424256808,-17425230556514820840567⟩,
  ⟨-146315865491900813431302,40087770699954042782897,1643702747550475171400621,314907520447509020543959,-96579636376130117432207,-16921243130650557210338⟩,
  ⟨-133329284456060154801225,45298337667614368108558,1645030852818386294864750,314655730162972929697298,-91192167919387768542481,-16595210083474637247170⟩,
  ⟨-121184919587399994726725,50705159332494368889770,1646116056474583023291347,314430371587458030387303,-86389212819152239083074,-16442665703500534666666⟩,
  ⟨-109805514565381590225845,56375539005704500558858,1646986069979975485945940,314224420285031901235542,-82147868446663728377095,-16460847375401085991689⟩,
  ⟨-99117663164338407166730,62378106512220470940411,1647662663646855321661081,314031654412284939161994,-78448292471257430373728,-16648668466741344298751⟩,
  ⟨-89051521400307580974556,68783455716185386890559,1648162159162366007479263,313846426259657708855612,-75273752619058030335427,-17006703893216605004166⟩,
  ⟨-79540498750194939345748,75664807783831032527468,1648495771056998911967209,313663453308907941547553,-72610667471804348699242,-17537188536763340661396⟩,
  ⟨-70520935844355851694530,83098698655368518746025,1648669801271538840183975,313477621905352677405412,-70448644256443478353728,-18244028530633965321445⟩,
  ⟨-61931774211000334745165,91165689877134482903687,1648685687290356082836506,313283796918718586243084,-68780518077478150325654,-19132825268695525009653⟩,
  ⟨-53714222295917226288233,99951102010830318486284,1648539900362031669063718,313076630876060487710647,-67602395759212186745035,-20210911819250748987609⟩,
  ⟨-45811421029235416064528,109545769267002514851323,1648223686082610616657645,312850365987273070115736,-66913706307705400021815,-21487401201115542174793⟩,
  ⟨-38168111618646278311719,120046812732909593557557,1647722635019128191549562,312598622243093062776008,-66717258888899731393374,-22973245682234956271430⟩,
  xCkpt_140
]
def xsBlock7 : List V6 := [
  xCkpt_140,
  ⟨-23444976393123340248660,144192675459828577913885,1646076199560803413672970,311988639612795694544684,-67829624741831962382584,-26626427668981700054833⟩,
  ⟨-16259725051291192808830,158070272448406475072414,1644867091880202998512666,311612278269330073642960,-69161569761377189161360,-28825524872830671211870⟩,
  ⟨-9122507691860337469196,173321349555483257432603,1643343295426680082053510,311173546485624095564142,-71032165178840253860694,-31297663183853379755836⟩,
  ⟨-1981345904983920545361,190086163531220472767428,1641448202700271208276431,310658741574301898646652,-73462155891508978876894,-34064141190211308528187⟩,
  ⟨5215922752503280062446,208515717407608921021515,1639112024689917350001371,310051517481735471891564,-76476051207317501584162,-37148561009901044572541⟩,
  ⟨12521861550449315245887,228772239165244143089220,1636249347506930064047665,309332327602790971093818,-80102131986255483752745,-40576879256801819279867⟩,
  ⟨19989603558330672979199,251029446711613971436097,1632756204786720175122782,308477770924335109094761,-84372403878164919040439,-44377425549805305136531⟩,
  ⟨27672955724179757816363,275472502658228830409765,1628506599016982809825204,307459826884039840392086,-89322470630647161312856,-48580871514009719863077⟩,
  ⟨35626415398642981317719,302297530622990449202461,1623348403983076932273841,306244964452548421807178,-94991293120401364976803,-53220127722519749468974⟩,
  ⟨43905069607785411065667,331710524741575400546373,1617098585399559585063132,304793112338792323297252,-101420789331537400790748,-58330139076598927039711⟩,
  ⟨52564338699662785138824,363925434504768455185710,1609537691053431069731631,303056480643519955932809,-108655217662800191851655,-63947540499486433143251⟩,
  ⟨61659515558189918725012,399161147136660846640711,1600403590428323335689647,300978230819665281264290,-116740270513801357592139,-70110124377169809762287⟩,
  ⟨71245039470970136892333,437637019673885943220631,1589384493695837695329061,298491001908583278148169,-125721787173367753272979,-76856058940440936637705⟩,
  ⟨81373430384524878532132,479566534785373632934605,1576111360281179612507346,295515318643746543332103,-135643975219983796218584,-84222783097963128200439⟩,
  ⟨92093795710527716128074,525148573573674613346743,1560149929490931881340921,291957933580918132504066,-146547009434022769876237,-92245489022797199116429⟩,
  ⟨103449810047763193924758,574555725833441266649158,1540992783623692592082542,287710193783168213736834,-158463859508724559387820,-100955090911707679590335⟩,
  ⟨115477061577562860356162,627919012265479302561932,1518052102162072918076811,282646575762959664767983,-171416187634070586016308,-110375570023851648637526⟩,
  ⟨128199662899584409309561,685308404067927750274765,1490654096637317267659228,276623602868445250259238,-185409162268875194901353,-120520587589293681452520⟩,
  ⟨141626046691044985713778,746708637990939084956894,1458036534486710285612996,269479447889857546840765,-200425066857603374551813,-131389276258822274301059⟩,
  ⟨155743918671947229312270,811990101043975566768932,1419351254455471633389410,261034627396395769955281,-216415657914443902573385,-142961168202453168275233⟩,
  ⟨170514435316423054923690,880875075463467267066464,1373674102149940147367714,251094303450837576927070,-233293365551792161937084,-155190307197041887953147⟩,
  ⟨185865825605717384904333,952900473667715106838900,1320025178368736943835465,239452802423893467640054,-250921652014688503281448,-167998737540627064069418⟩,
  ⟨201686895292295071283467,1027379419202773087250404,1257402530955212445695407,225901004367768016761834,-269105165752526963635145,-181269775830500036676310⟩,
  xCkpt_164
]
def xsBlock8 : List V6 := [
  xCkpt_164,
  ⟨230132214945521646858188,1188072599259056213937142,1120230869576339331148650,194099792570441690391676,-301300959527069724715042,-209660456829523000339607⟩,
  ⟨242145374874772365370480,1273243093649410361856557,1043158319866243890554399,175714827845838553432108,-314750142502681192259521,-224717156422640951031252⟩,
  ⟨253643577967259118864347,1357209685248306917927125,952760397422812234000789,154984297872873756722936,-327495435507470730628021,-239702245349649832238353⟩,
  ⟨264373029722596810819562,1437954285712615667349722,848514959375313150556683,131882141510229460023313,-339035667752361115999886,-254240413926287657534834⟩,
  ⟨277351145184207570866928,1505743916526424501585181,714208650201035110868772,104877172627758456014191,-352862206034460183629072,-266889960516538099361144⟩,
  ⟨288902026151774192091985,1563870552743894838974635,567632902897624061831657,75554226154690953349026,-364128198550438812539970,-277838674899243584871224⟩,
  ⟨298673053133696983797888,1609849284163829542096814,410450634283070136536517,44262589022921595433599,-372237609680838780437478,-286644203296954778732620⟩,
  ⟨306371531755422446463359,1641520921036515851444376,245025059425537551423034,11486841208992979887663,-376678777232306752584462,-292920680855149477772323⟩,
  ⟨311507331116516730502734,1657961196936771924214713,75814546574473446853554,-22025328442777445038671,-376703336882783411422932,-296469628420545200533817⟩,
  ⟨314333033353268139551201,1657729726422488090992652,-95411823293857198632358,-55732326334565608785388,-372511163689664973658693,-297062757148374302727762⟩,
  ⟨314914915746938217484038,1640743331121660006397992,-265151893113876640819367,-88943709754765815103804,-364103987924883158116397,-294677487631529091025162⟩,
  ⟨313452249762320568405692,1607746301677494855671987,-430014873034725634603049,-121000192775438294689802,-351679504628496406302125,-289438468415667772878302⟩,
  ⟨310230133755823989742667,1560296315699475669334897,-586815226099820574890092,-151307166189600484685611,-335566460323167924147670,-281611990172713246628966⟩,
  ⟨305688519973843128691433,1500387209197892237380726,-733270570214939891223744,-179418984994831569929812,-316305953521020665742158,-271549833913282689603821⟩,
  ⟨300283337701229576704548,1430430589648934240855392,-867608685945046320877480,-205015128517581082828240,-294471571888561494192291,-259675859053141165333770⟩,
  ⟨294487564124732475733646,1352976267165658802235256,-988765135338276659306971,-227916751764002807540336,-270659293240076834426354,-246439881909712275564198⟩,
  ⟨288368289962728369735237,1271467828257607452970509,-1094171969109198858426047,-247862883178951100630186,-244907797998401100675406,-232400773598248700965265⟩,
  ⟨282838366318457533534840,1187350339917221307503660,-1186235818348348812696369,-265103483967850674207773,-218297489833966312876139,-217854091906551297658379⟩,
  ⟨278268771452429961403644,1102569948961782864277535,-1265532475017738915810594,-279786392064376348962120,-191255649340618776071592,-203142198481006727338739⟩,
  xCkpt_184
]
def xsBlock9 : List V6 := [
  xCkpt_184,
  ⟨273090024490888823302625,937370118156694716652936,-1388757394897140327100961,-302248828772374936845561,-136967131806009321012365,-174323142735705705668948⟩,
  ⟨272979139349842173371596,859152059293492106796422,-1434837413048365304457022,-310496962307050922127780,-110142299185660178540798,-160597112302078169968165⟩,
  ⟨274805735505479064348968,784706585747490432246104,-1472259820230180768843601,-317098320285181874709603,-83735854510427592328757,-147477216619538957267287⟩,
  ⟨278699875601744677026129,714427695137499660007284,-1502063029158766958900359,-322280869000401775190311,-57779235363608560902943,-135028899272228801311780⟩,
  ⟨282529093872750461900838,653646931473960570724999,-1512851872599866909334121,-325090405769604966413559,-29237657254483308933253,-123888714166469766478981⟩,
  ⟨289082644953124628836487,597522175176461127607094,-1518014619444857990866573,-326810923639646326619843,-1257484704571338447249,-113405055735993847987655⟩,
  ⟨298366210566189000309317,545931424305607746272811,-1518226179352988334948492,-327630500116691308257262,26254921029300261138495,-103542414814669599126657⟩,
  ⟨310375111329285429750338,498697537631197287671508,-1514040542479231639816397,-327713277268750044703698,53405430064285420204629,-94255009880226743373773⟩,
  ⟨324911353572414440253028,456019000310962390555729,-1504896066644294768200523,-327109287368835948679040,80549156384589571841809,-85538484841426528934868⟩,
  ⟨342168528788089672091774,417268299939088311090393,-1492139955437815284469176,-326033394127014196900943,107537058262410607760578,-77283422156745207614038⟩,
  ⟨362112524243413907555511,382208960919483449124147,-1476008744199887764726959,-324598330230456181233790,134474597503112689037766,-69431437593472793268710⟩,
  ⟨384699821461854515573555,350607361116654867343562,-1456651916649443561872651,-322905580520585656442146,161457535889398242410262,-61924193430641669564606⟩,
  ⟨413726335129818024803812,314050521284214702044757,-1454462805269840355404393,-322916300386585618881534,183651817488978862748032,-53743149906248708842605⟩,
  ⟨444917238770300457800967,280458000231159053311486,-1449064041310431886863333,-322898965863855887233189,206405286853070989584855,-45911953726320739205411⟩,
  ⟨478329081430540080524222,249649542720056938475124,-1440456269335995132800840,-322909550551755612129675,229789193047929169929268,-38378809628658836878062⟩,
  ⟨514002277863398660477007,221444413720906453071720,-1428571905149294076902279,-323004217019951720247897,253861837682250861244531,-31090752404116170979538⟩,
  ⟨551965886613419666420845,195641862145570106687951,-1413332289355443750236388,-323245603298795341842381,278652106324558694275355,-23991818877197801541475⟩,
  ⟨592199931323767466197859,172084440277745131345456,-1394493614130612295765394,-323689861977927458453722,304194358837797787860366,-17031273367440983671473⟩,
  ⟨634659662114229060429196,150592931489298995797588,-1371810768710985679446602,-324402216915551160389780,330483324096247768716447,-10155852744515071082472⟩,
  xCkpt_204
]
def xsBlock10 : List V6 := [
  xCkpt_204,
  ⟨724672628145267893540003,115396635382842351659601,-1307783870960679215357300,-326391599201326885419420,386517455768783960688129,3274979972604058289829⟩,
  ⟨771847003489463607818791,101240971820664986680614,-1265685434905922300464383,-327837307264768257310964,415914421788216302584687,9970397869186803169792⟩,
  ⟨820433930335051167850944,88297011728781675158646,-1218320908561620381508789,-329888516724156383307194,445486470872733602001568,16818335800561408332353⟩,
  ⟨870001586486239491740707,76316439671318346021869,-1165330295937742569388726,-332648852251233569561457,474988486027615612504036,23861337215129156760377⟩,
  ⟨921251384157913046078527,62679455886956648597958,-1112390063357430836684008,-336754752746212950434711,502711238571879915830887,31418331768345915587055⟩,
  ⟨972454779900048297444698,49481635561764284450315,-1053348503307869432958356,-341768614908072000867260,529867854272275062901495,39214078213075536579681⟩,
  ⟨1022965442108161828304604,36349193067709907048826,-988045478947408288889415,-347790172937798243066472,556042135080792192034584,47287402759535490075570⟩,
  ⟨1072051902283732104480585,22856282875856285729057,-916448501707944797786428,-354912591617884512417264,580757535035946410395432,55673303851755683165530⟩,
  ⟨1106764871937325787072445,30729096681551717349545,-781178739612667080154912,-358218677036202142310458,616785432131311633605906,61707362111507594182163⟩,
  ⟨1136343483948170896569189,36188471858202065422489,-638888182221901614369613,-363022503610043864248806,648351154194819070097378,68343815936240864917670⟩,
  ⟨1159256302068884936324306,38643953226312317485300,-490471946987127288798197,-369378382793040657118022,674768692359569946510539,75518904267274077279311⟩,
  ⟨1174133794732936008881524,37440778540758062151161,-337174321923782975539558,-377289640517291968970965,695426478502806736543719,83172850068310129153061⟩,
  ⟨1192339295938345491531325,10112764729454377237348,-236985496415413373950293,-391574262183427762890768,696745003058227094861792,93977914145095393488230⟩,
  ⟨1203570604111476553909679,-21221009500106957897390,-136605110771566348489353,-406955332711016795281205,693122091757325339650664,105084478497286735583835⟩,
  ⟨1207683020793557498545467,-57122463612182764801542,-37717490708988707796469,-423248753648030182346187,684325226015016252571317,116502142955438773363341⟩,
  ⟨1204740490225833158924496,-98062856657357364149807,57887918129030761376433,-440226605392908724229233,670239740193869972180231,128234805878391289466275⟩,
  ⟨1195286389706628324218469,-144861018380873427362531,147141648588858215269066,-457724310020958843660042,650587638212542703958247,140337313193624107026064⟩,
  ⟨1179573567451346899635209,-197218733031265658980571,229394176399020903763652,-475324555307822818053967,625813214066312333910424,152733003407799500666151⟩,
  ⟨1158225598055579031725616,-255159248571638605325911,302868748724223710345386,-492695232668081002828525,596153459922554909584391,165392779970259767768826⟩,
  xCkpt_224
]
def xsBlock11 : List V6 := [
  xCkpt_224,
  ⟨1101660441754462084156782,-386853378671903447703732,416958817205219082840294,-525318643386313587245556,523605591378377136263230,191286266511171786614305⟩,
  ⟨1068097907226479857144245,-459577816552405271329731,454685975631222910535861,-539832410757824401015072,481617620289610628174209,204345855731058000081360⟩,
  ⟨1032116370768922947528522,-535793427707675467025127,477926757766291440428585,-552654729189012309221105,436517620132075400394221,217310771665023610505961⟩,
  ⟨994471596201159042677369,-614354356139625523618670,485784006898840615390537,-563428584623187376832233,388889152807515903626877,230006274191384907981019⟩,
  ⟨955803660425843032104295,-693827874845326498212287,477739473152971668557188,-571814281056051620343042,339374739772452984710644,242214164352781412950641⟩,
  ⟨916666406055914182033679,-772619296345673107664119,453434106525080387883031,-577526421050613331122004,288605163392901468415831,253687859101891020686421⟩,
  ⟨877461143217828805803201,-848906356157760106815151,412978399508893543053673,-580325475282705772520199,237260227814423273804362,264145341542832899305550⟩,
  ⟨838448751311008051011295,-920743950037165978151566,356914167077008584660140,-580043926171490287351380,186037958942151487739529,273285725848232094417223⟩,
  ⟨799659126950259346690851,-985982579635283592769150,286746946746714484645530,-576565571586952394693374,135759499325386366052974,280785977623154732603562⟩,
  ⟨761199282113572571704690,-1042950192717605249973785,203492620402368442070437,-569964525569029899757555,86989766345758951245621,286391467862714720064119⟩,
  ⟨722987897068064593389493,-1089982952200507000536475,109080543680563548987733,-560377925198309582226459,40375971141121118215984,289862350134982326003856⟩,
  ⟨684879103895893098392858,-1125758366612575254857271,5824102583319461823705,-548054757553785094601149,-3503733348407843206873,291023091987106291261377⟩,
  ⟨637747008822189454552998,-1132417569175019057718378,-54699210536774527194913,-529667548459676721318172,-32526908179173025523326,287888838495800739847413⟩,
  ⟨591537583542555254645543,-1130718625000383954971406,-115941957574177649944060,-510406193239510715855959,-58492267725542537403884,283341253709285337250763⟩,
  ⟨546299687648300179553380,-1121031838252179855099954,-176135782641660257369168,-490601342665758319908205,-81371769510148562700005,277499771672162792711635⟩,
  ⟨502079988983407651599167,-1103958360838462586341620,-233715507482973390900820,-470567049798274353841850,-101222269915190309787448,270517136222081388735153⟩,
  ⟨467387266482488118076955,-1096887945414676321329130,-334975457506435823630133,-454216024371300722673348,-129588894225762429398167,264413159780456426613194⟩,
  ⟨432193676172459242876426,-1080358573004142452403237,-433667426279505246494623,-437224017415616938284305,-154904300338830774434335,256604916142468477317103⟩,
  ⟨396441703936752626563508,-1055383073000282730570624,-528159289911051739439589,-419966905900432302992780,-177273658923361776125080,247310920320432935479160⟩,
  xCkpt_244
]
def xsBlock12 : List V6 := [
  xCkpt_244,
  ⟨323449789094096266299286,-985583744765143856357877,-701059563282610074115695,-386093461355801053066920,-214348999107933987962127,225329978271883061153925⟩,
  ⟨286174765702345063292824,-943349811999011426723706,-777903714630423525931223,-369991409729659774023267,-229607730780656041588218,213137223639004043822795⟩,
  ⟨248320990980501513451188,-897803841191001091224559,-847295667242762773786106,-354673659944771996863376,-242992772090161995969048,200448212136552666704329⟩,
  ⟨209930053309681297617506,-850179915002291524149462,-909122271050193871065767,-340278895530798056785467,-254845057428381603916207,187485630912796091403505⟩,
  ⟨166958277840621006606623,-792834050183812955463294,-939174499695175735591577,-324951914032798243335057,-259590897243736476123555,173476563360915414682742⟩,
  ⟨124871145464292721448515,-736850429295480018374801,-961199124533653372635305,-311006509453211066808346,-263519806787363738404676,159964495734697342605757⟩,
  ⟨83698371746728612906976,-682790382836659944039664,-975892352355171398718227,-298363484897993187824752,-266900425795289521442675,147031946875381339116782⟩,
  ⟨43455116466333290197181,-631042454893045410797876,-983949554092699455448230,-286929836711290753600455,-269951640187587713084163,134729744356031609732382⟩,
  ⟨7086185477997162585992,-588273952728876880454813,-1003438522480742875461701,-278046267568520350005560,-277133420323413177148280,123803377727667312909096⟩,
  ⟨-29324492490690035635944,-547427226136497008354494,-1017968423517848689901969,-270007093494349225954724,-284316937841227747562536,113284007068079242972251⟩,
  ⟨-65785544648213107922412,-508689248409993524564326,-1027912272324500604686057,-262767864469466459608343,-291634765162551971536666,103189156242646364233102⟩,
  ⟨-102309236759393605506081,-472174253216295144208160,-1033610260156166343159754,-256283208097796919062497,-299195580929067897812731,93522994464328195862403⟩,
  ⟨-137791745499296185629290,-440429540105502742195744,-1041988157144190399241512,-251071173207921184301087,-308735932889245204281318,84560603848237306180115⟩,
  ⟨-173756408335024964404870,-410743351483204732675208,-1046770381931770812114560,-246484663947995455141276,-318703586513265709143129,75918514434855043060816⟩,
  ⟨-210220760002874984887451,-383136421101768521092260,-1048110880929124589174428,-242504398622447776660510,-329162765072105964001915,67583360278357107349940⟩,
  ⟨-247197146898484591553490,-357598252432114621305872,-1046125752055638636112350,-239115255184248339189123,-340161348392085158443974,59536314454922188090701⟩,
  ⟨-285013589407943599469343,-333355393260139548034489,-1038965506574932467170127,-236140249656778281292779,-351245205474892734651234,51670865523358506670860⟩,
  ⟨-323217838025702289772193,-311137585140214951890315,-1028590423164608929455861,-233750055665479788328070,-362898356943962987753751,44067989926935207964295⟩,
  ⟨-361785157829016912046972,-290856188767028689746420,-1015026061238109424184828,-231941783934119432706925,-375112737470686283981297,36698008792287624393477⟩,
  xCkpt_264
]
def xsBlock13 : List V6 := [
  xCkpt_264,
  ⟨-439572475827755263065689,-256246553269002003087882,-979753638907329253814125,-230220595933220427816825,-401477696613299319617501,22598356860023291358937⟩,
  ⟨-478739652636888733117485,-241645829180452714414133,-957957578480429187792673,-230330044659085999726572,-415538579107450331104058,15790048638556447208478⟩,
  ⟨-518064108062252600497128,-228471794636217888547494,-932799064568259718948781,-231071622059825506098646,-429965058743012364915483,9075717075255662933756⟩,
  ⟨-557406124224062386308191,-216575883393251782647144,-904189743790059866640048,-232474645667624597020006,-444655381669878944649553,2426485918298842367597⟩,
  ⟨-597263220942218345495136,-204210881671021511634467,-868029251948619120962933,-234213143974476322331477,-458448451274496890775501,-4364682605823159054203⟩,
  ⟨-636487137002771857479439,-192812294090078780881048,-828294950387331365054596,-236681803820312309522750,-472161723649971191339866,-11102534052478617219751⟩,
  ⟨-674836286935326817237810,-182154361540477965794451,-784964362445250667648450,-239908803607435591994813,-485611160195129173512515,-17813469927288782907146⟩,
  ⟨-712040026229026757868810,-171993154823802254952142,-738046214261800059010565,-243921609729036266268800,-498591550056720821805855,-24521643578181264574470⟩,
  ⟨-747122742578591027153699,-163699310617559982699989,-691663986389309757646088,-249115656093848056847546,-511944997329549271830709,-31064198377460439399806⟩,
  ⟨-780729986945004437021650,-155360966493798737558592,-641767707889503069681900,-255150404203989851182504,-524455135926030650057612,-37685001882865083122490⟩,
  ⟨-812532002549058042004569,-146699953573513207102886,-588480574722813871514871,-262049108885215625605152,-535878024102266533360785,-44400142498415436917228⟩,
  ⟨-842190295284638251549349,-137418828818174288515148,-531995953610319731119906,-269826002862885380969695,-545959220562890179893202,-51223649282506876093577⟩,
  ⟨-869234873399216210468571,-127526209166631404132645,-473375996248468831641991,-278556868653421751175544,-554648890480399165222474,-58131127703589354398194⟩,
  ⟨-893526818594676061914053,-116382209772244680847024,-412164099937377916698522,-288161357780904300996595,-561500373736204706512503,-65175893038714554971928⟩,
  ⟨-914763594288512079259311,-103657225054463447779276,-348794547987359117304877,-298614605651664961640411,-566265458514450571150594,-72365752384872817238787⟩,
  ⟨-932678357317692379894473,-89020995103009434389907,-283789009583153536736940,-309873978967920037545835,-568711655214524149999174,-79706604535818656542302⟩,
  ⟨-947688535011204752050467,-70594370804025195191372,-214011296121631255630875,-321526336664759057634327,-567627837015172752762863,-87377790656136437866168⟩,
  ⟨-958762450822805302610604,-49538505211287634781416,-144018980514736051807325,-333813275561957234527541,-563730204059382195922576,-95178297896951619192019⟩,
  ⟨-965826069090440894840593,-25560525424374607534025,-74605780064989667219260,-346620396803571955113414,-556880790300682655933346,-103109612974336972415621⟩,
  xCkpt_284
]
def xsBlock14 : List V6 := [
  xCkpt_284,
  ⟨-967508483925408717774823,30866092881301462268604,56128905272915266741018,-373521372957337363393068,-534804952411412580174565,-119217880584237828721757⟩,
  ⟨-962531680571877923103826,63540259314967665019544,115803698437978539132183,-387324883706455823528289,-519634254970738211062178,-127400119429827970960902⟩,
  ⟨-954167188708259863584870,99672844896178126446751,171550051752528552664652,-401052366768760993781845,-501528739599488617355559,-135705153564347265655654⟩,
  ⟨-942686514126609211766362,139247741721540331930595,222528191932631290779083,-414521374662068129975453,-480585891677524682169612,-144114812521607443578809⟩,
  ⟨-930545771338031821962719,187282618900295920927703,279721154973950071947336,-426392146968431082402890,-453751706930813230928887,-153189143264030848506512⟩,
  ⟨-915483966078012959156022,239094126572474178071070,329981991504729807703623,-437458062427462196388474,-424054172472179299977232,-162283049129735859768843⟩,
  ⟨-897974711392114290959356,294419438307391310533531,372478272987153035036679,-447479020864269890495421,-391747080797511473243318,-171364308958764532672628⟩,
  ⟨-878497161813462436169224,352881436890251578885570,406463078208941510453035,-456218378151937996611783,-357122271366693979542198,-180389076125073128175637⟩,
  ⟨-855190350802768060127520,408559281073398280149291,419059049122234376994382,-464668929766189137971113,-323823285238200105657646,-188667350289589105775441⟩,
  ⟨-831111625303209600372439,465448003097189226982818,422707326639417990224666,-471607810162659208141635,-289213758531485464298303,-196740588514751211293761⟩,
  ⟨-806545313468294563312901,522825936033061455228075,417150242350930419257590,-476881210484025598927103,-253616273772598686475211,-204508807616112716645201⟩,
  ⟨-781724955098855192975456,579886266436688357177708,402265554093547506820962,-480355961294334717758455,-217367972807716300411867,-211858560309937811859109⟩,
  ⟨-764230975146806786092825,652632475354844590693403,415507667841222985955094,-478101944507471217660640,-170680056295863596627901,-220668814936871565012848⟩,
  ⟨-746360471290149385048414,726120801930646068025675,416983506049762334070573,-473067206718545616761068,-123166597500768578138015,-228978514409447678668798⟩,
  ⟨-728463625621035402670975,799283547952992471286555,406551160347921581448685,-465072187223232659657628,-75359752743861424158688,-236682411031438366973086⟩,
  ⟨-710797859408672322245716,870963672369736979388661,384280100766554331015774,-453990551289920930252358,-27808950689839078176800,-243664013521891313245611⟩,
  ⟨-685869220620274136270531,923107442837938613610496,313720386833496777512413,-443620049703889681064612,8978853500082454488826,-247737978136160704107523⟩,
  ⟨-661204215993036828436338,968287240871222863058683,235278128396103142154169,-431063632545989715206144,43676596639312940919367,-250518278083314253851757⟩,
  ⟨-636636049860157800495473,1005627934673465557655803,150280108684511512450169,-416534721556744171433728,75942187576940872418902,-251886296402296888436080⟩,
  xCkpt_304
]
def xsBlock15 : List V6 := [
  xCkpt_304,
  ⟨-586966497595979403741974,1054105188160240728980793,-33972428524993271074912,-382753207468028047107680,131919437029340706593712,-250064467135862510470342⟩,
  ⟨-561561597705947116210985,1064678920000652695057774,-129900981176934279977391,-364178906933661996986190,155272472094883516634885,-246841282125023082626138⟩,
  ⟨-535675353634119733711178,1066377422899661987242992,-225928676514918722309468,-344941333585549137875822,175505191265059859804520,-242149659919453592801266⟩,
  ⟨-509245228665960006045881,1059657034544587344721793,-320524671233795328323803,-325399962886877993272574,192660126987451893920824,-236092011587040357342717⟩,
  ⟨-482298083595975745392393,1045312176886641216904389,-412092767548719649729730,-305870964297816161663557,206921041987817335924555,-228820216104598852873157⟩,
  ⟨-454802778119759316826519,1024128050568944596869754,-499724701116251304613467,-286680288620134111205086,218421353560831664863783,-220489115532788615105560⟩,
  ⟨-426806050128909150359914,997100841404540832871681,-582503804529871934564293,-268091996546189403162141,227407548259002651352559,-211280850799969672312392⟩,
  ⟨-398377705414043962445453,965291622239580616694980,-659759605097544183911498,-250320957384010298214391,234165094457351789778900,-201383649252424709278804⟩,
  ⟨-369598806399750053080860,929765065287011718971487,-731073233669896736693946,-233532289525966799502842,238998651740171608526316,-190981681130778563771242⟩,
  ⟨-340561650995657215499234,891560490135187403294804,-796213299531935416704524,-217838936001169632451430,242227993557278971769366,-180249583763940601015752⟩,
  ⟨-311353630309653737679289,851639386961426745765285,-855148477298944281579677,-203309684564527004134117,244164777683046486319885,-169344705305792760589425⟩,
  ⟨-282053935157225077748503,810866540439286733499999,-907997615957595618931881,-189974135030235775260323,245106320472244072953336,-158404172355321013158217⟩,
  ⟨-253003273767449731031132,770566376285424306606535,-953657247658181042143427,-177695609191955967358103,245671453383931585785301,-147614238180180477492850⟩,
  ⟨-223977226073323302291473,730843394529034021727762,-993838131664955955086629,-166560317267346495306599,245766777290074349833166,-137000508403465787475946⟩,
  ⟨-195007321301587268690994,692211843353209197448327,-1028896938378446880831044,-156524997423548171432635,245612543642161068814812,-126632668817279230929879⟩,
  ⟨-166108692831896465455606,655083690740685659436293,-1059213971696062211858237,-147534492408073515195659,245402177821503475913345,-116561324737590168866475⟩,
  ⟨-137028353396436583884599,619259980188059105000468,-1086419867276912232805000,-139648725943574361603171,244987999213478757756343,-106755592390431915305606⟩,
  ⟨-108007242990079150195016,585483690205877132050090,-1109600561600422627913334,-132695087953528938863170,244834541503700491103626,-97297939109975702834677⟩,
  ⟨-79018038378386077407668,553936082170171690232880,-1129113323646333224958369,-126607273867724721728240,245066335541775443340948,-88196540836198718585624⟩,
  xCkpt_324
]
def xsBlock16 : List V6 := [
  xCkpt_324,
  ⟨-20977070126600950724695,497992856780704594244605,-1158364312425891613253310,-116777063262949481191978,247101227249533560520600,-71047557219986403072734⟩,
  ⟨8182302577698296863854,473713496269572562982074,-1168651331092877322835706,-112924493868059801676810,249066321141809383603450,-62972044612851692450737⟩,
  ⟨37521151195721914172320,451913057188389449152686,-1176362323321270665025102,-109720158350256691944963,251745384866363799239025,-55200171415677815988444⟩,
  ⟨67108678508049030317063,432580312260443828860584,-1181673189979526199468056,-107127805583632887301658,255189375238388054616437,-47705588183646154241979⟩,
  ⟨97035301513552309795583,415651424506400203625587,-1184811392744044402551446,-105128109586443565309154,259417611310155254851759,-40454554194672896222612⟩,
  ⟨127356299195186700844784,401124235642624734198387,-1185783184294291356656569,-103693860601337486011165,264487100890230210132125,-33420487664159408090981⟩,
  ⟨158145151822574483767693,388951372881504551254013,-1184649732793981099392392,-102814613841301593828777,270424087238617984637841,-26570866462019364727811⟩,
  ⟨189473264767571293376111,379079021240348210747118,-1181435816938784979063991,-102488897386653705442905,277247569475796104177793,-19872379473761880378382⟩,
  ⟨221412297769115028628860,371439766963882523567622,-1176151995149903000179090,-102726252471389985155983,284964020140982855818808,-13290330521955252411067⟩,
  ⟨254019451413163496961455,365978263605298146073490,-1168732249183576306481899,-103541534049590622005462,293582666404731985963017,-6792178231218353267067⟩,
  ⟨287347913763333608413164,362625147963772492115751,-1159098678156543451208416,-104960658210509072507381,303098576093369245362755,-344672868686490335271⟩,
  ⟨321440079877800496987454,361304273560404081677981,-1147141368851394805503894,-107018769613212538303357,313496794086693948378791,6084770193645597772484⟩,
  ⟨356268112581815208189849,362040640802635886518642,-1132439062625490928019378,-109734639896292402658390,324818784368198415978783,12513860898779827408974⟩,
  ⟨391899082357720657424401,364622186851826173065940,-1115103280440904536278945,-113186816624429190969714,336951427276744702185953,18987037896708913564727⟩,
  ⟨428323717291707125522061,368936008794452916349089,-1094937662419229802713333,-117437594195715927297373,349837618742495502124894,25532867192950178050664⟩,
  ⟨465508922712710716268128,374849497204331962685717,-1071722772132053976972062,-122557399348691351786652,363401240919258482539055,32177900386129284845782⟩,
  ⟨503542744863272683769593,381922951365093846004776,-1045948440951510292025114,-128689382378220248568617,377369090192145001798356,38982471879574675782859⟩,
  ⟨542193896656386075053107,390269096956555733109173,-1016638771475438606896138,-135851666649406801157550,391806859272887566056296,45931761488302934191302⟩,
  ⟨581339486317482425808884,399666507527566110855967,-983537409949913643084123,-144131913688845771221064,406563830197715444450216,53044220845895136226321⟩,
  xCkpt_344
]
def xsBlock17 : List V6 := [
  xCkpt_344,
  ⟨660365112909661909229401,420633067045828714068368,-904653799444483316467067,-164375970465361916395664,436344829045921255356919,67796660793435469551675⟩,
  ⟨699793086766643374094654,431518396053026284532476,-858422701299970293112630,-176511745738200072983763,450891589384447372104157,75450990938693452156975⟩,
  ⟨738814807362998223536783,442086729765982495528570,-807536582866799681556717,-190100014175131087337700,464806339186372609025174,83296115812355667608255⟩,
  ⟨777103203678401720878652,451858472526976608099766,-751899560861938877341190,-205197885254581387606752,477760745021927037718840,91324590225868537436608⟩,
  ⟨814310706437491199193082,460271424388353107212190,-691567799922721875649002,-221845966947293303667798,489376719680113594119009,99525753359456706267491⟩,
  ⟨850037574045486842048146,466762561643003807660710,-626574385272609548548085,-240043982906993812517114,499279733821036661547055,107875787069333253650606⟩,
  ⟨883881304489306437341081,470697133008834474843237,-557145405865720955169103,-259761488785903002714310,507056792891161187212097,116347541834895915677510⟩,
  ⟨915438589791729418878670,471409052059269220934763,-483653790256422311275411,-280925165460490835992666,512284040190262382713905,124907722126180336922832⟩,
  ⟨944341404275091621001377,468185296607484793599870,-406723337083052643893992,-303420694745834955573681,514518956806657607534299,133522149321383850309416⟩,
  ⟨970221454263238334395588,460393408672979090096437,-326970638808445555015810,-327064827604076629132023,513381302512073696305656,142143412612029901069653⟩,
  ⟨992780762900614144440407,447400244362863199303585,-245270460836352306326554,-351627289326354414552252,508502792635347288100921,150725215055384806111730⟩,
  ⟨1011793199356916474223818,428638219573492854006711,-162660289613690397833587,-376822901912793399191220,499567899251190960223985,159219381598235957089223⟩,
  ⟨1027143382488816596650674,403593730988049710652261,-80434578069963924063703,-402324290645859869320001,486304528232264015670411,167582804939244005407351⟩,
  ⟨1038768997295290916364931,371966422019712381504835,214290764320687056838,-427738939476748448854200,468580396394844304791716,175761880733723885854676⟩,
  ⟨1046728719947220959514937,333560785455926126502769,77902128287878891754756,-452648442170810263787431,446331117309848714468187,183709593662632223970906⟩,
  ⟨1051178879473191627320392,288353549474603840366736,151202070593277320583583,-476609486428016973056803,419596871877852765800645,191380373588569084877182⟩,
  ⟨1052372441550610543372820,236492087565521460785217,218644286925085473239756,-499170598911623281910879,388515372030930118079784,198731951611154396333738⟩,
  ⟨1050614849079610147330556,178354026381243529346069,278893769765429867039014,-519874598402864510690240,353353340511108100608441,205717819288278530013552⟩,
  ⟨1046267150806875055392088,114494195330119645917633,330663849725359029146625,-538284932584062029902935,314468231593706363719235,212292408410771305565864⟩,
  xCkpt_364
]
def xsBlock18 : List V6 := [
  xCkpt_364,
  ⟨1031326677625220017005180,-27239539509280884247042,404316837748317763892941,-566642891060753701974000,227416416397967085279131,224009488452241878338518⟩,
  ⟨1021457006899875388191153,-103118000893220000665013,424429727219530700117576,-575920070826114291239908,180387779889188305753838,229040270738905916215988⟩,
  ⟨1010395014347034778575252,-180772319344398735412761,432582547709073752675456,-581585538470209449084024,131885228198049955598172,233434419310999122124393⟩,
  ⟨998361536130605468988249,-258896319852080811708001,428469881144134640424434,-583473650897527112329115,82609125436982111859264,237120618951062698905729⟩,
  ⟨985427591030360797552290,-335994074425760813986539,412405995051715927178512,-581475152347021756000726,33366472572912353189853,240007207315448156876564⟩,
  ⟨971717470076385847728047,-410824540894925580915664,384301052662058857504493,-575631751642359457480992,-15201340944463149230664,242035462474826984259399⟩,
  ⟨957207282421991146077172,-482028846511409374497655,344676545867144254962539,-566043791284882911781521,-62379426580010970583727,243130844432211769203079⟩,
  ⟨941803866891445527979000,-548325204228659535373090,294328192456165986462142,-552904502019765801737679,-107487595156914244792921,243225949828808569929131⟩,
  ⟨924932531930906100893451,-607718178419329492086927,236662218008459735190390,-536317419598291644642767,-149349692339351538530088,242165820944874878090291⟩,
  ⟨906910866552817959379398,-660224668481802978807076,170745701740835651804078,-516873569228019550089248,-188012895860469153397313,240044094232153776517490⟩,
  ⟨887573726717675455932474,-705104662849809090215856,98010509841129940004024,-494997387187889651882274,-223038469965394740151283,236850068751624668287109⟩,
  ⟨866769516973348895175577,-741860522528287119857990,20006169836864837810383,-471161565811366473278020,-254097708308335022358283,232597368950489530125378⟩,
  ⟨844729302408890081626354,-770969820377472748577179,-63674978092172703535807,-446019651057678254952345,-281452241817865057489400,227407770060325735096799⟩,
  ⟨820946095496778223277449,-791603886772684389030224,-149542426873894829831136,-419887549833336236704032,-304507211559213618265859,221232331866108327021660⟩,
  ⟨795395739099472155808484,-804016903921934617552964,-236040054631005796985513,-393269415268552445851938,-323286627631518790214829,214157010665392572443638⟩,
  ⟨768116556497648759938779,-808685280300643197997459,-321734127690667744083117,-366638261490215335218918,-337926448054837816358529,206287543510621707648812⟩,
  ⟨738036654245844629451454,-803779948996069643480651,-398412579997620334591828,-339888297507268335112366,-347032507273278616282995,197463306731847517690257⟩,
  ⟨706837043682341368152148,-792993462032084105487693,-471582529878815423526938,-314043033377455814139676,-352664222734543043977992,188203689489164916862227⟩,
  ⟨674717505447010065518849,-777197946785375148157050,-540499743905871010217110,-289368932920979927460540,-355200067766753084868286,178635644676914689419337⟩,
  xCkpt_384
]
def xsBlock19 : List V6 := [
  xCkpt_384,
  ⟨609450063095868048560502,-735972419931496440219653,-668748199412408790493749,-244665304378732352030292,-353801670369807501485113,159256251992986980786345⟩,
  ⟨576467803763023418910258,-711978708695961073433804,-727813623784713465541446,-224770087378838190236305,-350593680385764827838153,149577807995400712512385⟩,
  ⟨543160469223699989820492,-686078756259545990727789,-781742403627549761180296,-206429773122699908993218,-345796201442293332986488,139934522393797719872040⟩,
  ⟨509723689071854203597171,-658977187919759283242594,-830574644559984372801566,-189652181732827361464216,-339763319344700913601112,130402428114790160251321⟩,
  ⟨476236190323186985612945,-631086757248132257979210,-873878050120910264432685,-174364758586492390099805,-332683352045979401358125,121019714237333586524185⟩,
  ⟨442975102413574069830157,-603180468572273714075784,-912416041059315938857660,-160567644989320133476413,-324989898794869923566976,111866302018248046991529⟩,
  ⟨410063387317969105271693,-575710116890584888555965,-946458894173138105156431,-148186984147851754215614,-316937315869968092419404,102976939324509416967563⟩,
  ⟨377597644088893568649963,-549048323111659218705507,-976306952384588362525047,-137136903524037362018258,-308744928449588578013275,94374762368134917230916⟩,
  ⟨345230883756452015397800,-522571385694150935846384,-999803784567130005114608,-127121217853152896966993,-300007231002775420472479,85967996545676956770956⟩,
  ⟨313560091192072861878559,-497522792137807566069357,-1019664538957745349122578,-118272859455553839237734,-291498845139617975947491,77897064383149293972777⟩,
  ⟨282607098322154511567614,-474067671421779801883482,-1036218307673843046211886,-110491108218382289163095,-283343055577173756565760,70156403246398254353159⟩,
  ⟨252375421948880414029838,-452323958268085420612108,-1049774806580627750647786,-103680161063085590333432,-275638228273905683461360,62734743689727282827345⟩,
  ⟨176701931681939281480224,-331122235525642369916938,-794919422061531980827794,-75225221841029328981466,-204075901993620977398612,43999449943190970562492⟩,
  ⟨111863538357018119997885,-217088621921508185188134,-533252173718878967160053,-49043072308317728881321,-134850184091871077644577,27908736125868240776327⟩,
  ⟨54160720587910156356517,-107488807874734968876972,-267558907765890972322009,-24208610922285295740763,-67078345201028365629983,13532672414394546841981⟩,
  xCkpt_400
]

def wEarly0 : M6 := ⟨⟨24595668650288366832339182,-216956484560648771184503618,204212962040579896438228770,30499664008276562303312258,19861673071547502829933171,42247768885731102862533038⟩,⟨-53721649998916501187015560,-69208513050802635162358330,79772469516039209425814557,25765433152453069276820814,36451715634583763723052535,10465564144082582526014293⟩,⟨-45505460203739354309627944,145877010906816384579565025,-129122823854830422197397553,-12838709690940929860063084,924813205573922043539242,-29841742374410353649213163⟩,⟨-106312630802400330970612089,342346063728464741576163974,-304366180540660009019320464,-29865654154444897428986881,1497993949174430894864709,-69920445126829299962621001⟩,⟨40997762205872739645999407,348995051412200775151962326,-349333624615588729470719084,-69955628300799952759993186,-71631044811411262632443240,-63961479563235666353949197⟩,⟨270841524149960479616903151,-571192098509839254490478415,489201170278491409774394902,27316085476415822540296692,-48809505203121304294456195,121376811029713843993580968⟩⟩
def wEarly1 : M6 := ⟨⟨25791039077126335078395882,-212278194146888693413838126,199358371814808176625533251,29394452085048503758088778,18582460774982088566489418,41422556962387604363958880⟩,⟨-52092642389806827443719872,-73032430927723029414964717,83099440974638100796109534,25996077587733090334204050,36216369336329165622065803,11268875802932646094843440⟩,⟨-44164921290150953100354556,141226604039942862247022186,-124932192260765605621535434,-12395223968746140605271020,952760732223044771050270,-28896384416472729540611415⟩,⟨-104680155953429879487054628,338224628567646988063882110,-300773543051155768933244751,-29585256717542730630463158,1301637562339687460694938,-69060073339171321174687488⟩,⟨42800395847855542837971699,337309669651756976533785250,-338442293434354428666628010,-68438559365920413382168672,-70793215798307182258768930,-61662980127329441694463822⟩,⟨261319382664146416175829956,-587520669623202260453175859,507258923885505460532294571,32585038435737919738430368,-41761269123156493740528363,124002168559374138251153064⟩⟩
def wEarly2 : M6 := ⟨⟨27745280418635593737054657,-204967519463792610080879666,191749203490505070766057942,27644941995435548598161797,16540895325546702063728736,40137308021050659176736148⟩,⟨-49588302838020149303439388,-79435647026629423401415420,88723446061017131688098803,26440378114655463071838508,35931601074702201326959850,12603098476336493414522825⟩,⟨-42001228896923097029248331,133727013457451579446941561,-118175277358724851138260119,-11680425135318744091886088,996760963966668362283090,-27371706965005711602849158⟩,⟨-102027651088466245371683446,331248605201356069563681585,-294667766005303917759491446,-29081758092274390419131327,1023148997219358205920612,-67609151261039804469468786⟩,⟨45834208122850279899332375,318728300685162995683533247,-321166359879608395146545062,-66069800781369177176249989,-69543211752336861424448768,-57999783202265249472443350⟩,⟨246415317054889645368877429,-614817610765214072911919293,537207625664634115940330805,41130243076426134133309522,-30474933937369044176399836,128440739175409268942907315⟩⟩
def wEarly3 : M6 := ⟨⟨40498342147134505634096864,-165986919327219758918901120,150555996121934920467497411,17709413145831152464677887,4504753063395237563774733,33400335428591777230211121⟩,⟨-36872237630337184117379827,-126414299117814550102452928,131307316815573431444923433,31170837860048361414933512,36607308875269610765137615,22115579101304511593291638⟩,⟨-29863948648793448713591973,91120622763058152061389964,-79779509952126755506002320,-7576465611303972947655519,1316689471988919330021111,-18716184118237634064489161⟩,⟨-85280549245610657973546457,277406876242446547446274102,-246672868523297896312555434,-24226843358529623065965548,694038724603060718633847,-56592664086356384999788108⟩,⟨67491987588163175778081394,211458830124465918051691544,-222513678952171746717201141,-53470901594214557989753133,-64368802737597089962846584,-36646594143646698813948963⟩,⟨164601979128956409625439409,-808441475167847811775349069,744043084636095280202131961,95548976037715559838023944,37886320474885617464243497,161095098523963617732891923⟩⟩
def wEarly4 : M6 := ⟨⟨89037183890020298431536682,-47766272892182623128304413,22823466623242786129588443,-14995391482189428255816307,-36883363695784805824541816,13462881264242517181941079⟩,⟨-7462612261814511711624127,-216428235445429915250832188,212043227549995342478707219,38963058730424811211047415,35449807906904976621840985,40586208925797284523082462⟩,⟨-15122539653360592704243196,84097526737828817438997463,-77188779148751018176200711,-10150027486793047157610570,-5017775491669405450002575,-16636389401495803586673161⟩,⟨89228828161135752159578733,-500896895981239215428691575,462852441240927106015410170,63417217381532222179406619,29019545035525375537866509,99341801304662473208889877⟩,⟨87805655405045717438410103,-138153410111046565988304710,111953716431778851043138191,564356165914540631174900,-22713169591774743380644225,30445080382277364251682594⟩,⟨-115018782701928129995915964,-1590350541740819121163649283,1567266608036616991889297435,302381077322897723088326122,288960354482043778471165107,295481622132053209376531928⟩⟩
def wEarly5 : M6 := ⟨⟨79582840797075721566754845,-11550683888020769230992669,-9862307521047513434703241,-18654678521236552281480956,-37580062419169720831379971,6149491044317345538558862⟩,⟨-12586816700086681023612102,133711604739174401255413008,-126552392773860731217239952,-19394403665286809133413539,-13564134737322796202004431,-25897632354003308604301668⟩,⟨-8907951436754196743904748,53252154996189929419237992,-48397183183661863330718913,-6563279256827028245267301,-3428373324207882953699045,-10515090419908545580906402⟩,⟨49322814746219458408066422,-268444464394366484496311164,247692031988178315939432162,34008683508023399768080905,14551547327735897058394896,53370417812747427148846386⟩,⟨-123974551187890114384096907,78914271012235422682767466,-46046038655483307610707121,18640565297100792170623390,49292235398668675881603231,-21048020584375307727435807⟩,⟨-56073761399171896512852674,-899632530616857203479966230,884211863826626498857990265,168484466552847560898491364,159181874275883205877928943,167566340349133676502680650⟩⟩
def wEarly6 : M6 := ⟨⟨19678994649068548263752515,124538585517748835738440,-5327391878811884426411337,-5102613912543759234704539,-9719178140595549216555961,955629415479875873899922⟩,⟨-4487205772152325726241491,30179662779767318883522015,-28108016667412767459168509,-3920288593554312922129009,-2256140696115027369991309,-5921198281699333686726697⟩,⟨245060990205469218389590,4730563255937645140645352,-2986028355592519241148847,-721271163288367801888798,-682700322600605701035629,-907454882372321340038737⟩,⟨1625611122121678472268122,-11039620986611056613020803,10284667991432759508239026,2515249409160232886576374,179242466350019591830374,2311082531614607660306662⟩,⟨-35412132629585054329525758,15868143969272625577660522,-6695729460681440216660247,6456702747095393702032536,15105440413761471626725732,-4754218878084816145508236⟩,⟨-4069879604529625280315654,-149385850746372150439714490,145543675730086899353443557,26561505366201857205712429,23902660004616330252720202,28092798467223198096075717⟩⟩
def wEarly7 : M6 := ⟨⟨3949347746727994907176263,362989798129359618396339,-1358589174495903268335845,-1029270424407264299707835,-1916591620018018342342889,118025508474494293473026⟩,⟨-1045689090388342909548227,4394986661142142665475723,-3857514045641037990265770,-428900889012422577006533,-108170380936614537284383,-857671778670594077039612⟩,⟨379234867348304435624941,1700829400686639082494407,-57972554610758912398644,-250353906424125182036795,-310494884460922262008484,-327995645349170566029534⟩,⟨-281597727022256649666554,-743311206918622626432214,788095051877595299819415,1266954689396152169739776,-385352393588296916489073,266342667317259933159950⟩,⟨-6893588462962848744788508,1660488251505634486961101,78824700133971106710291,1538616183425925210133855,3330462381821605585002437,-663772960031931738414137⟩,⟨227001216577856832510023,-21243893809604927534627533,20500486625749941765503904,3573757732901207687566561,3022410335467640803344337,4163825642731102352659858⟩⟩
def wEarly8 : M6 := I6

def wLate8 : M6 := ⟨⟨-20996678679348898706930448,4067817501017978156978592,-9009874039966855019375767,529668462837559473753065,3527585321681784402922148,-2337625517137796271035246⟩,⟨21239500500846326600531728,144447172150984011028027,10944777791503413183147917,1609066439304601963303438,-5056758553843558953218309,-380310417648935478536073⟩,⟨-13241496123422608809821970,3114550889976465042528522,-5984073234232657457346012,415405126341509421982582,2141632805538262660522847,-1643671138928799134515486⟩,⟨45942807268129348380409307,-6619106209430587901208973,20789521331659240159513283,-837495234113423943320711,-8391957988271114529291289,3704223428595811451597255⟩,⟨40304944053787365585139787,-5703467008469689781686922,17615133100719043469924141,1280753871154063372108808,-7370817864618759991659779,2927622323392979425103815⟩,⟨71323416776546190966954102,2060571651461759564087963,39251528573095407209512155,6435735533738820518487612,-18033122806424614806413645,-2967481651441394850603117⟩⟩
def wLate9 : M6 := ⟨⟨-4945619694969944198044963,1360779985988165407827607,-2417809772751032395162099,380361177939954528549306,869238987980372851249588,-796526431116989835560597⟩,⟨12056762810125236490419267,1423195660141156972224051,6728298817606256358722357,1607545666734412329882038,-3369434963902620341748327,-1079789468642296776946067⟩,⟨1541606133577946943078756,-1011958720659503200645990,1103524136838971425194855,-188772518557410584805113,-220005046909127800457237,427498171574206113012421⟩,⟨11463958109515166438763467,-4305071950455466198976739,2552879138697406121418553,-208878576287902757310001,-742947005471687291569871,2576101090598928004763210⟩,⟨-95503721524740977517305,1199110087439857384285937,742726411729382307263223,1567192040985705309179286,-633465097213624337864073,-941380346169452489675430⟩,⟨78389315213278490164925879,-467490450606478085501024,42620134550109866328405187,5711281472337611913713100,-18923127515411885670663029,-1431355514815543984041387⟩⟩
def wLate10 : M6 := ⟨⟨4154404568953170809892747,-104718092925111833121800,198902593564373129636146,19129773268493304652056,-133098276941501536673968,116627706974743625201373⟩,⟨760120683257252888239461,319294851695753773346425,579872513365590320761202,610998866707895261760421,-487794934314287892415236,-292972723719750887120923⟩,⟨2117817515158244025563143,-1144428523194020349477703,1564556690391254418052710,-179482937379883774382725,-351100428259480556373627,479111001934073738799644⟩,⟨6865735681850937421978933,-3689242266699630699397798,405716789793106322620719,-117260261308175058482919,190099374138048395430564,2255515211408682016997855⟩,⟨-14141436281022193094149339,2667658106381599162560127,-3979893561578868741251362,831769524277703461391855,1186172792659184553427828,-1530015888315043756072777⟩,⟨15285778318113470539875974,-1692799722537564548875308,8125580380024430710918272,-203968292296191109965921,-2850652506744639771403619,1076378282456830252048581⟩⟩
def wLate11 : M6 := ⟨⟨9992417309028253875634585,-777699489144199128733334,1469827608817208387967919,-172055453415745759550727,-653942696025184701462617,603836683502778099338844⟩,⟨-44547292387501836800493,-902655629705592484001859,153803380853052468395849,230718470323954433290940,-36075679124635716796869,492804001468042814500466⟩,⟨-1899282257445403782859631,460321248838619182945826,-1010255860266053419641577,572895199766671521784999,141518613016793835136999,-340997668349977863197166⟩,⟨20305908071610077697943680,-7328916932843880911264833,4888519889260082488886203,-2428040275357317182950964,-284767853353943796978566,4914367911482428837950643⟩,⟨-18700349138514508451119986,3329381739755528234465564,-5628723073107568784100444,545390576589212375350337,1752469960824656892461546,-1786602974567798287897332⟩,⟨6642302348379997191470286,-8631913672248891129105731,1604957553299708541295165,-3629827897701934620525359,1924271864339530767338832,6664505065347994953111344⟩⟩
def wLate12 : M6 := ⟨⟨4486133488897871136356782,-482321415953590854590288,937404613476443716555209,-248220384798937389392340,-359358764799238145722506,411506972681766301891573⟩,⟨3138865918419857323710747,-2980849662371762177088598,1778523213589897230569305,-1184555262852787044813777,212816586695062636682073,1996001589366867146454231⟩,⟨742971915832774024067210,-761277892285366382783435,918599242736978971751197,75513662603358116161344,-242832518179151687117277,276398741667681392397067⟩,⟨14406215862258747344623575,-5847977061875475349772185,3570570377159326189103801,-994793042404233400609319,-315173894962537326253349,3686291988021360540342543⟩,⟨8735257429338188133879311,-1129950115131346802385393,2353534282784166644764541,-1229749251749088097459443,-376982475157286581263219,775975575330083357859667⟩,⟨3195363372318795622759147,-11294121637864356829559636,-1323540528381656814456360,-3914554491725628402750166,3381837238151873819109373,8490887644716301005538903⟩⟩
def wLate13 : M6 := ⟨⟨-1332473590557291751723547,-377672197463541739734550,588950634466945396925485,-230683760849718215471106,-151416647771796625770756,334338585338287222142298⟩,⟨913042380390037387002858,-570005422131498333318834,519791928729219892448976,-550044480049704589083291,130689987985102899422775,533449510058294061226160⟩,⟨1203980154170440392883187,-970799246099296133955066,1591377321403634927906608,-165431557666060763032887,-283003926614548494598422,376709448189392838501325⟩,⟨5693176389310837518248099,-3101002476486259476658666,1399884240226140077932379,297093689251398111613162,-208559979843094710989635,1849383812855441876916705⟩,⟨11251836481058830207898046,-1355910868624307478456370,2795884022094416223688255,-497433595501224632313363,-589029981131128963750293,557059639298415865128954⟩,⟨2208881662306686410212880,-2617925433393466857072010,-260470130057469167377605,-782397561429349328147958,663790557127026533684753,1264450510480857219972279⟩⟩
def wLate14 : M6 := ⟨⟨-5886132271936076661930986,-334937307690708428110375,391303489131537655193529,-245723724120408459545550,-1448856498295419573285,309502317113094722565390⟩,⟨55367894327912121092944,404183361492571337228013,-32727706977195875165601,-399802536564527742915193,168005387892495236868928,-61215370716659407904827⟩,⟨-1017745589904552904263092,-38223841669690193685429,-298386656497115053214663,318762533068255118798347,30870261206565038956811,-127659542922853029640154⟩,⟨8388163112433204074931860,-3342513339398907626061635,2303868795571541575702863,-268699861070554871015191,-151162033075359404141282,2728721403901266430048605⟩,⟨12739093934009808373044226,-1239110807093494871855156,3020973683374041288664886,-75438635894941229253372,-641649981242262750660563,280359490440759900166223⟩,⟨4247225577398431555375606,2479571972533032078914505,-1941464440222632714956,479805736702821166827325,-519343361071816653750460,-4050561171409941236098038⟩⟩
def wLate15 : M6 := ⟨⟨-4305754393700122838909428,-192884222953232052719052,48044673487194021846008,18530339488894410858690,73626677677405173666687,98949338248121678750591⟩,⟨-425489170616661406252785,1951740846868771433635559,-1629672961195635082240103,338868450611250857622517,132305511524235350459887,-1797866529464327736966578⟩,⟨-83955255322178693188522,-365172062168321912834409,28516186724803834990565,286545697555568703637878,-101051481782849869492262,24749126747144917562262⟩,⟨8386018583898750483510589,-3485561815588574158885775,2484351728139923601664327,-46873390227571063715364,-108258482753035236287435,2926436562785567498284148⟩,⟨-2690425081474161846633640,-134004741743427375186985,-469126535580508060731761,806221314675758383123253,-161290002223166762795462,-221004841863718341629717⟩,⟨6989970190568606355758660,8064801028359610802170255,-238605449825506772584584,593637425384256106295298,-946510232289457530887116,-9350486631958587942334174⟩⟩
def wLate16 : M6 := ⟨⟨-1505891487738520862084894,-73404591680459735082620,-191862430688599930879559,78996558243727994478850,233241799431237458410371,13648349552022987238823⟩,⟨-34679727287659695211171,570951895716055872467780,-667560923423875661691044,260937625273723225854101,-22086547434476939187780,-795458595765739677482024⟩,⟨1048450074298850978499757,-709185566412799236493376,1602908789886828113750963,-133839738418151555190490,-216691935013815149074901,279602571610310547966271⟩,⟨1587708434649329347206582,-1585791635585034055200783,756032458825452679498441,917068970133835354372058,-180467533208108134293290,748456981992350026680486⟩,⟨-3968822621371218342727582,250922386053006873798033,-879015220175260876295807,318972151546888657238279,-268917585400747691350269,-168585806977534056732350⟩,⟨2070839337042402155122069,4218448695034782529448220,-579975460202866290651693,330564285227111501906337,-258948294853071452862206,-3581110265272163618911274⟩⟩
def wLate17 : M6 := ⟨⟨379318172330280465672618,-87707493913804906290821,-707799479883342745062373,231582161833019422478975,703162025873299703771985,-42521162802113309430844⟩,⟨46176320857648332138657,-620998541353224383852392,-182260934583738982025849,223828635469948425444573,-83227629798863221722679,-250908340234715431782889⟩,⟨372572408230651885122618,-386507914853710271922719,1182293957082355048669418,-17708069889287688283021,-93542037669173615744452,133478257471199059067477⟩,⟨1256727014181004604887688,-528533503952216331350262,364335541098396833520963,1006441718342515050303735,57413862049114303788874,494703586551459568270998⟩,⟨-3382625746664883990543535,427854904737497470535873,-879144952847890461341969,22000333979956945271699,-1025224174265494516724909,-139173676004052871764617⟩,⟨-457080064619525447722049,4701995309787461413700365,-1730939335263872358911192,487686020314595355297126,-1940109469744335245064,-341264761621777818022645⟩⟩
def wLate18 : M6 := ⟨⟨1533748518705857351700355,-116265293645661896417636,-1032995025442407764532171,264798467900024561703577,1019631831747775743001832,-48120115781846331670052⟩,⟨451855147850584435976766,-272903933261562002673363,128471910510170619454239,169225248550643517954421,-170020391547960425418594,-11366294079648912249982⟩,⟨-283848082936393033545025,-370870757135376408295103,-319598359091763498409148,449013586244933866476635,-108596827434600796406993,-22690278801366782915900⟩,⟨3236335961085462651819568,3000440322747366566622706,-477397497068445958439920,1249565999616705616552619,1538426869421177842261188,918468294555435978037479⟩,⟨-1645632154906830683596436,-16363712721582963165823,-388727051211870557935963,-234782824092931716542952,-705686244947603075930360,93712112972983731958487⟩,⟨-1328112134086803908227297,9670114624078289834108901,-4001284219012836757710865,1612829154376448754568116,-311217692197761736446623,1394714280038111483182005⟩⟩
def wLate19 : M6 := ⟨⟨1423281396820290471925971,-90439276987344670751993,-548447152037396350491170,115122788237867645747221,547785854163863556572832,-8825339351025809800850⟩,⟨216248856515818151839670,1490841019644245435206989,303499657465883513001847,-13919785242240947137341,-46973862108551824244396,215005131208191779106282⟩,⟨295827811159652487815192,-318827846519649614483998,839032453626901214829882,117433764250738696462318,-120238752287903897600806,66656156160837983976010⟩,⟨1035248602188113681936821,1148737202001704934034212,-212448614795862450947999,1279763258090072024523211,608830451865020669112615,321344834704163903027758⟩,⟨1423397594496536483513591,-33783542380524519523559,352259793129750605556200,-261261475341829857508534,1329344873997317467456488,99851683093822400200365⟩,⟨-320478198150671871793046,6160829095944241833681773,-2537972811688809768546278,1146368350324472162328194,-395944838105598260601114,1611137830452852123096779⟩⟩
def wLate20 : M6 := I6

def mStart0 : M6 := ⟨⟨-12779265332240590908805422,34861727570117350094113734,28063798818877102270925792,-12426419435881551313730176,9928106735123198366947259,6415361120235821302541219⟩,⟨287438030502625536541001311,-41483582610403397954833311,119897659447226189775020204,-3602829187442543966458171,78823042791305577639441654,-27532312588653330688125315⟩,⟨16412570339608733379076683,-10749291825990712421613840,-307563806247102363639376,2742194198758549850459181,1008295178505108960812265,-2750507465162741403023699⟩,⟨-93500807999232265562470099,49394191669851214861609533,-5771877579892456261526811,-10562788429642540589917081,-11218096988179530645383970,14870539080880360839427832⟩,⟨155524729967969816355739914,27256059815199390531059657,115656651892060125842674643,-21777408284715457112630958,63036589135286207387044527,-7375374637317597903289065⟩,⟨1398616413274067404967593460,-229841539131311348353688838,550657269054125502690435571,-6658704245760548111293261,372592716182401767325601337,-139095481054284151029461374⟩⟩
def mStart1 : M6 := ⟨⟨-13543791401676729807379948,34100024172713841342465447,27852483516899501861341526,-12439583931678501874906088,10401806991930258044352935,6160484548595444969429063⟩,⟨282456639087159133018880630,-34625234708132400388293377,121853374240665085284506077,-3421240308492463769000222,74367024296780844506450637,-27736172787527338408454407⟩,⟨16369470910713180337607854,-10251376423394908493272975,-153476680992036043679650,2749152055775199637729013,691964186456595583768636,-2697158945739869194326359⟩,⟨-92931929156605563332350477,46577327041665603504894325,-6521008424053971268544643,-10636934403704941157370188,-9489978161098681885810843,14648152250613901585058744⟩,⟨151342592823641052083478707,30340641618800901529153683,116504350767908302661606144,-21676805008202411844651436,61044727725669409994909492,-7880100087173190420962593⟩,⟨1375244158700396268102247593,-196001382464446248267684679,560221585727965732921496992,-5746051833971652348661172,350651139684167160391524297,-139854029716547305920411302⟩⟩
def mStart2 : M6 := ⟨⟨-14820927799725340311536080,32987199245402404293128979,27411525691366765951474442,-12423379638810322501680068,11205946537569099195794673,5757050245300281992732312⟩,⟨274745726385152175120816986,-23328687656401104517755659,124755283726507465085077228,-3084233947269064855683307,67384996166494792010272581,-28176280555451535849486877⟩,⟨16324735118963662189986872,-9464465540644998153972526,108703452943318492713119,2753023131771466065277380,182134469175631954721671,-2618177196964267936324465⟩,⟨-92149504227798233178921987,42091594126600974772523220,-7764098003980535255114417,-10729172781995770408144489,-6718698767303971315244004,14330021676532154065626143⟩,⟨144727475769565970702914859,35632211517696767779801167,117565211899144445874067746,-21430842395332777902405538,58017598276273229787350642,-8751117175211678786218528⟩,⟨1339150921814523531928703800,-140394741017187168350215831,574512893112296230473062163,-4092824122559305146745967,316213888978625138567313650,-141621884964855755151272457⟩⟩
def mStart3 : M6 := ⟨⟨-23807527272431931391438222,28322119483681746641098535,22336342888345624744295528,-11418104982897783839305897,16808644103258001236853333,3455530383920273790645939⟩,⟨235736289702666508843537184,51277895249170170143188254,135275007655792302922157926,173851031512510884281462,28639019802349657629625097,-33623110626228074514846154⟩,⟨16690497035215023819519257,-4902501977946126040925678,1964498223146654222818021,2609780093179809563327181,-2907749326624626904356211,-2303877171971474758687137⟩,⟨-90829713903502449857754046,15430634383832657733233794,-15825806472543430432114511,-10675188368933126601975485,9846399030918806314220567,13364692331231468755504160⟩,⟨107446126690526920068546761,74549938868359366812445162,116026129433912273297683498,-17822203638069348401904667,42937775444659955166711646,-15524793227895669113807950⟩,⟨1158863680428874384933356021,224353001385654376320179571,629069329779191451568466122,11008548889581969636285504,124039518432784628637154176,-165891231551243912477734721⟩⟩
def mStart4 : M6 := ⟨⟨-41998488239446881116372181,-46550092441642900712077742,-59222528483759170100075383,21080859373103440812686804,3749871289650749841477254,-2500704707383453045953328⟩,⟨83770285094723059596791969,235710604492081229099043479,-173095760709359889147556644,30612382003760323354068390,-175767524636860731302824962,-38120511162740050475873450⟩,⟨13419451115759229699752952,22751230695320188788345065,6652103689161410846705926,-3548468362805835872830073,-8602428041994558188667747,-1282552996090057722373162⟩,⟨-67494508433637993003044534,-116201295711243872100685510,-11380512669166009449792930,13949707311194834740312613,53201924125232848891730060,8223807801911439430243259⟩,⟨-12035079518210493553226869,73329232013054655141696514,-196877602199158447043755020,50239303136730478714202255,-101893819714849299467220062,-27000523482848334430312413⟩,⟨444184540913115239531320617,1177057774415101467200983856,-785799079006414779925049371,128384345596930954963751842,-853732808238619691283457380,-181350306135385138980919814⟩⟩
def mStart5 : M6 := ⟨⟨44240547404335586017487104,-29440774149149770531911105,66101368762778571726096659,-10498359222359135251870520,20679209312400455691014921,3915565108030185968630316⟩,⟨-8926944483571781047959123,192563196115957154112875579,36835551490658476059471890,-59774783192573457004737963,-70943921562008782218481836,42527229484764612146516363⟩,⟨-11387771892173083007055028,15563868081522124488890801,-13303786684703027726623790,-284312633758416925603698,-8504671309745847059027971,1010782964165956865399743⟩,⟨48975872754982906234375232,-83976508259296634145104305,59376133868093266207028348,6730407288488101085069602,41959906326058306894088288,-7923164556556984886647885⟩,⟨61815274628998342095757041,72705891816310660096181459,121490897845062374789230522,-52860147067251445816781627,-11903628121509762858985049,31932941116191627624165311⟩,⟨-80998235019206170742167815,957225540692281876330542881,114971023998561808721758584,-279484656980418084606340416,-359969179018855950955483344,201937569462238639451128639⟩⟩
def mStart6 : M6 := ⟨⟨19426679173214218248246616,-3231982590749450554305628,4860324638518077274847516,-343631057780925688234262,11098868233239393883644767,721509398066740930794869⟩,⟨1025295074506645826869635,41657959970291074927917603,1171691172525031302399291,-2775202815258577103035005,-5751980802317880886847738,8038218158732747579942411⟩,⟨-4371462226120667736292667,2635265703447345416315633,-156713924991596427955206,-105105079358655893080082,-2796069711733380358326712,234543986184133841677362⟩,⟨19906518707386777318554265,-14778310173614675352971425,4739381960407155321670387,1483915178450547110027933,13211146888559431431078916,-1525250355608907833553967⟩,⟨29835266431354016196706167,20366342000589069389487751,7174570170696872197925333,-2762025941558369362524268,13235137040561070846737085,5976560086806551981934910⟩,⟨-13292439716650424253035547,204042832428272229923642401,-2838901632302129294930315,-13315599206101137448044612,-38244895956332951065840017,38042307720917067814907321⟩⟩
def mStart7 : M6 := ⟨⟨4007239423495753365658878,-1013965423620767882390560,396241401237736409350432,64793369127847597348051,2258836016941145779591123,64713681297576991260552⟩,⟨546103080213074618078079,5830972699412695877874218,371115482733028204995345,-107769850632547874618198,-509261969694752524368897,1140537737868477954940405⟩,⟨-824771450998069690632071,296793175859122005582919,824578398272701921393094,-62310791233211235993714,-467024341819080196007952,79002159453018155175418⟩,⟨3792880848071641334750947,-2512391393181050584315366,302642737191644298756156,1167036498033972352047512,2513971278657760320082083,-275065274253296162910358⟩,⟨6081842774022908379919186,1945088439325983179083740,-10513381821733080254085,-522955042385446293898624,3235606346733804519308305,776684725235341259095522⟩,⟨-1041527280532739209667413,29088190727659680810064699,-2440079085860278858138527,-868643211481952581757519,-4928374907602307857099624,5449855514094048326962573⟩⟩
def mStart8 : M6 := ⟨⟨2732934473720132725894727,-1231118389300070153950466,750212025872776418925775,1262102532237693480544884,872042290227156005878313,25155396109134155378459⟩,⟨5650266442274684970137000,14553909016110443511288086,-8474681453340758924990785,-209390721960972178968729,-1434356783113269034953591,-3298590191846778066006017⟩,⟨6682134655297740092555134,9829900429296494573379660,-9168954009564588131064062,123990293387114746710117,-935785061389254925048491,-2213437249038611676009397⟩,⟨1832679119432458168416582,6301757336515527220512166,-4623676674480184955707564,-1231162460407635345959873,-112996627083034416663766,-1338592880444138493240251⟩,⟨26713841772409879511435879,16382991581699788641780839,-17396242844328191314274970,5486017115448539179377842,1857140936216680805270460,-4827473110571039483911862⟩,⟨-367432258218601569451520,24647284466651644185647176,-13445286283936933796793586,-4178845543936534046627343,-3945035435071457527412453,-5022954063411294249963855⟩⟩
def mStart9 : M6 := ⟨⟨1135122543089866122888956,244980712192899813828579,311048410664605323689387,223985925655868721960145,-507163702750779207310506,13088470951540067604364⟩,⟨-1865191492878754607473568,-15254865205753797933040159,-16832159416973691493194330,-1223714522608058899146515,3912186730864957711597161,2743365772935804792650887⟩,⟨682671958775094699867413,-11617997917756003143435550,-9110606333518502811611916,-973169357043543493024616,2671910023720508863539210,2154734957764307383191847⟩,⟨-267680919216881765143002,-6651391287014921633511566,-6180118708975025556938298,-163937612688792044476533,2844362171441447435052196,1155115704705868972679318⟩,⟨6729005684600592396658331,-25055450477400691955008322,-18685496630604402405123680,-1143067331375169414251815,4106776363625358864685943,4817859298359285525821919⟩,⟨-6926039554403106360175980,-22835517468546519761226825,-26374917849461346895787110,-1853009756330730230180498,7562020386686715916709577,3874171138651736654237849⟩⟩
def mStart10 : M6 := ⟨⟨623801939113765636684310,-79901733564662407478548,222054277898673451842567,-27104747651805327080614,86309504793129009674416,-8695996307070342356405⟩,⟨1135032854946149239779021,-2100254623928404741806261,-1959955206414795088450963,506004598340500208121851,1456305912685789354867019,1187512459782975403805438⟩,⟨3745032127109080195728491,-2134048210669655404917018,3064921385529569884208324,92655994764327355922585,2351471871058729369892425,797463447363982425921197⟩,⟨4281547275164437673246660,-373136843071644916805666,2596698147122555560711656,705231503663462917327753,2775414175946102729474282,746015416357556444970010⟩,⟨12456812076676892829022920,-6110717064744335151570458,8995930922955680003679797,352492299139757869724467,6587481561561942697221440,1607954573111146887290689⟩,⟨-1543260391745421506723968,-2312578237003666513212372,-5056244759606666140238481,1548410835938857734163045,1285393738696832817718259,1728646318192062016841593⟩⟩
def mStart11 : M6 := ⟨⟨-93744475213854236965878,-681191335025951457671085,753215026650367689897963,117694341509671747595638,-79082500830437871252621,-10584070276266161082384⟩,⟨1421680870854792427031970,-2218933148724760023356115,1818481430022492988677345,-3380757310434165838227945,-2386984689687461752075384,1981366233019006210816404⟩,⟨-2143942500028438289907066,-5269228431376760293766885,5414459061295740598538681,-1553808209389566195956583,-2937078026496632032868914,1219325169117995813103730⟩,⟨-1533148980806474394120989,-4700371730296045349680559,8086616090599482762029933,-2115587774887254058137831,-3373959110083931699141462,1555779763945876481470481⟩,⟨-6538119967800598712514111,-17049919007921463258822544,18737703823358170049456379,-1568641681530709175846071,-6244347204321695952746762,2294611709108503936822713⟩,⟨3503860456659274282808160,1436725802918737147710273,-705153005233442291901927,-4821227771112703545008500,-2340179720510761849322519,2687307944314871654893643⟩⟩
def mStart12 : M6 := ⟨⟨-349537075821651602357378,-218903604047687737142603,-359998530210518824794079,185324662587520265138198,155794481051504111402987,-14578158358064019897431⟩,⟨-123402473196169049607654,6369090352262982340497693,-12187776848188174728190978,1677987043168735374428449,-3402874931783296249937329,-1512003244026512743816164⟩,⟨-3333443138874813029434733,4415667936413977591323113,-7918455776475693423792197,1709864030719328101286868,-1575985104839262832403933,-1217001858101599251437372⟩,⟨-3644964570744825808733815,4221103674118597103702658,-10009049002947798630286121,2754822497748293989049959,-2814210444664282804400055,-1428617925146993527689098⟩,⟨-11674612124474476175847082,6959655073541103837334061,-18532242517846185041284309,4707391162124208440135234,-1835292370558219848918347,-2342945389001999218896244⟩,⟨2417233012971223894445607,8416598574685613637663307,-14543620206698426129452201,1823903127684568471871446,-5397068658472981903047869,-1748740421528319755080476⟩⟩
def mStart13 : M6 := ⟨⟨-145711123035054143166375,31370204575752993951567,-187989608751578305802085,23851931973432622674181,119345990176575323528162,-6164194495149150206135⟩,⟨-1120833806912374253156981,2613257658143521109791648,-474929419315903976503522,374107823118991641187782,-268597022100232698390150,-1093468672076534282429688⟩,⟨-2829734761869817463463134,2090904600915766011273933,2263295393575002850615649,95431919278185206692328,-666855697815355854152704,-653975084017698049601693⟩,⟨-3953379823440201205359452,1314205444782213411774484,1905290752940710501449022,947120780256660458248656,-1062816368839119416310570,-993770485824381999742803⟩,⟨-10100378728672777978286480,6441764436478344661190312,5060345109373963555168578,343159266229370184337497,-2222438175386026774672154,-1077378777093777316438726⟩,⟨207172368199045448566925,3217909683526221553226071,-1666238895016790513558389,1158445151036496772909382,-392894456121087188348269,-1281357033381905649394287⟩⟩
def mStart14 : M6 := ⟨⟨-195060950299483467683339,39539704959692914409180,-90814969581076134518471,41468965293348688913499,-14891642443269166890774,14265525485307148113364⟩,⟨-298785205056012693292231,332470735552809002810257,758456189608663927212901,-1758381603789187884605476,1457472476647559377868121,-1135439828231566041560219⟩,⟨857589498137625796380763,2224320932064040357419765,3878006345276168996831097,-690556221210551635391226,1306172943750646420698952,-465105621637792397930369⟩,⟨-97012770295470179074766,891862105541308834022817,6399653981563817670697407,-1283642757253534104468604,1632643901816391796211832,-974327836576793886078378⟩,⟨548178988780092306967259,10097559323302285640965314,13948340068785535219014625,569166614257161497546564,981963836156440030814108,-98925029742940995526527⟩,⟨-469622005141583847048020,-945098458510187239387007,-663113323969214218251467,-1257617610760838337511154,943449364195062520946840,-1143428367861392022411611⟩⟩
def mStart15 : M6 := ⟨⟨-182998442090059287766534,117926961127392516681694,63410594996954833204531,68165262186058152347648,-62737171541279691820664,-1626505718360538753465⟩,⟨-1208527850628165371087136,-811618642065398266781960,-8693043627944337854211106,241517182438749383461383,3387369044206340743044947,115781511434789841266842⟩,⟨1489283341440531864254072,88476007108407584818868,-4185423210396163127262595,932504994356729082517964,1286955725349053529973167,249099681686355658875621⟩,⟨997222835730930496869692,1187105925052417312615113,-6640392571854813440317508,1535071281831836359308301,3622796194666914087074161,159532428303661541357077⟩,⟨7303688626028970615582053,5946780992498791569813727,-4892748624601827815390793,3677028657372328204758170,-781055862769810436091745,90187138057189672761405⟩,⟨-1893170842042713199673152,-1140724194056063293280244,-7269858331646104405449716,-39282349805489509677088,3150932959315521330930005,-63013959071133636042984⟩⟩
def mStart16 : M6 := ⟨⟨-395190628601775658929246,79930596850015897680321,-183392261324529324827983,71513643471368421008988,-242598409090327414811254,-7212454183915289687281⟩,⟨16693058504098138285576,-3520743538849733023150991,-1248788438006206664984381,447353526726576847758845,272796140312767014392371,765266689807624014084156⟩,⟨1031729866035144428150448,-1156211539454156002910104,609165207073976641039445,191260464143846783885227,36895131669612741519173,346555709866655978666817⟩,⟨1158837016344513557492965,-2076560147226722533965750,-1054937629931005669733336,1576230653370461672708457,294973386555963338322341,698856746411189754244665⟩,⟨4209556279127211114712760,-602056005991104707690230,-617524466193502979931096,186815251725597911948597,-1568478100504773357001326,214444393158883314417682⟩,⟨-573376028884838136436856,-4062012172270223929921137,-1728470802177364530849734,669338468297523617162806,315728429193590199891083,482055545211817389342613⟩⟩
def mStart17 : M6 := ⟨⟨-985449299042215444858022,260276246540251142922892,-1036619649088146297040510,162145016074875719260852,-593354751837645910085543,3000214882169479083336⟩,⟨-24537774629383685017627,-308102040460646441783158,367850151251364872027788,-61967447657790537163428,-29410364529861462309179,295624936378810299707421⟩,⟨600343998372475693158051,213671546994403671442684,2087334532588297502908028,-234183775050343211382731,190526282410408405769503,167338348284583287628623⟩,⟨1093414556307604169516791,1327907738679490024754544,1556333438049305390161858,747099568444575265391300,541291232889440706980828,358430313954525412963778⟩,⟨2819954817312047764910621,-629446322856317424114282,2077616460182760430175572,-505177623302680130217490,341701408961725905635687,52373341134274294157724⟩,⟨-516708317889716954148986,-3776219604307621701782302,-1918247655589273220832740,1187359979747926322150459,194719854320219298080253,-550301755527414417360715⟩⟩
def mStart18 : M6 := ⟨⟨392234104546218302661856,2086418268680869156587017,-981989716836328954502387,-50024022112299271147476,87765489974625904041058,41605914042344119341805⟩,⟨-275385097382967463914085,-239399869078306013676430,-284362687059770244340339,-240057031042069242657943,-909368575830029226035602,203108769967169218498306⟩,⟨-1060298514733721426739125,-1032570715106590550149682,356586805263270779133984,158084526239489683557379,-958681281838900886066515,-78885484910170087221548⟩,⟨-745331809372343124297421,-569358151610751635436803,2848550370454117611247042,57474423209225639689710,-1281122675082247703862876,64217980421175368855223⟩,⟨-64501158273246620925968,-4043177828087831914974829,1018659256356865563352440,290734566326707891593073,-639364021725491410655865,-167102624593074886355316⟩,⟨88476606745994729227752,440507169971374052498378,-1007208318991584406631486,2068716132421339404929472,4977044543571763957906572,-658591736952313971003351⟩⟩
def mStart19 : M6 := ⟨⟨1332136791888829616601779,487356493031512972919926,731480214804771415044691,-239395455229064583403766,-361233351591132777245411,-17867494155970976345767⟩,⟨-43440468232193842426307,1326094388067154495554616,-905047550484260036795857,221976603635381920457109,-170433713124026361716134,-173471456337141586465643⟩,⟨-578457621582265521751806,622637199833901401941102,623081482630166078633417,182780212675414121598555,185362903124496614767229,-159981203644275335011875⟩,⟨-378407101635149890733832,-306497653783422961723535,-140004337063287409371283,1240748685224765558875937,-487240966590854362408454,-172651400260394335559995⟩,⟨-1308580766632544099179473,-422020725953098644842354,-1326462998372479612568890,559087820893855237068554,1222893023698394906473567,-83272225709616344347868⟩,⟨-532475543453418836151528,-3878721655375959845306349,4361464821194636357368729,-1353935571268117271479995,1519080075366492511961186,1417275663879238930785889⟩⟩

def vCkpt8 : M6 := ZM6
def vCkpt9 : M6 := ⟨⟨-184895252251786258186783,273936963926330804181148,-535821100669691525603331,93692795799954468452511,52320650919477964507571,7484345557910838440760⟩,⟨-68849981280710597362526,297097189450232941123579,554701197134327070978465,65077888127719720253299,133459447282705573714581,-33462503269610901378765⟩,⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩⟩
def vCkpt10 : M6 := ⟨⟨-120919603060409555054795,1111642531781283135263465,-616022531842104674030283,-53209556771622231981499,-205714323686324050041942,226693868994092967096247⟩,⟨259801882278612606750790,633158922487273161755364,491470416449092653612173,1883738547050172791473,79925881009693823594330,91834254460583305787663⟩,⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩⟩
def vCkpt11 : M6 := ⟨⟨974579808567096852411341,931420620962468792638453,-707131421438805033709836,-1700770190415383936698470,-1282067850286672250352410,687650777043898970883465⟩,⟨-52488184894051226694440,230691733724385698544494,220392298681353112704190,-684496048504603249446827,-847167018914142797397799,285776069076252838634556⟩,⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩⟩
def vCkpt12 : M6 := ⟨⟨1433451893965221777210575,2418387536198039806795272,-3136486494931090284044161,655756610158106487708754,-1586533218771886784443232,-698683879290877287913956⟩,⟨328501706311619356449714,1099933699850417177991657,-1019566415032818696556029,410469690360549198539514,-696025244483585342667292,-348700386732564146984046⟩,⟨-30526622403144603970096,-62388713029958739578819,683393490899575894863929,-1629848698992949273435,94734680329778785585659,39682814576910081499123⟩,⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩⟩
def vCkpt13 : M6 := ⟨⟨1570507893696022500310711,-1253477428167463448939027,-418304482754798391186784,252229410039549182938596,776678780169508315308919,-628057572603125790459182⟩,⟨616478935723128401761261,-785636777180537800223145,266133572485078207499551,182206445566719275031806,326296284847724960499859,-272787502523828632015757⟩,⟨203609453648294349584649,-13464556874591371024598,211151949198548875281154,95698666677286236394526,33841465979557621330880,94883257112151077470692⟩,⟨252405966581101750148296,117130776983328844797477,561931834642730102253424,44273436053300051408568,210262806656564744877219,41266619140927512390924⟩,⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩⟩
def vCkpt14 : M6 := ⟨⟨175692040397053712576308,-4175607412872578201136870,-2984413412342484073290432,-2155026165285541769746940,2039995309667069179635214,-1091544943191452818515222⟩,⟨333049569417981377080212,-2079426631970922144220149,-1069356722781579549698717,-903644825325741648831128,1052693582052625354907645,-460394548494109212739892⟩,⟨248881947797955419162344,-30592630445755045256483,-254014595090871017401070,464817982160106283979994,-195909795719738630510725,214419188589747574174927⟩,⟨573263705906196936800514,-132313599707033417948064,-721649510845275034984638,416916363494874378750886,112143590066374143529776,206637073116524805643016⟩,⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩⟩
def vCkpt15 : M6 := ⟨⟨-3971119252618524370371607,-3943658512159584948813817,-5948082659075213504660427,-678318463407684622209568,4237183793752872904088483,409039159677633659324384⟩,⟨-1686613354026871037056587,-2022103424609107258448311,-2115842347931236231242860,-239674098877676419827612,1886161689934154333973180,239227721386030851185192⟩,⟨211569457268048976977366,-140043502184187157777466,1910475782972039787614795,-5430530471626034313744,-797323087649481304925101,2574381288925997214120⟩,⟨-54229836689899245627008,-874199881158741950987398,1981284965586727686886712,-41812153467380511177462,-843055398950766104214436,114387409729597715955905⟩,⟨-51744726685739678609263,424417685046036059711345,-116216458293475299607345,260975284869590533386010,170437603692274563505753,-15593735948735346799233⟩,⟨0,0,0,0,0,0⟩⟩
def vCkpt16 : M6 := ⟨⟨-2691934653597416984015368,-2125728502075800437714429,363580091334550878274889,1027432528866961885408181,655740175707585402272551,728956651652083104482679⟩,⟨-1355136320366869413847213,-697414618252492039862372,561853546729745076873936,569244505963039849111683,315243764141109835530873,280693439683217216659410⟩,⟨-335260529236601250577828,583734429062664812072849,461318176090283126306997,-73107084990043349190952,-183370593192838533281830,-228972462246834106938264⟩,⟨-973963196044609784637401,682168249669485938644125,1033593946840336318062065,-119923620669299862623933,-339077257370899919683845,-253908031571209954716134⟩,⟨-337106398235349141652387,8063076265715200082115,-402292493257514522468469,303447378224000296437410,-271494782218787321230147,13561236763560949454725⟩,⟨0,0,0,0,0,0⟩⟩
def vCkpt17 : M6 := ⟨⟨-4300146741275815913506554,2715364414335737434550341,-1065185822072840694673117,731347008837511551411912,-1852114681538454787450563,513130105898737773770887⟩,⟨-2353463433256721073028014,1276844915680383538494235,-500773631917221341734229,540698778166120245657116,-976324495244008528488533,161583772750691386743731⟩,⟨-860468265516619129527930,-798834435023381397330265,-913081896697613229723596,379270928182766917096637,-352631903705998087704324,-305908269886976648987769⟩,⟨-2415873239183334213454980,-682007142088385432440719,-1631606481776452909880108,544714172071551825090846,-1140965690304666179994411,-367506635651763741680108⟩,⟨-998916819616636695409851,251429673654069755364227,-1269674147606883103673109,402406288261676379720224,-589629958697819847294270,-28652750322617042086561⟩,⟨0,0,0,0,0,0⟩⟩
def vCkpt18 : M6 := ⟨⟨-626932494651093393716898,8592169847050888568153104,-2481325261722214877953730,-475440093835401175045698,-2056124972528061166664483,318606086427052098012758⟩,⟨-479618796279742070936421,4805677946937978725909682,-1313891374919940312761601,95796533247496111331966,-478711688058473333949066,14114645782722006855818⟩,⟨86821146520533864567924,1641697336647538807383835,-1045354491792741601408048,801515934057237549489169,1880784101792674416680854,-327705484787724462238809⟩,⟨38564614769502028149294,4588908683943390479498889,-2736642579830359662481048,1076355765833686224495909,2316339341671869267736849,-433066279945590729505814⟩,⟨463455470092172556062672,2384562594703119086640163,-734029902392426777187508,114510824120076090740042,428707304489031812299918,-8441452618008518800136⟩,⟨0,0,0,0,0,0⟩⟩
def vCkpt19 : M6 := ⟨⟨4687377058855527622961432,3715567399171311724264703,3754240702661375695833622,-280389745669585258610317,-2404182862811151523188514,-542328043980917507822707⟩,⟨2500412837579129002645207,1307599208727829834361116,3111268221765362590840847,-341595874712403478357651,-1094226742111881219749120,-115662518251859818287036⟩,⟨706565544693947395962031,-1300311160067650486640495,2805126250616801046370882,-796488011809514577098876,372365921028820511729172,480307445637103936542535⟩,⟨2347071305277153210900427,-792334542976205745218740,5202581240506418916138987,-1450042199789008023451600,91537527257336900816604,565348004827564384168252⟩,⟨1463967215350777937622374,21898535736936927505035,1152102011433584665173803,-209807618677487778876188,-359743237916054227359681,84154791001836523761054⟩,⟨-56293304504609040790340,170092527950291253839981,665343397600911576627419,33728869521757818375231,129134198963345000904546,-10900767243540345486627⟩⟩
def vCkpt20 : M6 := ⟨⟨4174760448732267576175614,278245449460660621227148,1899132164525564345570736,476752821982117878892749,-1001076239535577841349415,-162282175861361966618519⟩,⟨2388788858640839907905713,-278500115371158334814798,1337248660982369366096933,290461601370047759977543,-564641688663415054139858,50524206354063284871867⟩,⟨914711825461754551443519,-715721348908260705714790,539991103377665452727336,-113434028876548897713723,-57287480566782417027352,377397210878312536266828⟩,⟨2610770720757863187550941,-1024080606791653317848154,1441679234158867001053871,-280695205448961449016213,-237923558572040745565414,504368860104141655003331⟩,⟨1383845184188361279324960,-146801592361044915310768,-103681950097595462953615,186514501977343383069176,19111025946044619741797,83401632335385775693634⟩,⟨310778964211279524163119,11388021664273748340887,584593863350948229117590,54772895939181294025335,64262430966865864251539,72450296304846326237906⟩⟩

def bMatData : M6 := ⟨⟨92326285928867399880101,-340275836620103153091158,-944845589111807269953326,666204721996397246339133,767587030954182773580000,-155606822158901852505310⟩,⟨3825412111668955413126883,-6222202288762902504074624,4926660731059713338209506,-2010923528055819949371857,-730526037390013462626282,2084660710910318874523376⟩,⟨-618725848712541584178934,1157520901038564597810681,-1322048093718644779062730,553734040454998758441903,-661787543564640528740400,1600465724555844852232633⟩,⟨-951883223938124432685436,3100079308273779902052112,3058402340918380710460730,-3440532080142386655925248,1554754930920878093482040,1936402068867443918801935⟩,⟨-2806597169621070124404742,2362334697201705129057101,-6433408213831860122819249,2739922324093961974189186,2713124710135688201896610,3380579773035494962941660⟩,⟨7204146497627597718911314,-11341294688847794812394526,17340209483841661258908232,-6838863104870282213561345,-1419789068506842018116873,3135828978050799004265046⟩⟩

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
lemma early_block_0 :
    checkEarlyBlock xsBlock0 (mkEarlyUs uBaseData 0 20) wEarly0 wEarly1 mStart0 0 4928503 = true := by decide

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
lemma early_block_1 :
    checkEarlyBlock xsBlock1 (mkEarlyUs uBaseData 20 20) wEarly1 wEarly2 mStart1 4928503 9923046 = true := by decide

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
lemma early_block_2 :
    checkEarlyBlock xsBlock2 (mkEarlyUs uBaseData 40 20) wEarly2 wEarly3 mStart2 9923046 125882186 = true := by decide

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
lemma early_block_3 :
    checkEarlyBlock xsBlock3 (mkEarlyUs uBaseData 60 20) wEarly3 wEarly4 mStart3 125882186 194149098 = true := by decide

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
lemma early_block_4 :
    checkEarlyBlock xsBlock4 (mkEarlyUs uBaseData 80 20) wEarly4 wEarly5 mStart4 194149098 528206686 = true := by decide

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
lemma early_block_5 :
    checkEarlyBlock xsBlock5 (mkEarlyUs uBaseData 100 20) wEarly5 wEarly6 mStart5 528206686 542116215 = true := by decide

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
lemma early_block_6 :
    checkEarlyBlock xsBlock6 (mkEarlyUs uBaseData 120 20) wEarly6 wEarly7 mStart6 542116215 543374022 = true := by decide

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
lemma early_block_7 :
    checkEarlyBlock xsBlock7 (mkEarlyUs uBaseData 140 24) wEarly7 wEarly8 mStart7 543374022 543560290 = true := by decide

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
lemma late_block_8 :
    checkLateBlock xsBlock8 (mkLateUs uBaseData 164 20) wLate8 wLate9 mStart8 vCkpt8 vCkpt9 95791560760 109963796815 0 784001694517846462226 = true := by decide

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
lemma late_block_9 :
    checkLateBlock xsBlock9 (mkLateUs uBaseData 184 20) wLate9 wLate10 mStart9 vCkpt9 vCkpt10 109963796815 110114421309 784001694517846462226 897888758232663468261 = true := by decide

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
lemma late_block_10 :
    checkLateBlock xsBlock10 (mkLateUs uBaseData 204 20) wLate10 wLate11 mStart10 vCkpt10 vCkpt11 110114421309 110184192669 897888758232663468261 1134010584583837936164 = true := by decide

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
lemma late_block_11 :
    checkLateBlock xsBlock11 (mkLateUs uBaseData 224 20) wLate11 wLate12 mStart11 vCkpt11 vCkpt12 110184192669 110403818711 1134010584583837936164 1734121665837633329470 = true := by decide

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
lemma late_block_12 :
    checkLateBlock xsBlock12 (mkLateUs uBaseData 244 20) wLate12 wLate13 mStart12 vCkpt12 vCkpt13 110403818711 110431212236 1734121665837633329470 1827438440522345211147 = true := by decide

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
lemma late_block_13 :
    checkLateBlock xsBlock13 (mkLateUs uBaseData 264 20) wLate13 wLate14 mStart13 vCkpt13 vCkpt14 110431212236 110433200508 1827438440522345211147 2003773300383130975713 = true := by decide

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
lemma late_block_14 :
    checkLateBlock xsBlock14 (mkLateUs uBaseData 284 20) wLate14 wLate15 mStart14 vCkpt14 vCkpt15 110433200508 110444888176 2003773300383130975713 2484876830301142977439 = true := by decide

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
lemma late_block_15 :
    checkLateBlock xsBlock15 (mkLateUs uBaseData 304 20) wLate15 wLate16 mStart15 vCkpt15 vCkpt16 110444888176 110463510718 2484876830301142977439 3115299032412652936643 = true := by decide

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
lemma late_block_16 :
    checkLateBlock xsBlock16 (mkLateUs uBaseData 324 20) wLate16 wLate17 mStart16 vCkpt16 vCkpt17 110463510718 110463663187 3115299032412652936643 3287432172756001014522 = true := by decide

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
lemma late_block_17 :
    checkLateBlock xsBlock17 (mkLateUs uBaseData 344 20) wLate17 wLate18 mStart17 vCkpt17 vCkpt18 110463663187 110465838300 3287432172756001014522 4089400339907478905742 = true := by decide

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
lemma late_block_18 :
    checkLateBlock xsBlock18 (mkLateUs uBaseData 364 20) wLate18 wLate19 mStart18 vCkpt18 vCkpt19 110465838300 110470146675 4089400339907478905742 5687492961281578241696 = true := by decide

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
lemma late_block_19 :
    checkLateBlock xsBlock19 (mkLateUs uBaseData 384 16) wLate19 wLate20 mStart19 vCkpt19 vCkpt20 110470146675 110471416027 5687492961281578241696 5831421249012597026674 = true := by decide

lemma handoff_164_ok : Nat.ble (mulUp (mNorm wLate8) 543560290) 95791560760 = true := by decide

set_option maxHeartbeats 8000000 in
lemma final_cert_ok : checkFinal uBaseData xCkpt_400 vCkpt20 bMatData 110471416027 5831421249012597026674 = true := by decide

theorem global_controllability :
    ∀ Ω₀ Ω₁ : Mat, Skew Ω₀ → Skew Ω₁ → CanReach M0 T0 Ω₀ Ω₁ := by
  have hE0 : ‖wEarly0.apply (trajL (uParam uBaseData 0) (((0 : ℕ) : ℝ) / 8) - xCkpt_0.toR)‖ ≤ ((0 : ℕ) : ℝ) / ONE_R := by
    have h0 : trajL (uParam uBaseData 0) (((0 : ℕ) : ℝ) / 8) - xCkpt_0.toR = 0 := by
      simp [xCkpt_0, V6.toR_Z6, (trajL_spec _).1]
    rw [h0]; simp [M6.apply]
  have hE1 : ‖wEarly1.apply (trajL (uParam uBaseData 0) (((20 : ℕ) : ℝ) / 8) - xCkpt_20.toR)‖ ≤ ((4928503 : ℕ) : ℝ) / ONE_R :=
    checkEarlyBlock_sound uBaseData 20 0 xsBlock0 wEarly0 wEarly1 mStart0 0 4928503 xCkpt_0 xCkpt_20 (by decide) rfl rfl early_block_0 hE0
  have hE2 : ‖wEarly2.apply (trajL (uParam uBaseData 0) (((40 : ℕ) : ℝ) / 8) - xCkpt_40.toR)‖ ≤ ((9923046 : ℕ) : ℝ) / ONE_R :=
    checkEarlyBlock_sound uBaseData 20 20 xsBlock1 wEarly1 wEarly2 mStart1 4928503 9923046 xCkpt_20 xCkpt_40 (by decide) rfl rfl early_block_1 hE1
  have hE3 : ‖wEarly3.apply (trajL (uParam uBaseData 0) (((60 : ℕ) : ℝ) / 8) - xCkpt_60.toR)‖ ≤ ((125882186 : ℕ) : ℝ) / ONE_R :=
    checkEarlyBlock_sound uBaseData 20 40 xsBlock2 wEarly2 wEarly3 mStart2 9923046 125882186 xCkpt_40 xCkpt_60 (by decide) rfl rfl early_block_2 hE2
  have hE4 : ‖wEarly4.apply (trajL (uParam uBaseData 0) (((80 : ℕ) : ℝ) / 8) - xCkpt_80.toR)‖ ≤ ((194149098 : ℕ) : ℝ) / ONE_R :=
    checkEarlyBlock_sound uBaseData 20 60 xsBlock3 wEarly3 wEarly4 mStart3 125882186 194149098 xCkpt_60 xCkpt_80 (by decide) rfl rfl early_block_3 hE3
  have hE5 : ‖wEarly5.apply (trajL (uParam uBaseData 0) (((100 : ℕ) : ℝ) / 8) - xCkpt_100.toR)‖ ≤ ((528206686 : ℕ) : ℝ) / ONE_R :=
    checkEarlyBlock_sound uBaseData 20 80 xsBlock4 wEarly4 wEarly5 mStart4 194149098 528206686 xCkpt_80 xCkpt_100 (by decide) rfl rfl early_block_4 hE4
  have hE6 : ‖wEarly6.apply (trajL (uParam uBaseData 0) (((120 : ℕ) : ℝ) / 8) - xCkpt_120.toR)‖ ≤ ((542116215 : ℕ) : ℝ) / ONE_R :=
    checkEarlyBlock_sound uBaseData 20 100 xsBlock5 wEarly5 wEarly6 mStart5 528206686 542116215 xCkpt_100 xCkpt_120 (by decide) rfl rfl early_block_5 hE5
  have hE7 : ‖wEarly7.apply (trajL (uParam uBaseData 0) (((140 : ℕ) : ℝ) / 8) - xCkpt_140.toR)‖ ≤ ((543374022 : ℕ) : ℝ) / ONE_R :=
    checkEarlyBlock_sound uBaseData 20 120 xsBlock6 wEarly6 wEarly7 mStart6 542116215 543374022 xCkpt_120 xCkpt_140 (by decide) rfl rfl early_block_6 hE6
  have hE8 : ‖wEarly8.apply (trajL (uParam uBaseData 0) (((164 : ℕ) : ℝ) / 8) - xCkpt_164.toR)‖ ≤ ((543560290 : ℕ) : ℝ) / ONE_R :=
    checkEarlyBlock_sound uBaseData 24 140 xsBlock7 wEarly7 wEarly8 mStart7 543374022 543560290 xCkpt_140 xCkpt_164 (by decide) rfl rfl early_block_7 hE7
  have hE164_plain : ‖trajL (uParam uBaseData 0) (((164 : ℕ) : ℝ) / 8) - xCkpt_164.toR‖ ≤ ((543560290 : ℕ) : ℝ) / ONE_R := by
    simpa [wEarly8, M6.apply_I6] using hE8
  have hZ8 : ‖wLate8.apply (trajL (uParam uBaseData 0) (((164 : ℕ) : ℝ) / 8) - xCkpt_164.toR)‖ ≤ ((95791560760 : ℕ) : ℝ) / ONE_R := by
    have hO := ONE_R_pos
    have h1 := (norm_M6_apply_le wLate8 _).trans (mul_le_mul_of_nonneg_left hE164_plain (by positivity))
    have h2 := h1.trans (mulUp_le (mNorm wLate8) 543560290)
    exact h2.trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.ble_eq.mp handoff_164_ok) ONE_R_pos.le)
  have hLz8 : ∀ p q : Vec6, ‖p‖ ≤ (DELTA_N : ℝ) / ONE_R → ‖q‖ ≤ (DELTA_N : ℝ) / ONE_R →
      ‖wLate8.apply (trajL (uParam uBaseData p) (((164 : ℕ) : ℝ) / 8) - trajL (uParam uBaseData q) (((164 : ℕ) : ℝ) / 8) - vCkpt8.apply (p - q))‖ ≤
        (((0 : ℕ) : ℝ) / ONE_R) * ‖p - q‖ := by
    intro p q _ _
    have hp164 := trajL_eq_of_agree (u1 := uParam uBaseData p) (u2 := uParam uBaseData 0) (m := 164) (by decide)
      (fun j hj => uParam_early uBaseData p hj) (((164 : ℕ) : ℝ) / 8) (right_mem_Icc.mpr (by positivity))
    have hq164 := trajL_eq_of_agree (u1 := uParam uBaseData q) (u2 := uParam uBaseData 0) (m := 164) (by decide)
      (fun j hj => uParam_early uBaseData q hj) (((164 : ℕ) : ℝ) / 8) (right_mem_Icc.mpr (by positivity))
    rw [hp164, hq164, vCkpt8, M6.apply_ZM6]; simp [M6.apply]
  have hL8 : ‖wLate8.apply (trajL (uParam uBaseData 0) (((164 : ℕ) : ℝ) / 8) - xCkpt_164.toR)‖ ≤ ((95791560760 : ℕ) : ℝ) / ONE_R ∧
      (∀ p q : Vec6, ‖p‖ ≤ (DELTA_N : ℝ) / ONE_R → ‖q‖ ≤ (DELTA_N : ℝ) / ONE_R →
        ‖wLate8.apply (trajL (uParam uBaseData p) (((164 : ℕ) : ℝ) / 8) - trajL (uParam uBaseData q) (((164 : ℕ) : ℝ) / 8) - vCkpt8.apply (p - q))‖ ≤
          (((0 : ℕ) : ℝ) / ONE_R) * ‖p - q‖) := ⟨hZ8, hLz8⟩
  have hL9 : ‖wLate9.apply (trajL (uParam uBaseData 0) (((184 : ℕ) : ℝ) / 8) - xCkpt_184.toR)‖ ≤ ((109963796815 : ℕ) : ℝ) / ONE_R ∧
      (∀ p q : Vec6, ‖p‖ ≤ (DELTA_N : ℝ) / ONE_R → ‖q‖ ≤ (DELTA_N : ℝ) / ONE_R →
        ‖wLate9.apply (trajL (uParam uBaseData p) (((184 : ℕ) : ℝ) / 8) - trajL (uParam uBaseData q) (((184 : ℕ) : ℝ) / 8) - vCkpt9.apply (p - q))‖ ≤
          (((784001694517846462226 : ℕ) : ℝ) / ONE_R) * ‖p - q‖) :=
    checkLateBlock_sound uBaseData 20 164 xsBlock8 wLate8 wLate9 mStart8 vCkpt8 vCkpt9 95791560760 109963796815 0 784001694517846462226 xCkpt_164 xCkpt_184 (by decide) rfl rfl late_block_8 hL8.1 hL8.2
  have hL10 : ‖wLate10.apply (trajL (uParam uBaseData 0) (((204 : ℕ) : ℝ) / 8) - xCkpt_204.toR)‖ ≤ ((110114421309 : ℕ) : ℝ) / ONE_R ∧
      (∀ p q : Vec6, ‖p‖ ≤ (DELTA_N : ℝ) / ONE_R → ‖q‖ ≤ (DELTA_N : ℝ) / ONE_R →
        ‖wLate10.apply (trajL (uParam uBaseData p) (((204 : ℕ) : ℝ) / 8) - trajL (uParam uBaseData q) (((204 : ℕ) : ℝ) / 8) - vCkpt10.apply (p - q))‖ ≤
          (((897888758232663468261 : ℕ) : ℝ) / ONE_R) * ‖p - q‖) :=
    checkLateBlock_sound uBaseData 20 184 xsBlock9 wLate9 wLate10 mStart9 vCkpt9 vCkpt10 109963796815 110114421309 784001694517846462226 897888758232663468261 xCkpt_184 xCkpt_204 (by decide) rfl rfl late_block_9 hL9.1 hL9.2
  have hL11 : ‖wLate11.apply (trajL (uParam uBaseData 0) (((224 : ℕ) : ℝ) / 8) - xCkpt_224.toR)‖ ≤ ((110184192669 : ℕ) : ℝ) / ONE_R ∧
      (∀ p q : Vec6, ‖p‖ ≤ (DELTA_N : ℝ) / ONE_R → ‖q‖ ≤ (DELTA_N : ℝ) / ONE_R →
        ‖wLate11.apply (trajL (uParam uBaseData p) (((224 : ℕ) : ℝ) / 8) - trajL (uParam uBaseData q) (((224 : ℕ) : ℝ) / 8) - vCkpt11.apply (p - q))‖ ≤
          (((1134010584583837936164 : ℕ) : ℝ) / ONE_R) * ‖p - q‖) :=
    checkLateBlock_sound uBaseData 20 204 xsBlock10 wLate10 wLate11 mStart10 vCkpt10 vCkpt11 110114421309 110184192669 897888758232663468261 1134010584583837936164 xCkpt_204 xCkpt_224 (by decide) rfl rfl late_block_10 hL10.1 hL10.2
  have hL12 : ‖wLate12.apply (trajL (uParam uBaseData 0) (((244 : ℕ) : ℝ) / 8) - xCkpt_244.toR)‖ ≤ ((110403818711 : ℕ) : ℝ) / ONE_R ∧
      (∀ p q : Vec6, ‖p‖ ≤ (DELTA_N : ℝ) / ONE_R → ‖q‖ ≤ (DELTA_N : ℝ) / ONE_R →
        ‖wLate12.apply (trajL (uParam uBaseData p) (((244 : ℕ) : ℝ) / 8) - trajL (uParam uBaseData q) (((244 : ℕ) : ℝ) / 8) - vCkpt12.apply (p - q))‖ ≤
          (((1734121665837633329470 : ℕ) : ℝ) / ONE_R) * ‖p - q‖) :=
    checkLateBlock_sound uBaseData 20 224 xsBlock11 wLate11 wLate12 mStart11 vCkpt11 vCkpt12 110184192669 110403818711 1134010584583837936164 1734121665837633329470 xCkpt_224 xCkpt_244 (by decide) rfl rfl late_block_11 hL11.1 hL11.2
  have hL13 : ‖wLate13.apply (trajL (uParam uBaseData 0) (((264 : ℕ) : ℝ) / 8) - xCkpt_264.toR)‖ ≤ ((110431212236 : ℕ) : ℝ) / ONE_R ∧
      (∀ p q : Vec6, ‖p‖ ≤ (DELTA_N : ℝ) / ONE_R → ‖q‖ ≤ (DELTA_N : ℝ) / ONE_R →
        ‖wLate13.apply (trajL (uParam uBaseData p) (((264 : ℕ) : ℝ) / 8) - trajL (uParam uBaseData q) (((264 : ℕ) : ℝ) / 8) - vCkpt13.apply (p - q))‖ ≤
          (((1827438440522345211147 : ℕ) : ℝ) / ONE_R) * ‖p - q‖) :=
    checkLateBlock_sound uBaseData 20 244 xsBlock12 wLate12 wLate13 mStart12 vCkpt12 vCkpt13 110403818711 110431212236 1734121665837633329470 1827438440522345211147 xCkpt_244 xCkpt_264 (by decide) rfl rfl late_block_12 hL12.1 hL12.2
  have hL14 : ‖wLate14.apply (trajL (uParam uBaseData 0) (((284 : ℕ) : ℝ) / 8) - xCkpt_284.toR)‖ ≤ ((110433200508 : ℕ) : ℝ) / ONE_R ∧
      (∀ p q : Vec6, ‖p‖ ≤ (DELTA_N : ℝ) / ONE_R → ‖q‖ ≤ (DELTA_N : ℝ) / ONE_R →
        ‖wLate14.apply (trajL (uParam uBaseData p) (((284 : ℕ) : ℝ) / 8) - trajL (uParam uBaseData q) (((284 : ℕ) : ℝ) / 8) - vCkpt14.apply (p - q))‖ ≤
          (((2003773300383130975713 : ℕ) : ℝ) / ONE_R) * ‖p - q‖) :=
    checkLateBlock_sound uBaseData 20 264 xsBlock13 wLate13 wLate14 mStart13 vCkpt13 vCkpt14 110431212236 110433200508 1827438440522345211147 2003773300383130975713 xCkpt_264 xCkpt_284 (by decide) rfl rfl late_block_13 hL13.1 hL13.2
  have hL15 : ‖wLate15.apply (trajL (uParam uBaseData 0) (((304 : ℕ) : ℝ) / 8) - xCkpt_304.toR)‖ ≤ ((110444888176 : ℕ) : ℝ) / ONE_R ∧
      (∀ p q : Vec6, ‖p‖ ≤ (DELTA_N : ℝ) / ONE_R → ‖q‖ ≤ (DELTA_N : ℝ) / ONE_R →
        ‖wLate15.apply (trajL (uParam uBaseData p) (((304 : ℕ) : ℝ) / 8) - trajL (uParam uBaseData q) (((304 : ℕ) : ℝ) / 8) - vCkpt15.apply (p - q))‖ ≤
          (((2484876830301142977439 : ℕ) : ℝ) / ONE_R) * ‖p - q‖) :=
    checkLateBlock_sound uBaseData 20 284 xsBlock14 wLate14 wLate15 mStart14 vCkpt14 vCkpt15 110433200508 110444888176 2003773300383130975713 2484876830301142977439 xCkpt_284 xCkpt_304 (by decide) rfl rfl late_block_14 hL14.1 hL14.2
  have hL16 : ‖wLate16.apply (trajL (uParam uBaseData 0) (((324 : ℕ) : ℝ) / 8) - xCkpt_324.toR)‖ ≤ ((110463510718 : ℕ) : ℝ) / ONE_R ∧
      (∀ p q : Vec6, ‖p‖ ≤ (DELTA_N : ℝ) / ONE_R → ‖q‖ ≤ (DELTA_N : ℝ) / ONE_R →
        ‖wLate16.apply (trajL (uParam uBaseData p) (((324 : ℕ) : ℝ) / 8) - trajL (uParam uBaseData q) (((324 : ℕ) : ℝ) / 8) - vCkpt16.apply (p - q))‖ ≤
          (((3115299032412652936643 : ℕ) : ℝ) / ONE_R) * ‖p - q‖) :=
    checkLateBlock_sound uBaseData 20 304 xsBlock15 wLate15 wLate16 mStart15 vCkpt15 vCkpt16 110444888176 110463510718 2484876830301142977439 3115299032412652936643 xCkpt_304 xCkpt_324 (by decide) rfl rfl late_block_15 hL15.1 hL15.2
  have hL17 : ‖wLate17.apply (trajL (uParam uBaseData 0) (((344 : ℕ) : ℝ) / 8) - xCkpt_344.toR)‖ ≤ ((110463663187 : ℕ) : ℝ) / ONE_R ∧
      (∀ p q : Vec6, ‖p‖ ≤ (DELTA_N : ℝ) / ONE_R → ‖q‖ ≤ (DELTA_N : ℝ) / ONE_R →
        ‖wLate17.apply (trajL (uParam uBaseData p) (((344 : ℕ) : ℝ) / 8) - trajL (uParam uBaseData q) (((344 : ℕ) : ℝ) / 8) - vCkpt17.apply (p - q))‖ ≤
          (((3287432172756001014522 : ℕ) : ℝ) / ONE_R) * ‖p - q‖) :=
    checkLateBlock_sound uBaseData 20 324 xsBlock16 wLate16 wLate17 mStart16 vCkpt16 vCkpt17 110463510718 110463663187 3115299032412652936643 3287432172756001014522 xCkpt_324 xCkpt_344 (by decide) rfl rfl late_block_16 hL16.1 hL16.2
  have hL18 : ‖wLate18.apply (trajL (uParam uBaseData 0) (((364 : ℕ) : ℝ) / 8) - xCkpt_364.toR)‖ ≤ ((110465838300 : ℕ) : ℝ) / ONE_R ∧
      (∀ p q : Vec6, ‖p‖ ≤ (DELTA_N : ℝ) / ONE_R → ‖q‖ ≤ (DELTA_N : ℝ) / ONE_R →
        ‖wLate18.apply (trajL (uParam uBaseData p) (((364 : ℕ) : ℝ) / 8) - trajL (uParam uBaseData q) (((364 : ℕ) : ℝ) / 8) - vCkpt18.apply (p - q))‖ ≤
          (((4089400339907478905742 : ℕ) : ℝ) / ONE_R) * ‖p - q‖) :=
    checkLateBlock_sound uBaseData 20 344 xsBlock17 wLate17 wLate18 mStart17 vCkpt17 vCkpt18 110463663187 110465838300 3287432172756001014522 4089400339907478905742 xCkpt_344 xCkpt_364 (by decide) rfl rfl late_block_17 hL17.1 hL17.2
  have hL19 : ‖wLate19.apply (trajL (uParam uBaseData 0) (((384 : ℕ) : ℝ) / 8) - xCkpt_384.toR)‖ ≤ ((110470146675 : ℕ) : ℝ) / ONE_R ∧
      (∀ p q : Vec6, ‖p‖ ≤ (DELTA_N : ℝ) / ONE_R → ‖q‖ ≤ (DELTA_N : ℝ) / ONE_R →
        ‖wLate19.apply (trajL (uParam uBaseData p) (((384 : ℕ) : ℝ) / 8) - trajL (uParam uBaseData q) (((384 : ℕ) : ℝ) / 8) - vCkpt19.apply (p - q))‖ ≤
          (((5687492961281578241696 : ℕ) : ℝ) / ONE_R) * ‖p - q‖) :=
    checkLateBlock_sound uBaseData 20 364 xsBlock18 wLate18 wLate19 mStart18 vCkpt18 vCkpt19 110465838300 110470146675 4089400339907478905742 5687492961281578241696 xCkpt_364 xCkpt_384 (by decide) rfl rfl late_block_18 hL18.1 hL18.2
  have hL20 : ‖wLate20.apply (trajL (uParam uBaseData 0) (((400 : ℕ) : ℝ) / 8) - xCkpt_400.toR)‖ ≤ ((110471416027 : ℕ) : ℝ) / ONE_R ∧
      (∀ p q : Vec6, ‖p‖ ≤ (DELTA_N : ℝ) / ONE_R → ‖q‖ ≤ (DELTA_N : ℝ) / ONE_R →
        ‖wLate20.apply (trajL (uParam uBaseData p) (((400 : ℕ) : ℝ) / 8) - trajL (uParam uBaseData q) (((400 : ℕ) : ℝ) / 8) - vCkpt20.apply (p - q))‖ ≤
          (((5831421249012597026674 : ℕ) : ℝ) / ONE_R) * ‖p - q‖) :=
    checkLateBlock_sound uBaseData 16 384 xsBlock19 wLate19 wLate20 mStart19 vCkpt19 vCkpt20 110470146675 110471416027 5687492961281578241696 5831421249012597026674 xCkpt_384 xCkpt_400 (by decide) rfl rfl late_block_19 hL19.1 hL19.2
  have h50 : ((400 : ℕ) : ℝ) / 8 = 50 := by norm_num
  have hEndA : ‖trajL (uParam uBaseData 0) 50 - xCkpt_400.toR‖ ≤ ((110471416027 : ℕ) : ℝ) / ONE_R := by
    have h := hL20.1
    rw [h50, wLate20, M6.apply_I6] at h
    exact h
  have hEndB : ∀ p q : Vec6, ‖p‖ ≤ (DELTA_N : ℝ) / ONE_R → ‖q‖ ≤ (DELTA_N : ℝ) / ONE_R →
      ‖trajL (uParam uBaseData p) 50 - trajL (uParam uBaseData q) 50 - vCkpt20.apply (p - q)‖ ≤ (((5831421249012597026674 : ℕ) : ℝ) / ONE_R) * ‖p - q‖ := by
    intro p q hp hq
    have h := hL20.2 p q hp hq
    rw [h50, wLate20, M6.apply_I6] at h
    exact h
  have hball := banach_of_cert uBaseData xCkpt_400 vCkpt20 bMatData 110471416027 5831421249012597026674 hEndA hEndB final_cert_ok
  have hr : (0 : ℝ) < (R_BALL_N : ℝ) / ONE_R := div_pos (by exact_mod_cast (by unfold R_BALL_N ONE_N; decide : 0 < R_BALL_N)) ONE_R_pos
  exact global_of_local_ball hr hball

end ConcreteCert

end MO448773Proof

theorem OMA.solution : type_of% @OMA.S_mo_448773.main :=
  ⟨MO448773Proof.M0, MO448773Proof.force0, MO448773Proof.arm0, MO448773Proof.M0_posDef,
    MO448773Proof.global_controllability⟩
