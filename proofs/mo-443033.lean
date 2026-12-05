import OMAStatements.S_mo_443033

namespace OMA.S_mo_443033_Disproof

open Matrix Real

private def B0 : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

private def cToMat : ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun z := !![z.re, -z.im; z.im, z.re]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [add_comm]
  commutes' r := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one]

private lemma cToMat_exp (z : ℂ) :
    cToMat (NormedSpace.exp z) = NormedSpace.exp (cToMat z) := by
  have hc : Continuous cToMat := cToMat.toLinearMap.continuous_of_finiteDimensional
  have h1 : HasSum (fun n : ℕ => ((n.factorial : ℚ)⁻¹) • z ^ n) (NormedSpace.exp z) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) z
  have h2 : HasSum (fun n : ℕ => cToMat (((n.factorial : ℚ)⁻¹) • z ^ n))
      (cToMat (NormedSpace.exp z)) :=
    h1.map cToMat.toLinearMap.toAddMonoidHom hc
  have h2' : HasSum (fun n : ℕ => ((n.factorial : ℚ)⁻¹) • (cToMat z) ^ n)
      (cToMat (NormedSpace.exp z)) := by
    have heq : (fun n : ℕ => ((n.factorial : ℚ)⁻¹) • (cToMat z) ^ n) =
        (fun n : ℕ => cToMat (((n.factorial : ℚ)⁻¹) • z ^ n)) := by
      funext n
      rw [map_rat_smul, map_pow]
    rw [heq]
    exact h2
  conv_rhs => rw [NormedSpace.exp_eq_tsum_rat]
  exact h2'.tsum_eq.symm

private lemma normedSpace_exp_eq_complex_exp (z : ℂ) :
    NormedSpace.exp z = Complex.exp z := by
  have hlim : Filter.Tendsto (fun n => ∑ m ∈ Finset.range n, z ^ m / m.factorial)
      Filter.atTop (nhds (Complex.exp z)) := by
    rw [Complex.exp, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := CauSeq.equiv_lim (Complex.exp' z) ε hε
    exact ⟨N, fun n hn => by rw [dist_eq_norm]; exact hN n hn⟩
  rw [NormedSpace.exp_eq_tsum_div]
  exact tendsto_nhds_unique (NormedSpace.expSeries_div_summable z).hasSum.tendsto_sum_nat hlim

private lemma exp_neg_smul_B0 (r : ℝ) :
    NormedSpace.exp (-(r) • B0) = !![Real.cos r, Real.sin r; -Real.sin r, Real.cos r] := by
  have harg : cToMat (-(r : ℂ) * Complex.I) = -(r) • B0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cToMat, B0]
  rw [← harg, ← cToMat_exp, normedSpace_exp_eq_complex_exp]
  have hcexp : Complex.exp (-(r : ℂ) * Complex.I) =
      Complex.cos (-r) + Complex.sin (-r) * Complex.I := by
    simpa [neg_mul] using Complex.exp_mul_I (-(r : ℂ))
  rw [hcexp]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cToMat, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im]

private lemma exp_neg_smul_B0_transpose (r : ℝ) :
    NormedSpace.exp (-(r) • B0.transpose) =
      !![Real.cos r, -Real.sin r; Real.sin r, Real.cos r] := by
  have htr : B0.transpose = -B0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B0]
  rw [htr, smul_neg, neg_smul, neg_neg]
  have h := exp_neg_smul_B0 (-r)
  simpa [Real.cos_neg, Real.sin_neg] using h

private lemma sq_rpow_half {a : ℝ} (ha : 0 ≤ a) : (a ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
  norm_num

private lemma B0_add_transpose_posSemidef : (B0 + B0.transpose).PosSemidef := by
  have h : B0 + B0.transpose = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B0]
  rw [h]
  exact Matrix.PosSemidef.zero

private lemma cos_three_pi_div_two : Real.cos (3 * (Real.pi / 2)) = 0 := by
  have h : 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi := by ring
  rw [h, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]

private lemma sin_three_pi_div_two : Real.sin (3 * (Real.pi / 2)) = -1 := by
  have h : 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi := by ring
  rw [h, Real.sin_add_pi, Real.sin_pi_div_two]

private lemma cos_five_pi_div_two : Real.cos (5 * (Real.pi / 2)) = 0 := by
  have h : 5 * (Real.pi / 2) = Real.pi / 2 + 2 * Real.pi := by ring
  rw [h, Real.cos_add_two_pi, Real.cos_pi_div_two]

private lemma sin_five_pi_div_two : Real.sin (5 * (Real.pi / 2)) = 1 := by
  have h : 5 * (Real.pi / 2) = Real.pi / 2 + 2 * Real.pi := by ring
  rw [h, Real.sin_add_two_pi, Real.sin_pi_div_two]

end OMA.S_mo_443033_Disproof

open OMA.S_mo_443033 OMA.S_mo_443033_Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443033.main) := by
  intro hmain
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  set c : ℝ := (Real.pi / 2) ^ 2
  have hc : 0 < c := by positivity
  let t : Fin 3 → ℝ := ![0, 9 * c, 25 * c]
  let x : Fin 3 → Fin 2 → ℝ := ![![1, 0], ![0, -1], ![0, 1]]
  have hnn := hmain 2 (by norm_num) B0 (1 / 2) (by norm_num) (by norm_num)
    B0_add_transpose_posSemidef 3 t x
  have h01_lt : t 0 < t 1 := by simp [t]; linarith
  have h12_lt : t 1 < t 2 := by simp [t]; linarith
  have h02_lt : t 0 < t 2 := by simp [t]; linarith
  have hd10 : |t 1 - t 0| ^ (1 / 2 : ℝ) = 3 * (Real.pi / 2) := by
    have h1 : |t 1 - t 0| = (3 * (Real.pi / 2)) ^ (2 : ℕ) := by
      simp only [t, c, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
      rw [abs_of_nonneg (by positivity)]
      ring
    rw [h1, sq_rpow_half (by positivity)]
  have hd01 : |t 0 - t 1| ^ (1 / 2 : ℝ) = 3 * (Real.pi / 2) := by
    rw [abs_sub_comm]; exact hd10
  have hd21 : |t 2 - t 1| ^ (1 / 2 : ℝ) = 2 * Real.pi := by
    have h1 : |t 2 - t 1| = (2 * Real.pi) ^ (2 : ℕ) := by
      simp only [t, c, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.tail_cons, Matrix.head_cons]
      rw [show (25 * (Real.pi / 2) ^ 2 - 9 * (Real.pi / 2) ^ 2 : ℝ) = (2 * Real.pi) ^ 2 by ring]
      rw [abs_of_nonneg (by positivity)]
    rw [h1, sq_rpow_half (by positivity)]
  have hd12 : |t 1 - t 2| ^ (1 / 2 : ℝ) = 2 * Real.pi := by
    rw [abs_sub_comm]; exact hd21
  have hd20 : |t 2 - t 0| ^ (1 / 2 : ℝ) = 5 * (Real.pi / 2) := by
    have h1 : |t 2 - t 0| = (5 * (Real.pi / 2)) ^ (2 : ℕ) := by
      simp only [t, c, Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.tail_cons, Matrix.head_cons,
        sub_zero]
      rw [abs_of_nonneg (by positivity)]
      ring
    rw [h1, sq_rpow_half (by positivity)]
  have hd02 : |t 0 - t 2| ^ (1 / 2 : ℝ) = 5 * (Real.pi / 2) := by
    rw [abs_sub_comm]; exact hd20
  have hk00 : kernel B0 (1 / 2) (t 0) (t 0) = 1 := by simp [kernel]
  have hk11 : kernel B0 (1 / 2) (t 1) (t 1) = 1 := by simp [kernel]
  have hk22 : kernel B0 (1 / 2) (t 2) (t 2) = 1 := by simp [kernel]
  have hk10 : kernel B0 (1 / 2) (t 1) (t 0) = !![0, -1; 1, 0] := by
    rw [kernel, if_neg (ne_of_gt h01_lt), if_pos h01_lt, hd10, exp_neg_smul_B0,
      cos_three_pi_div_two, sin_three_pi_div_two]
    norm_num
  have hk01 : kernel B0 (1 / 2) (t 0) (t 1) = !![0, 1; -1, 0] := by
    rw [kernel, if_neg (ne_of_lt h01_lt), if_neg (not_lt.mpr (le_of_lt h01_lt)), hd01,
      exp_neg_smul_B0_transpose, cos_three_pi_div_two, sin_three_pi_div_two]
    norm_num
  have hk21 : kernel B0 (1 / 2) (t 2) (t 1) = !![1, 0; 0, 1] := by
    rw [kernel, if_neg (ne_of_gt h12_lt), if_pos h12_lt, hd21, exp_neg_smul_B0,
      Real.cos_two_pi, Real.sin_two_pi]
    norm_num
  have hk12 : kernel B0 (1 / 2) (t 1) (t 2) = !![1, 0; 0, 1] := by
    rw [kernel, if_neg (ne_of_lt h12_lt), if_neg (not_lt.mpr (le_of_lt h12_lt)), hd12,
      exp_neg_smul_B0_transpose, Real.cos_two_pi, Real.sin_two_pi]
    norm_num
  have hk20 : kernel B0 (1 / 2) (t 2) (t 0) = !![0, 1; -1, 0] := by
    rw [kernel, if_neg (ne_of_gt h02_lt), if_pos h02_lt, hd20, exp_neg_smul_B0,
      cos_five_pi_div_two, sin_five_pi_div_two]
  have hk02 : kernel B0 (1 / 2) (t 0) (t 2) = !![0, -1; 1, 0] := by
    rw [kernel, if_neg (ne_of_lt h02_lt), if_neg (not_lt.mpr (le_of_lt h02_lt)), hd02,
      exp_neg_smul_B0_transpose, cos_five_pi_div_two, sin_five_pi_div_two]
  simp only [Fin.sum_univ_three, hk00, hk11, hk22, hk10, hk01, hk21, hk12, hk20, hk02] at hnn
  simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hnn
  norm_num at hnn
