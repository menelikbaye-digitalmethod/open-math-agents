import FormalConjectures.GreensOpenProblems.«42»

/-! One-dimensional Cohn-Elkies certificate via the tent function `max 0 (2 - |x|)`. -/

open Real Complex MeasureTheory
open scoped Real EuclideanGeometry FourierTransform Convolution

theorem OMA.solution : type_of% @Green42.green_42.variants.dimension_one := by
  classical
  let b : ℝ → ℂ := (Set.Icc (-1 : ℝ) 1).indicator fun _ => 1
  let g (x : ℝ) : ℝ := max 0 (2 - |x|)
  have hb : Integrable b :=
    (integrableOn_const isCompact_Icc.measure_ne_top).integrable_indicator measurableSet_Icc
  have hconv : (fun x => (g x : ℂ)) = b ⋆[ContinuousLinearMap.mul ℂ ℂ] b := by
    ext x
    have hi : (fun y => b y * b (x - y)) =
        (Set.Icc (max (-1) (x - 1)) (min 1 (x + 1))).indicator fun _ => 1 := by
      ext y
      simp only [b, Set.indicator_apply, Set.mem_Icc, max_le_iff, le_min_iff]
      split_ifs <;> try simp_all
      all_goals linarith
    rw [convolution_mul, hi, integral_indicator measurableSet_Icc, setIntegral_const,
      volume_real_Icc, real_smul, mul_one]
    congr 1
    rcases le_total 0 x with h | h <;>
      simp [g, abs_of_nonneg, abs_of_nonpos, max_def, *] <;> split_ifs <;> linarith
  have hbf (t : ℝ) : 𝓕 b t = ((2 * sinc (-2 * π * t) : ℝ) : ℂ) := by
    rw [fourier_eq']
    have hi : (fun x : ℝ => exp (↑(-2 * π * inner ℝ x t) * I) • b x) =
        (Set.Icc (-1 : ℝ) 1).indicator (fun x => exp (↑(-2 * π * t * x) * I)) := by
      ext x
      by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
      · simp only [b, Set.indicator_of_mem hx, smul_eq_mul, mul_one, Real.inner_apply]; ring_nf
      · simp [b, hx]
    rw [hi, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    by_cases ht : t = 0
    · norm_num [ht, sinc_zero]
    · have hk : -2 * π * t ≠ 0 := by simp [pi_ne_zero, ht]
      rw [intervalIntegral.integral_comp_mul_left (fun r : ℝ => exp ((r : ℂ) * I)) hk,
        mul_neg_one, mul_one, integral_exp_mul_I_eq_sinc, real_smul]
      have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht
      have hpc : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
      push_cast
      field_simp [htc, hpc]
  have hgf (t : ℝ) : Green42.fHat g t = (2 * sinc (-2 * π * t)) ^ 2 := by
    rw [Green42.fHat, hconv, fourier_mul_convolution_eq hb hb, hbf, ← ofReal_mul, ofReal_re, sq]
  let e : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
    { toFun x := x 0
      invFun y := WithLp.toLp 2 fun _ => y
      left_inv x := by ext i; fin_cases i; rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      norm_map' x := by simp [EuclideanSpace.norm_eq, sqrt_sq_eq_abs]; rfl }
  have hHat (t) : Green42.fHat (g ∘ e) t = Green42.fHat g (e t) := by
    unfold Green42.fHat
    change (𝓕 ((fun x => (g x : ℂ)) ∘ e) t).re = _
    rw [fourier_comp_linearIsometry]
  have hnorm (x) : |e x| = ‖x‖ := by rw [← norm_eq_abs, e.norm_map]
  have h0 : (g ∘ e) 0 = 2 := by simp [g]
  have hh0 : Green42.fHat (g ∘ e) 0 = 4 := by simp [hHat, hgf, sinc_zero]; norm_num
  refine ⟨g ∘ e, ⟨⟨(by unfold g; fun_prop : Continuous g).comp e.continuous, 16, by norm_num, 1,
    by norm_num, fun x => ?_, fun t => ?_⟩, fun x y h => by simp [g, hnorm, h],
    fun x hx => by simp [g, hnorm]; linarith, fun t => by rw [hHat, hgf]; positivity,
    by rw [hh0]; norm_num, by rw [h0]; norm_num⟩, by rw [h0, hh0]; norm_num⟩
  · dsimp [g]
    rw [hnorm, finrank_euclideanSpace_fin, Nat.cast_one, one_add_one_eq_two, rpow_two,
      abs_of_nonneg (le_max_left _ _), max_le_iff]
    exact ⟨by positivity, (le_div_iff₀ (by positivity)).2 <| by
      nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]⟩
  · rw [hHat, hgf, finrank_euclideanSpace_fin, Nat.cast_one, one_add_one_eq_two, rpow_two,
      abs_of_nonneg (sq_nonneg _), le_div_iff₀ (by positivity)]
    set u := -2 * π * e t
    have hsu : |sinc u| * |u| ≤ 1 := by
      by_cases hu : u = 0
      · simp [hu]
      · rw [sinc_of_ne_zero hu, abs_div, div_mul_cancel₀ _ (abs_ne_zero.2 hu)]; exact abs_sin_le_one u
    have htu : ‖t‖ ≤ |u| := by
      rw [← hnorm, abs_mul, abs_mul, abs_neg]
      norm_num [abs_of_pos pi_pos]
      nlinarith [pi_gt_three, abs_nonneg (e t)]
    have hs : |sinc u| * (1 + ‖t‖) ≤ 2 := by nlinarith [abs_sinc_le_one u, abs_nonneg (sinc u)]
    have hnn : 0 ≤ |sinc u| * (1 + ‖t‖) := by positivity
    calc (2 * sinc u) ^ 2 * (1 + ‖t‖) ^ 2
        = 4 * (|sinc u| * (1 + ‖t‖)) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]; ring
      _ ≤ 16 := by nlinarith
