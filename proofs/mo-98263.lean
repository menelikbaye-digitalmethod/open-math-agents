import OMAStatements.S_mo_98263
import Mathlib

open MeasureTheory FourierTransform in
lemma OMA.W236.norm_fourier_le (g : ℝ → ℂ) (w : ℝ) : ‖𝓕 g w‖ ≤ ∫ x : ℝ, ‖g x‖ := by
  rw [Real.fourier_real_eq]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; funext v
  rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]

open MeasureTheory FourierTransform in
theorem OMA.solution : type_of% @OMA.S_mo_98263.main := by
  intro f hf hd hd' hx R δ M samples hR hnet hM y
  set I1 := ∫ x : ℝ, ‖x • f x‖ with hI1
  set I2 := ∫ x : ℝ, ‖deriv f x‖ with hI2
  have I1nn : 0 ≤ I1 := integral_nonneg (fun _ => norm_nonneg _)
  have hpi : 0 < Real.pi := Real.pi_pos
  -- derivative bound
  have hderiv : ∀ w, HasDerivAt (𝓕 f) (𝓕 (fun x : ℝ => (-2 * Real.pi * Complex.I * x) • f x) w) w :=
    fun w => Real.hasDerivAt_fourier hf hx w
  have hdb : ∀ w, ‖deriv (𝓕 f) w‖ ≤ 2 * Real.pi * I1 := by
    intro w
    rw [(hderiv w).deriv]
    refine (OMA.W236.norm_fourier_le _ w).trans (le_of_eq ?_)
    rw [hI1, ← integral_const_mul]
    congr 1; funext x
    rw [norm_smul, norm_smul]
    simp [Complex.norm_I, abs_of_pos hpi]
    ring
  -- decay bound
  have hdecay : ∀ w, 2 * Real.pi * |w| * ‖𝓕 f w‖ ≤ I2 := by
    intro w
    have h := OMA.W236.norm_fourier_le (deriv f) w
    rw [Real.fourier_deriv hf hd hd'] at h
    refine le_trans (le_of_eq ?_) h
    simp only [norm_smul]
    simp [Complex.norm_I, abs_of_pos hpi]
  by_cases hy : |y| ≤ R
  · obtain ⟨s, hs, hys⟩ := hnet y hy
    apply le_max_of_le_left
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := 𝓕 f) (s := Set.univ)
      (fun w _ => (hderiv w).differentiableAt) (fun w _ => hdb w) convex_univ
      (Set.mem_univ s) (Set.mem_univ y)
    rw [Real.norm_eq_abs] at hmv
    have h1 : ‖𝓕 f y‖ ≤ ‖𝓕 f s‖ + ‖𝓕 f y - 𝓕 f s‖ := by
      have := norm_add_le (𝓕 f s) (𝓕 f y - 𝓕 f s)
      simpa using this
    have h2 : 2 * Real.pi * I1 * |y - s| ≤ 2 * Real.pi * I1 * δ :=
      mul_le_mul_of_nonneg_left hys (by positivity)
    have := hM s hs
    linarith
  · apply le_max_of_le_right
    have hy' : R < |y| := lt_of_not_ge hy
    have h := hdecay y
    rw [le_div_iff₀ (by positivity)]
    have : 2 * Real.pi * R * ‖𝓕 f y‖ ≤ 2 * Real.pi * |y| * ‖𝓕 f y‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left hy'.le (by positivity)
    linarith
