import OMAStatements.S_mo_360112
import Mathlib

open OMA.S_mo_360112

noncomputable def hv15F (z : ℂ) : ℂ :=
  Complex.exp (((1:ℝ)/10 : ℝ) * z - ((1:ℝ)/20 : ℝ) * z ^ 2)

lemma hv15_hd (z : ℂ) : HasDerivAt hv15F
    (hv15F z * (((1:ℝ)/10 : ℝ) - 2 * ((1:ℝ)/20 : ℝ) * z)) z := by
  have h : HasDerivAt (fun z : ℂ => (((1:ℝ)/10 : ℝ) : ℂ) * z - (((1:ℝ)/20 : ℝ) : ℂ) * z ^ 2)
      (((1:ℝ)/10 : ℝ) - 2 * ((1:ℝ)/20 : ℝ) * z) z := by
    have h1 := (hasDerivAt_id z).const_mul (((1:ℝ)/10 : ℝ) : ℂ)
    have h2 := (hasDerivAt_pow 2 z).const_mul (((1:ℝ)/20 : ℝ) : ℂ)
    refine (h1.sub h2).congr_deriv ?_
    simp; ring
  exact h.cexp

lemma hv15_deriv (z : ℂ) : deriv hv15F z = hv15F z * (((1:ℝ)/10 : ℝ) - 2 * ((1:ℝ)/20 : ℝ) * z) :=
  (hv15_hd z).deriv

lemma hv15_E (θ : ℝ) : (E θ).re = Real.cos θ ∧ (E θ).im = Real.sin θ := by
  unfold E
  exact ⟨Complex.exp_ofReal_mul_I_re θ, Complex.exp_ofReal_mul_I_im θ⟩

lemma hv15_w (θ : ℝ) : E θ * deriv hv15F (E θ) / hv15F (E θ)
    = E θ * (((1:ℝ)/10 : ℝ) - 2 * ((1:ℝ)/20 : ℝ) * E θ) := by
  rw [hv15_deriv]
  have : hv15F (E θ) ≠ 0 := Complex.exp_ne_zero _
  field_simp

lemma hv15_norm (z : ℂ) : ‖hv15F z‖ = Real.exp (z.re / 10 - (z.re ^ 2 - z.im ^ 2) / 20) := by
  unfold hv15F
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, sq]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360112.main) := by
  intro h
  have hc3 := Real.cos_pi_div_three
  have hs3 : Real.sin (Real.pi / 3) ^ 2 = 3 / 4 := by
    have := Real.sin_sq_add_cos_sq (Real.pi / 3)
    rw [hc3] at this; linarith
  obtain ⟨x0, y0⟩ := hv15_E (Real.pi / 3)
  have key := h hv15F (Real.pi / 3) (9 / 80) ⟨2, by norm_num,
      fun z _ => (hv15_hd z).differentiableAt.differentiableWithinAt⟩
    (fun z _ => Complex.exp_ne_zero _) ?_ (by norm_num) ?_ ?_ ?_ Real.pi
  · -- conclusion fails at θ = π
    rw [show E Real.pi = -1 from Complex.exp_pi_mul_I, hv15_deriv, norm_mul, hv15_norm, hv15_norm,
      x0, y0, hc3] at key
    have e1 : ‖((((1:ℝ)/10 : ℝ) : ℂ) - 2 * (((1:ℝ)/20 : ℝ) : ℂ) * (-1 : ℂ))‖ = 1 / 5 := by
      have : ((((1:ℝ)/10 : ℝ) : ℂ) - 2 * (((1:ℝ)/20 : ℝ) : ℂ) * (-1 : ℂ)) = ((1/5 : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    rw [e1, hs3] at key
    norm_num at key
    have hb : Real.exp (9 / 40) < 16 / 9 := by
      have := Real.exp_bound_div_one_sub_of_interval' (x := 9 / 40) (by norm_num) (by norm_num)
      linarith [show (1:ℝ) / (1 - 9 / 40) < 16 / 9 by norm_num]
    have e2 : Real.exp (3 / 40) = Real.exp (-3 / 20) * Real.exp (9 / 40) := by
      rw [← Real.exp_add]; norm_num
    rw [e2] at key
    have hp := Real.exp_pos (-3 / 20)
    nlinarith
  · intro θ
    rw [hv15_norm, hv15_norm, x0, y0, (hv15_E θ).1, (hv15_E θ).2, hc3, hs3]
    apply Real.exp_le_exp.mpr
    have := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_nonneg (Real.cos θ - 1 / 2)]
  · rw [hv15_w]
    simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, x0, y0, hc3]
    norm_num
    ring
  · rw [hv15_w]
    simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, x0, y0, hc3]
    norm_num
    positivity
  · intro θ
    rw [hv15_w]
    obtain ⟨xc, yc⟩ := hv15_E θ
    simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, xc, yc]
    norm_num
    have := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_nonneg (Real.cos θ - 1 / 4)]
