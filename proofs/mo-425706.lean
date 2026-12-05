import OMAStatements.S_mo_425706

open MeasureTheory Filter Topology Complex Set
open scoped FourierTransform NNReal ENNReal

namespace OMA.P_mo_425706

private lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ => Real.exp (-c * |x|)) := by
  have h1 : IntegrableOn (fun x : ℝ => Real.exp (-c * x)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0
  have h2 : IntegrableOn (fun x : ℝ => Real.exp (c * x)) (Iic 0) :=
    integrableOn_exp_mul_Iic hc 0
  have h1' : IntegrableOn (fun x : ℝ => Real.exp (-c * |x|)) (Ioi 0) := by
    refine h1.congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [abs_of_pos hx]
  have h2' : IntegrableOn (fun x : ℝ => Real.exp (-c * |x|)) (Iic 0) := by
    refine h2.congr_fun (fun x hx => ?_) measurableSet_Iic
    rw [abs_of_nonpos hx]; ring_nf
  simpa [Iic_union_Ioi] using h2'.union h1'

private lemma entire_exp_decay_eq_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {M K a b : ℝ} (_hM : 0 < M) (hK : 0 < K) (ha : 0 < a) (hb : 0 < b)
    (h_exp : ∀ z : ℂ, ‖F z‖ ≤ M * Real.exp (K * ‖z‖))
    (h_real : ∀ τ : ℝ, ‖F τ‖ ≤ a * Real.exp (-b * |τ|)) :
    ∀ z : ℂ, F z = 0 := by
  let C₁ : ℝ := max a M
  have h_quad : ∀ z : ℂ, ‖F z‖ ≤ C₁ * Real.exp (K * |z.im| - b * |z.re|) := by
    have h_bd : ∀ (s₁ s₂ : ℝ), |s₁| = 1 → |s₂| = 1 →
        ∀ w : ℂ, 0 ≤ s₁ * w.re → 0 ≤ s₂ * w.im →
          ‖Complex.exp ((s₁ * b + s₂ * K * Complex.I) * w) * F w‖ ≤
            M * Real.exp ((b + K) * ‖w‖) := by
      intro s₁ s₂ hs₁ hs₂ w hre him
      have hre_w : ((↑s₁ * ↑b + ↑s₂ * ↑K * Complex.I) * w).re =
          b * (s₁ * w.re) - K * (s₂ * w.im) := by
        simp [add_mul, mul_assoc]; ring
      rw [norm_mul, norm_exp, hre_w]
      have hw1 : s₁ * w.re = |w.re| := by rw [← abs_of_nonneg hre, abs_mul, hs₁, one_mul]
      have h1 : b * (s₁ * w.re) - K * (s₂ * w.im) ≤ b * ‖w‖ := by
        rw [hw1]
        nlinarith [Complex.abs_re_le_norm w]
      calc
        Real.exp (b * (s₁ * w.re) - K * (s₂ * w.im)) * ‖F w‖
            ≤ Real.exp (b * ‖w‖) * (M * Real.exp (K * ‖w‖)) :=
          mul_le_mul (Real.exp_le_exp.mpr h1) (h_exp w) (norm_nonneg _) (Real.exp_pos _).le
        _ = M * Real.exp ((b + K) * ‖w‖) := by rw [mul_left_comm, ← Real.exp_add]; ring_nf
    have h_ax_re : ∀ (s₁ s₂ : ℝ), |s₁| = 1 → ∀ x : ℝ, 0 ≤ s₁ * x →
        ‖Complex.exp ((s₁ * b + s₂ * K * Complex.I) * (x : ℂ)) * F x‖ ≤ C₁ := by
      intro s₁ s₂ hs₁ x hx
      have hre_x : ((↑s₁ * ↑b + ↑s₂ * ↑K * Complex.I) * (x : ℂ)).re = b * (s₁ * x) := by
        simp [add_mul, mul_assoc]; ring
      rw [norm_mul, norm_exp, hre_x]
      have hx1 : s₁ * x = |x| := by rw [← abs_of_nonneg hx, abs_mul, hs₁, one_mul]
      rw [hx1]
      calc
        Real.exp (b * |x|) * ‖F x‖
            ≤ Real.exp (b * |x|) * (a * Real.exp (-b * |x|)) :=
          mul_le_mul_of_nonneg_left (h_real x) (Real.exp_pos _).le
        _ = a := by rw [mul_left_comm, ← Real.exp_add]; simp
        _ ≤ C₁ := le_max_left a M
    have h_ax_im : ∀ (s₁ s₂ : ℝ), |s₂| = 1 → ∀ y : ℝ, 0 ≤ s₂ * y →
        ‖Complex.exp ((s₁ * b + s₂ * K * Complex.I) * ((y : ℂ) * Complex.I)) *
            F ((y : ℂ) * Complex.I)‖ ≤ C₁ := by
      intro s₁ s₂ hs₂ y hy
      have hre_y : ((↑s₁ * ↑b + ↑s₂ * ↑K * Complex.I) * ((y : ℂ) * Complex.I)).re =
          -K * (s₂ * y) := by
        simp [add_mul, mul_assoc]; ring
      rw [norm_mul, norm_exp, hre_y]
      have hy1 : s₂ * y = |y| := by rw [← abs_of_nonneg hy, abs_mul, hs₂, one_mul]
      have hy_norm : ‖(y : ℂ) * Complex.I‖ = |y| := by simp
      rw [hy1]
      calc
        Real.exp (-K * |y|) * ‖F ((y : ℂ) * Complex.I)‖
            ≤ Real.exp (-K * |y|) * (M * Real.exp (K * ‖(y : ℂ) * Complex.I‖)) :=
          mul_le_mul_of_nonneg_left (h_exp _) (Real.exp_pos _).le
        _ = M := by rw [hy_norm, mul_left_comm, ← Real.exp_add]; simp
        _ ≤ C₁ := le_max_right a M
    have h_wrap : ∀ (s₁ s₂ : ℝ) (z : ℂ), |s₁| = 1 → |s₂| = 1 →
        0 ≤ s₁ * z.re → 0 ≤ s₂ * z.im →
        ‖Complex.exp ((s₁ * b + s₂ * K * Complex.I) * z) * F z‖ ≤ C₁ →
        ‖F z‖ ≤ C₁ * Real.exp (K * |z.im| - b * |z.re|) := by
      intro s₁ s₂ z hs₁ hs₂ hre him hz
      have hre_z : ((↑s₁ * ↑b + ↑s₂ * ↑K * Complex.I) * z).re =
          b * (s₁ * z.re) - K * (s₂ * z.im) := by
        simp [add_mul, mul_assoc]; ring
      simp only [norm_mul, norm_exp, hre_z] at hz
      have h1 : s₁ * z.re = |z.re| := by rw [← abs_of_nonneg hre, abs_mul, hs₁, one_mul]
      have h2 : s₂ * z.im = |z.im| := by rw [← abs_of_nonneg him, abs_mul, hs₂, one_mul]
      rw [h1, h2] at hz
      have hmul := mul_le_mul_of_nonneg_left hz (Real.exp_pos (K * |z.im| - b * |z.re|)).le
      rw [← mul_assoc, ← Real.exp_add,
        show K * |z.im| - b * |z.re| + (b * |z.re| - K * |z.im|) = 0 by ring,
        Real.exp_zero, one_mul] at hmul
      linarith
    intro z
    rcases le_total 0 z.re with hre | hre <;> rcases le_total 0 z.im with him | him
    · refine h_wrap 1 1 z (by simp) (by simp) (by linarith) (by linarith) ?_
      refine PhragmenLindelof.quadrant_I
        (f := fun w => Complex.exp (((1 : ℝ) * b + (1 : ℝ) * K * Complex.I) * w) * F w)
        ((differentiable_id.const_mul _).cexp.mul hF).diffContOnCl ?_
        (fun x hx => h_ax_re 1 1 (by simp) x (by linarith))
        (fun y hy => h_ax_im 1 1 (by simp) y (by linarith)) hre him
      refine ⟨1, one_lt_two, b + K, Asymptotics.IsBigO.of_bound M ?_⟩
      filter_upwards [eventually_inf_principal.mpr (Eventually.of_forall
        fun w (hw : w ∈ Ioi (0 : ℝ) ×ℂ Ioi (0 : ℝ)) => hw)] with w hw
      simp only [Complex.mem_reProdIm, mem_Ioi] at hw
      simpa [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_one] using
        h_bd 1 1 (by simp) (by simp) w (by linarith [hw.1]) (by linarith [hw.2])
    · refine h_wrap 1 (-1) z (by simp) (by simp) (by linarith) (by linarith) ?_
      refine PhragmenLindelof.quadrant_IV
        (f := fun w => Complex.exp (((1 : ℝ) * b + (-1 : ℝ) * K * Complex.I) * w) * F w)
        ((differentiable_id.const_mul _).cexp.mul hF).diffContOnCl ?_
        (fun x hx => h_ax_re 1 (-1) (by simp) x (by linarith))
        (fun y hy => h_ax_im 1 (-1) (by simp) y (by linarith)) hre him
      refine ⟨1, one_lt_two, b + K, Asymptotics.IsBigO.of_bound M ?_⟩
      filter_upwards [eventually_inf_principal.mpr (Eventually.of_forall
        fun w (hw : w ∈ Ioi (0 : ℝ) ×ℂ Iio (0 : ℝ)) => hw)] with w hw
      simp only [Complex.mem_reProdIm, mem_Ioi, mem_Iio] at hw
      simpa [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_one] using
        h_bd 1 (-1) (by simp) (by simp) w (by linarith [hw.1]) (by linarith [hw.2])
    · refine h_wrap (-1) 1 z (by simp) (by simp) (by linarith) (by linarith) ?_
      refine PhragmenLindelof.quadrant_II
        (f := fun w => Complex.exp (((-1 : ℝ) * b + (1 : ℝ) * K * Complex.I) * w) * F w)
        ((differentiable_id.const_mul _).cexp.mul hF).diffContOnCl ?_
        (fun x hx => h_ax_re (-1) 1 (by simp) x (by linarith))
        (fun y hy => h_ax_im (-1) 1 (by simp) y (by linarith)) hre him
      refine ⟨1, one_lt_two, b + K, Asymptotics.IsBigO.of_bound M ?_⟩
      filter_upwards [eventually_inf_principal.mpr (Eventually.of_forall
        fun w (hw : w ∈ Iio (0 : ℝ) ×ℂ Ioi (0 : ℝ)) => hw)] with w hw
      simp only [Complex.mem_reProdIm, mem_Iio, mem_Ioi] at hw
      simpa [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_one] using
        h_bd (-1) 1 (by simp) (by simp) w (by linarith [hw.1]) (by linarith [hw.2])
    · refine h_wrap (-1) (-1) z (by simp) (by simp) (by linarith) (by linarith) ?_
      refine PhragmenLindelof.quadrant_III
        (f := fun w => Complex.exp (((-1 : ℝ) * b + (-1 : ℝ) * K * Complex.I) * w) * F w)
        ((differentiable_id.const_mul _).cexp.mul hF).diffContOnCl ?_
        (fun x hx => h_ax_re (-1) (-1) (by simp) x (by linarith))
        (fun y hy => h_ax_im (-1) (-1) (by simp) y (by linarith)) hre him
      refine ⟨1, one_lt_two, b + K, Asymptotics.IsBigO.of_bound M ?_⟩
      filter_upwards [eventually_inf_principal.mpr (Eventually.of_forall
        fun w (hw : w ∈ Iio (0 : ℝ) ×ℂ Iio (0 : ℝ)) => hw)] with w hw
      simp only [Complex.mem_reProdIm, mem_Iio] at hw
      simpa [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_one] using
        h_bd (-1) (-1) (by simp) (by simp) w (by linarith [hw.1]) (by linarith [hw.2])
  let G : ℂ → ℂ := fun ξ => ∫ x : ℝ, F x * Complex.exp (-Complex.I * ξ * x)
  let S : Set ℂ := {ξ : ℂ | |ξ.im| < b}
  have hS_open : IsOpen S := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hS_conv : Convex ℝ S := by
    intro ξ₁ h₁ ξ₂ h₂ u v hu hv huv
    simp only [S, mem_ofPred_eq, add_im, real_smul, mul_im, ofReal_re, ofReal_im,
      zero_mul, add_zero] at h₁ h₂ ⊢
    calc
      |u * ξ₁.im + v * ξ₂.im|
          ≤ |u * ξ₁.im| + |v * ξ₂.im| := abs_add_le _ _
      _ = u * |ξ₁.im| + v * |ξ₂.im| := by rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
      _ < u * b + v * b := by
        rcases eq_or_lt_of_le hu with rfl | hu'
        · have hv1 : v = 1 := by linarith
          simp [hv1, h₂]
        · have : u * |ξ₁.im| < u * b := mul_lt_mul_of_pos_left h₁ hu'
          have : v * |ξ₂.im| ≤ v * b := mul_le_mul_of_nonneg_left h₂.le hv
          linarith
      _ = b := by rw [← add_mul, huv, one_mul]
  have hG_int : ∀ ξ ∈ S, Integrable (fun x : ℝ => F x * Complex.exp (-Complex.I * ξ * x)) := by
    intro ξ hξ
    have hc : 0 < b - |ξ.im| := sub_pos.mpr hξ
    refine ((integrable_exp_neg_mul_abs hc).const_mul a).mono' ?_ ?_
    · exact ((hF.continuous.comp continuous_ofReal).mul
        (((continuous_const.mul continuous_ofReal).cexp))).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      have hre : (-Complex.I * ξ * (x : ℂ)).re = ξ.im * x := by
        simp [mul_assoc]
      rw [norm_mul, norm_exp, hre]
      have h_im_x : ξ.im * x ≤ |ξ.im| * |x| := (le_abs_self _).trans_eq (abs_mul _ _)
      calc
        ‖F x‖ * Real.exp (ξ.im * x)
            ≤ (a * Real.exp (-b * |x|)) * Real.exp (|ξ.im| * |x|) :=
          mul_le_mul (h_real x) (Real.exp_le_exp.mpr h_im_x) (Real.exp_pos _).le (by positivity)
        _ = a * Real.exp (-(b - |ξ.im|) * |x|) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
  have hG_diff : DifferentiableOn ℂ G S := by
    intro ξ₀ hξ₀
    let r : ℝ := (b - |ξ₀.im|) / 2
    have hr : 0 < r := half_pos (sub_pos.mpr hξ₀)
    have h_meas : ∀ᶠ ξ in 𝓝 ξ₀,
        AEStronglyMeasurable (fun x : ℝ => F x * Complex.exp (-Complex.I * ξ * x)) volume :=
      Eventually.of_forall fun ξ =>
        ((hF.continuous.comp continuous_ofReal).mul
          ((continuous_const.mul continuous_ofReal).cexp)).aestronglyMeasurable
    have h_deriv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds ξ₀ hr) h_meas (hG_int ξ₀ hξ₀)
      (F' := fun ξ (x : ℝ) => F x * (-Complex.I * x * Complex.exp (-Complex.I * ξ * x)))
      (bound := fun x : ℝ => (a * (2 / r)) * Real.exp (-(r / 2) * |x|))
      (((hF.continuous.comp continuous_ofReal).mul
        ((continuous_const.mul continuous_ofReal).mul
          ((continuous_const.mul continuous_ofReal).cexp))).aestronglyMeasurable)
      (Eventually.of_forall fun x ξ hξ => ?_)
      ((integrable_exp_neg_mul_abs (half_pos hr)).const_mul (a * (2 / r)))
      (Eventually.of_forall fun x ξ _ => ?_)
    · exact h_deriv.2.differentiableAt.differentiableWithinAt
    · have him : |ξ.im| ≤ |ξ₀.im| + r := by
        have h1 : |ξ.im - ξ₀.im| ≤ ‖ξ - ξ₀‖ := Complex.abs_im_le_norm (ξ - ξ₀)
        have h2 : ‖ξ - ξ₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hξ
        linarith [abs_sub_abs_le_abs_sub ξ.im ξ₀.im]
      have hre : (-Complex.I * ξ * (x : ℂ)).re = ξ.im * x := by
        simp [mul_assoc]
      rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, norm_exp, hre]
      have h_lin : |x| ≤ (2 / r) * Real.exp ((r / 2) * |x|) := by
        have h_exp_lin := Real.add_one_le_exp ((r / 2) * |x|)
        have : (r / 2) * |x| ≤ Real.exp ((r / 2) * |x|) := by linarith
        calc
          |x| = (2 / r) * ((r / 2) * |x|) := by field_simp
          _ ≤ (2 / r) * Real.exp ((r / 2) * |x|) :=
            mul_le_mul_of_nonneg_left this (by positivity)
      have h_diff_b : ξ.im * x - b * |x| ≤ -r * |x| := by
        have h_im_x : ξ.im * x ≤ |ξ.im| * |x| := by
          rw [← abs_mul]; exact le_abs_self _
        have h_br : |ξ.im| ≤ b - r := by dsimp only [r] at him ⊢; linarith
        nlinarith [abs_nonneg x]
      calc
        ‖F x‖ * (|x| * Real.exp (ξ.im * x))
            ≤ (a * Real.exp (-b * |x|)) * (((2 / r) * Real.exp ((r / 2) * |x|)) *
                Real.exp (ξ.im * x)) := by
          gcongr
          exact h_real x
        _ = (a * (2 / r)) * Real.exp ((r / 2) * |x| + (ξ.im * x - b * |x|)) := by
          have hexp : Real.exp (-b * |x|) * (Real.exp (r / 2 * |x|) * Real.exp (ξ.im * x)) =
              Real.exp ((r / 2) * |x| + (ξ.im * x - b * |x|)) := by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf
          calc
            a * Real.exp (-b * |x|) * (2 / r * Real.exp (r / 2 * |x|) * Real.exp (ξ.im * x))
                = a * (2 / r) * (Real.exp (-b * |x|) * (Real.exp (r / 2 * |x|) * Real.exp (ξ.im * x))) := by ring
            _ = a * (2 / r) * Real.exp ((r / 2) * |x| + (ξ.im * x - b * |x|)) := by rw [hexp]
        _ ≤ (a * (2 / r)) * Real.exp ((r / 2) * |x| + (-r * |x|)) := by gcongr
        _ = (a * (2 / r)) * Real.exp (-(r / 2) * |x|) := by ring_nf
    · have h1 : HasDerivAt (fun ξ : ℂ => -Complex.I * ξ * (x : ℂ))
          (-Complex.I * (x : ℂ)) ξ := by
        simpa using ((hasDerivAt_id ξ).const_mul (-Complex.I)).mul_const (x : ℂ)
      have h2 := (h1.cexp).const_mul (F x)
      convert h2 using 2
      · ext ξ'; simp
      · ring
  have hG_vanish_neg : ∀ ξ : ℝ, ξ < -K → G ξ = 0 := by
    intro ξ hξ
    let I_b : ℝ := ∫ x : ℝ, Real.exp (-b * |x|)
    have hG_bound_Y : ∀ Y : ℝ, 0 < Y → ‖G ξ‖ ≤ C₁ * I_b * Real.exp ((K + ξ) * Y) := by
      intro Y hY
      have h_rect : ∀ R : ℝ, 0 < R →
          ‖∫ x in (-R)..R, F x * Complex.exp (-Complex.I * ξ * x)‖ ≤
            C₁ * I_b * Real.exp ((K + ξ) * Y) + 2 * Y * C₁ * Real.exp (-b * R) := by
        intro R hR
        let H : ℂ → ℂ := fun z => F z * Complex.exp (-Complex.I * ξ * z)
        have hH_diff : Differentiable ℂ H :=
          hF.mul ((differentiable_id.const_mul (-Complex.I * (ξ : ℂ))).cexp)
        have h_cauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H
          (-R : ℂ) ((R : ℂ) + Y * Complex.I) hH_diff.differentiableOn
        have h_re_z : (-R : ℂ).re = -R := by simp
        have h_im_z : (-R : ℂ).im = 0 := by simp
        have h_re_w : ((R : ℂ) + Y * Complex.I).re = R := by simp
        have h_im_w : ((R : ℂ) + Y * Complex.I).im = Y := by simp
        rw [h_re_z, h_im_z, h_re_w, h_im_w] at h_cauchy
        simp only [ofReal_zero, zero_mul, add_zero, ofReal_neg] at h_cauchy
        have h_eq : (∫ x : ℝ in (-R)..R, H x) =
            (∫ x : ℝ in (-R)..R, H (x + Y * Complex.I)) -
            Complex.I • (∫ y : ℝ in (0 : ℝ)..Y, H (R + y * Complex.I)) +
            Complex.I • (∫ y : ℝ in (0 : ℝ)..Y, H (-R + y * Complex.I)) := by
          simp only [smul_eq_mul] at h_cauchy ⊢
          linear_combination h_cauchy
        have h_bot : (∫ x : ℝ in (-R)..R, F x * Complex.exp (-Complex.I * ξ * x)) =
            ∫ x : ℝ in (-R)..R, H x := by
          refine intervalIntegral.integral_congr fun x _ => ?_
          simp [H]
        rw [h_bot, h_eq]
        have h_top : ‖∫ x : ℝ in (-R)..R, H (x + Y * Complex.I)‖ ≤
            C₁ * I_b * Real.exp ((K + ξ) * Y) := by
          rw [intervalIntegral.integral_of_le (by linarith)]
          calc
            ‖∫ x in Ioc (-R) R, H (x + Y * Complex.I)‖
                ≤ ∫ x in Ioc (-R) R, ‖H (x + Y * Complex.I)‖ :=
              norm_integral_le_integral_norm _
            _ ≤ ∫ x in Ioc (-R) R, C₁ * Real.exp ((K + ξ) * Y) * Real.exp (-b * |x|) := by
              refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun x _ => ?_
              · exact (hH_diff.continuous.comp
                  (continuous_ofReal.add continuous_const)).norm.continuousOn.integrableOn_Icc.mono_set
                  Ioc_subset_Icc_self
              · exact ((integrable_exp_neg_mul_abs hb).const_mul _).integrableOn
              · have hre1 : (x + Y * Complex.I).re = x := by simp
                have him1 : (x + Y * Complex.I).im = Y := by simp
                have hre2 : (-Complex.I * (ξ : ℂ) * (x + Y * Complex.I)).re = ξ * Y := by
                  simp [mul_add, mul_assoc]
                simp only [H, norm_mul, norm_exp, hre2]
                calc
                  ‖F (x + Y * Complex.I)‖ * Real.exp (ξ * Y)
                      ≤ (C₁ * Real.exp (K * |Y| - b * |x|)) * Real.exp (ξ * Y) := by
                    gcongr
                    simpa [hre1, him1] using h_quad (x + Y * Complex.I)
                  _ = C₁ * Real.exp ((K + ξ) * Y) * Real.exp (-b * |x|) := by
                    rw [abs_of_pos hY, mul_assoc, ← Real.exp_add]
                    have h_exp_split : Real.exp (K * Y - b * |x| + ξ * Y) =
                        Real.exp ((K + ξ) * Y) * Real.exp (-b * |x|) := by
                      rw [← Real.exp_add]; ring_nf
                    rw [h_exp_split, mul_assoc]
            _ ≤ ∫ x : ℝ, C₁ * Real.exp ((K + ξ) * Y) * Real.exp (-b * |x|) := by
              refine setIntegral_le_integral ((integrable_exp_neg_mul_abs hb).const_mul _) ?_
              exact Eventually.of_forall fun x => by positivity
            _ = C₁ * I_b * Real.exp ((K + ξ) * Y) := by
              rw [integral_const_mul]; simp only [I_b]; ring
        have h_vert : ∀ s : ℝ, |s| = R →
            ‖Complex.I • ∫ y : ℝ in (0 : ℝ)..Y, H (s + y * Complex.I)‖ ≤
              Y * C₁ * Real.exp (-b * R) := by
          intro s hs
          rw [norm_smul, norm_I, one_mul, intervalIntegral.integral_of_le hY.le]
          calc
            ‖∫ y in Ioc 0 Y, H (s + y * Complex.I)‖
                ≤ ∫ y in Ioc 0 Y, ‖H (s + y * Complex.I)‖ :=
              norm_integral_le_integral_norm _
            _ ≤ ∫ _y in Ioc 0 Y, C₁ * Real.exp (-b * R) := by
              refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne))
                measurableSet_Ioc fun y hy => ?_
              · exact (hH_diff.continuous.comp
                  (continuous_const.add (continuous_ofReal.mul continuous_const))).norm.continuousOn.integrableOn_Icc.mono_set
                  Ioc_subset_Icc_self
              · have hre1 : (s + y * Complex.I).re = s := by simp
                have him1 : (s + y * Complex.I).im = y := by simp
                have hre2 : (-Complex.I * (ξ : ℂ) * (s + y * Complex.I)).re = ξ * y := by
                  simp [mul_add, mul_assoc]
                simp only [H, norm_mul, norm_exp, hre2]
                have h_ky : (K + ξ) * y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hy.1.le
                calc
                  ‖F (s + y * Complex.I)‖ * Real.exp (ξ * y)
                      ≤ (C₁ * Real.exp (K * |y| - b * |s|)) * Real.exp (ξ * y) := by
                    gcongr
                    simpa [hre1, him1] using h_quad (s + y * Complex.I)
                  _ = C₁ * Real.exp ((K + ξ) * y - b * R) := by
                    rw [abs_of_pos hy.1, hs, mul_assoc, ← Real.exp_add]; ring_nf
                  _ ≤ C₁ * Real.exp (-b * R) := by
                    gcongr; linarith
            _ = Y * C₁ * Real.exp (-b * R) := by
              simp [sub_zero, hY.le]; ring
        have h_right := h_vert R (abs_of_pos hR)
        have h_left : ‖Complex.I • ∫ y : ℝ in (0 : ℝ)..Y, H (-↑R + ↑y * Complex.I)‖ ≤
            Y * C₁ * Real.exp (-b * R) := by
          simpa using h_vert (-R) (by rw [abs_neg, abs_of_pos hR])
        calc
          ‖(∫ x in (-R)..R, H (x + Y * Complex.I)) -
              Complex.I • (∫ y in (0 : ℝ)..Y, H (R + y * Complex.I)) +
              Complex.I • (∫ y in (0 : ℝ)..Y, H (-R + y * Complex.I))‖
              ≤ ‖∫ x in (-R)..R, H (x + Y * Complex.I)‖ +
                  ‖Complex.I • (∫ y in (0 : ℝ)..Y, H (R + y * Complex.I))‖ +
                  ‖Complex.I • (∫ y in (0 : ℝ)..Y, H (-R + y * Complex.I))‖ :=
                (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
          _ ≤ C₁ * I_b * Real.exp ((K + ξ) * Y) + Y * C₁ * Real.exp (-b * R) +
                Y * C₁ * Real.exp (-b * R) := by gcongr
          _ = C₁ * I_b * Real.exp ((K + ξ) * Y) + 2 * Y * C₁ * Real.exp (-b * R) := by ring
      have h_tend_G : Tendsto (fun R : ℝ => ‖∫ x in (-R)..R, F x * Complex.exp (-Complex.I * ξ * x)‖)
          atTop (𝓝 ‖G ξ‖) := by
        refine Tendsto.norm ?_
        exact intervalIntegral_tendsto_integral (hG_int ξ (by simp [S, hb]))
          tendsto_neg_atTop_atBot tendsto_id
      have h_tend_rhs : Tendsto (fun R : ℝ =>
          C₁ * I_b * Real.exp ((K + ξ) * Y) + 2 * Y * C₁ * Real.exp (-b * R))
          atTop (𝓝 (C₁ * I_b * Real.exp ((K + ξ) * Y) + 2 * Y * C₁ * 0)) := by
        refine tendsto_const_nhds.add (tendsto_const_nhds.mul ?_)
        exact Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hb) tendsto_id)
      rw [mul_zero, add_zero] at h_tend_rhs
      exact le_of_tendsto_of_tendsto h_tend_G h_tend_rhs
        (eventually_gt_atTop 0 |>.mono fun R hR => h_rect R hR)
    have h_tend_Y : Tendsto (fun Y : ℝ => C₁ * I_b * Real.exp ((K + ξ) * Y)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (by linarith) tendsto_id))
    have hG_le : ‖G ξ‖ ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds h_tend_Y
        (Eventually.mono (eventually_gt_atTop 0) fun Y hY => hG_bound_Y Y hY)
    exact norm_le_zero_iff.mp hG_le
  have hG_ana : AnalyticOnNhd ℂ G S := hG_diff.analyticOnNhd hS_open
  have hG_zero : EqOn G 0 S := by
    let z₀ : ℂ := ((-K - 1 : ℝ) : ℂ)
    have hz₀ : z₀ ∈ S := by simp [S, z₀, hb]
    refine hG_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero hS_conv.isPreconnected hz₀ ?_
    have h_tend : Tendsto (fun t : ℝ => ((-K - 1 + t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] z₀) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : Continuous (fun t : ℝ => ((-K - 1 + t : ℝ) : ℂ)) := by fun_prop
        have hcont0 : Tendsto (fun t : ℝ => ((-K - 1 + t : ℝ) : ℂ)) (𝓝 (0 : ℝ)) (𝓝 z₀) := by
          simpa [z₀] using (hcont.continuousAt (x := (0 : ℝ))).tendsto
        exact hcont0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simp only [mem_compl_iff, mem_singleton_iff, z₀, ofReal_inj]
        exact ne_of_gt (by linarith [mem_Ioi.mp ht])
    have h_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, G ((-K - 1 + t : ℝ) : ℂ) = 0 := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      exact hG_vanish_neg (-K - 1 + t) (by linarith [ht.1, ht.2])
    exact h_tend.frequently h_ev.frequently
  have h_four_zero : ∀ w : ℝ, 𝓕 (fun x : ℝ => F x) w = 0 := by
    intro w
    rw [Real.fourier_real_eq_integral_exp_smul]
    have h_eq : (∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * w) * Complex.I) • F v) =
        G (2 * Real.pi * w : ℝ) := by
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp only [smul_eq_mul, mul_comm (F v)]
      congr 2
      push_cast
      ring
    rw [h_eq]
    exact hG_zero (by simp [S, hb])
  have hF_int_R : Integrable (fun x : ℝ => F x) := by
    refine ((integrable_exp_neg_mul_abs hb).const_mul a).mono'
      (hF.continuous.comp continuous_ofReal).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    simpa [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg ha.le] using h_real x
  have hF_real_zero : ∀ x : ℝ, F x = 0 := by
    intro x
    have h_four_eq_zero : 𝓕 (F ∘ ofReal) = 0 := funext h_four_zero
    have h_inv := (hF.continuous.comp continuous_ofReal).fourierInv_fourier_eq hF_int_R
      (by rw [h_four_eq_zero]; exact integrable_zero _ _ _)
    rw [h_four_eq_zero] at h_inv
    have h_x := congrArg (fun g : ℝ → ℂ => g x) h_inv
    simpa [Real.fourierInv_eq] using h_x.symm
  have hF_zero : EqOn F 0 univ := by
    refine (hF.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (mem_univ (0 : ℂ)) ?_
    have h_tend : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact ofReal_ne_zero.mpr (ne_of_gt (mem_Ioi.mp ht))
    exact h_tend.frequently (Filter.Eventually.frequently
      (Eventually.of_forall fun t => hF_real_zero t))
  intro z
  exact hF_zero (mem_univ z)

private lemma pathConnected_compl_parabola :
    IsPathConnected (((fun t : ℝ => (t : ℂ) ^ 2 + Complex.I * t) '' Icc (-1 : ℝ) 1)ᶜ) := by
  let γ : ℝ → ℂ := fun t => (t : ℂ) ^ 2 + Complex.I * t
  let U : Set ℂ := (γ '' Icc (-1 : ℝ) 1)ᶜ
  have hγ_re : ∀ t : ℝ, (γ t).re = t ^ 2 := fun t => by simp [γ, sq]
  have hγ_im : ∀ t : ℝ, (γ t).im = t := fun t => by
    simp [γ, sq, show ((t : ℂ) * (t : ℂ)).im = 0 from by norm_cast]
  have h_not_mem_of_im_lt : ∀ z : ℂ, z.im < -1 → z ∈ U := by
    rintro z hz ⟨t, ht, htz⟩
    have : z.im = t := by rw [← htz, hγ_im]
    linarith [ht.1]
  have h_not_mem_of_im_gt : ∀ z : ℂ, 1 < z.im → z ∈ U := by
    rintro z hz ⟨t, ht, htz⟩
    have : z.im = t := by rw [← htz, hγ_im]
    linarith [ht.2]
  have h_not_mem_of_re_lt : ∀ z : ℂ, z.re < 0 → z ∈ U := by
    rintro z hz ⟨t, _, htz⟩
    have : z.re = t ^ 2 := by rw [← htz, hγ_re]
    nlinarith [sq_nonneg t]
  have h_not_mem_of_re_gt : ∀ z : ℂ, 1 < z.re → z ∈ U := by
    rintro z hz ⟨t, ht, htz⟩
    have : z.re = t ^ 2 := by rw [← htz, hγ_re]
    nlinarith [ht.1, ht.2]
  have h_not_mem_of_ne_sq : ∀ z : ℂ, z.re ≠ z.im ^ 2 → z ∈ U := by
    rintro z hz ⟨t, _, htz⟩
    have hre : z.re = t ^ 2 := by rw [← htz, hγ_re]
    have him : z.im = t := by rw [← htz, hγ_im]
    exact hz (by rw [hre, him])
  have h_seg : ∀ a b : ℂ, (∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • a + s • b ∈ U) →
      JoinedIn U a b := by
    intro a b hsub
    refine ⟨⟨⟨fun s => (1 - (s : ℝ)) • a + (s : ℝ) • b, by fun_prop⟩,
      by simp, by simp⟩, fun s => hsub s s.2⟩
  refine ⟨-3, h_not_mem_of_re_lt (-3) (by norm_num), fun w hw => ?_⟩
  by_cases him : w.im ∈ Icc (-1 : ℝ) 1
  · by_cases hre : w.re < w.im ^ 2
    · have hj1 : JoinedIn U w ((-3 : ℝ) + w.im * Complex.I) := by
        refine h_seg _ _ fun s hs => h_not_mem_of_ne_sq _ ?_
        have hre_s : ((1 - s) • w + s • ((-3 : ℝ) + w.im * Complex.I)).re =
            (1 - s) * w.re + s * (-3) := by simp [real_smul]
        have him_s : ((1 - s) • w + s • ((-3 : ℝ) + w.im * Complex.I)).im = w.im := by
          simp [real_smul]; ring
        rw [hre_s, him_s]
        have h1 : (1 - s) * w.re + s * (-3) < (1 - s) * w.im ^ 2 + s * w.im ^ 2 := by
          rcases eq_or_lt_of_le hs.2 with rfl | hs1
          · linarith [sq_nonneg w.im]
          · have : (1 - s) * w.re < (1 - s) * w.im ^ 2 :=
              mul_lt_mul_of_pos_left hre (sub_pos.mpr hs1)
            have : s * (-3) ≤ s * w.im ^ 2 := by nlinarith [hs.1, sq_nonneg w.im]
            linarith
        linarith
      have hj2 : JoinedIn U ((-3 : ℝ) + w.im * Complex.I) (-3) := by
        refine h_seg _ _ fun s hs => h_not_mem_of_re_lt _ ?_
        simp [real_smul]; linarith
      exact (hj1.trans hj2).symm
    · have hre_gt : w.im ^ 2 < w.re := lt_of_le_of_ne (not_lt.mp hre) fun h =>
        hw ⟨w.im, him, Complex.ext ((hγ_re w.im).trans h) (hγ_im w.im)⟩
      have hj1 : JoinedIn U w ((3 : ℝ) + w.im * Complex.I) := by
        refine h_seg _ _ fun s hs => h_not_mem_of_ne_sq _ ?_
        have hre_s : ((1 - s) • w + s • ((3 : ℝ) + w.im * Complex.I)).re =
            (1 - s) * w.re + s * 3 := by simp [real_smul]
        have him_s : ((1 - s) • w + s • ((3 : ℝ) + w.im * Complex.I)).im = w.im := by
          simp [real_smul]; ring
        rw [hre_s, him_s]
        have h_im_sq : w.im ^ 2 ≤ 1 := by nlinarith [him.1, him.2]
        have h1 : (1 - s) * w.im ^ 2 + s * w.im ^ 2 < (1 - s) * w.re + s * 3 := by
          rcases eq_or_lt_of_le hs.2 with rfl | hs1
          · linarith
          · have : (1 - s) * w.im ^ 2 < (1 - s) * w.re :=
              mul_lt_mul_of_pos_left hre_gt (sub_pos.mpr hs1)
            have : s * w.im ^ 2 ≤ s * 3 := by nlinarith [hs.1]
            linarith
        linarith
      have hj2 : JoinedIn U ((3 : ℝ) + w.im * Complex.I) ((3 : ℝ) + 2 * Complex.I) := by
        refine h_seg _ _ fun s hs => h_not_mem_of_re_gt _ ?_
        simp [real_smul]; ring_nf; norm_num
      have hj3 : JoinedIn U ((3 : ℝ) + 2 * Complex.I) ((-3 : ℝ) + 2 * Complex.I) := by
        refine h_seg _ _ fun s hs => h_not_mem_of_im_gt _ ?_
        simp [real_smul]; ring_nf; norm_num
      have hj4 : JoinedIn U ((-3 : ℝ) + 2 * Complex.I) (-3) := by
        refine h_seg _ _ fun s hs => h_not_mem_of_re_lt _ ?_
        simp [real_smul]; ring_nf; norm_num
      exact (((hj1.trans hj2).trans hj3).trans hj4).symm
  · have hj1 : JoinedIn U w ((-3 : ℝ) + w.im * Complex.I) := by
      refine h_seg _ _ fun s hs => ?_
      have him_s : ((1 - s) • w + s • ((-3 : ℝ) + w.im * Complex.I)).im = w.im := by
        simp [real_smul]; ring
      rcases not_and_or.mp him with h1 | h2
      · exact h_not_mem_of_im_lt _ (by rw [him_s]; exact not_le.mp h1)
      · exact h_not_mem_of_im_gt _ (by rw [him_s]; exact not_le.mp h2)
    have hj2 : JoinedIn U ((-3 : ℝ) + w.im * Complex.I) (-3) := by
      refine h_seg _ _ fun s hs => h_not_mem_of_re_lt _ ?_
      simp [real_smul]; ring_nf; norm_num
    exact (hj1.trans hj2).symm

private lemma den_bound (q u : ℝ) :
    1 + u ^ 2 ≤ ‖(q : ℂ) + Complex.I‖ * ‖(((q : ℂ) + Complex.I) * u) ^ 2 - 1‖ := by
  have h := abs_im_le_norm (((q : ℂ) + Complex.I) * (starRingEnd ℂ) ((((q : ℂ) + Complex.I) * u) ^ 2 - 1))
  rw [norm_mul, norm_conj] at h
  have : (((q : ℂ) + Complex.I) * (starRingEnd ℂ) ((((q : ℂ) + Complex.I) * u) ^ 2 - 1)).im =
      -((q ^ 2 + 1) * u ^ 2 + 1) := by simp [sq]; ring
  rw [this, abs_neg, abs_of_pos (by positivity)] at h
  nlinarith [mul_nonneg (sq_nonneg q) (sq_nonneg u)]

private lemma den_ne (q u : ℝ) : (((q : ℂ) + Complex.I) * u) ^ 2 - 1 ≠ 0 := fun h => by
  have := den_bound q u; rw [h, norm_zero, mul_zero] at this; nlinarith

private lemma norm_frac_le (q u : ℝ) :
    ‖(2 : ℂ) / ((((q : ℂ) + Complex.I) * u) ^ 2 - 1)‖ ≤
      2 * ‖(q : ℂ) + Complex.I‖ * (1 + u ^ 2)⁻¹ := by
  rw [norm_div, norm_ofNat, div_le_iff₀ (norm_pos_iff.2 (den_ne q u)), mul_right_comm,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith [den_bound q u]

private lemma integral_jump_nonzero (q : ℝ) :
    ∫ u : ℝ, (2 : ℂ) / ((((q : ℂ) + Complex.I) * u) ^ 2 - 1) ≠ 0 := by
  set c : ℂ := (q : ℂ) + Complex.I
  have hint : Integrable fun u : ℝ => (2 : ℂ) / ((c * u) ^ 2 - 1) :=
    (integrable_inv_one_add_sq.const_mul (2 * ‖c‖)).mono'
      (continuous_const.div (by fun_prop) (den_ne q)).aestronglyMeasurable
      (Eventually.of_forall (norm_frac_le q))
  have him : ∀ u : ℝ, 0 < -(c * ((2 : ℂ) / ((c * u) ^ 2 - 1))).im := fun u => by
    have : (c * (starRingEnd ℂ) ((c * u) ^ 2 - 1)).im = -((q ^ 2 + 1) * u ^ 2 + 1) := by
      simp [c, sq]; ring
    rw [div_eq_mul_inv, inv_def, show c * (2 * ((starRingEnd ℂ) ((c * u) ^ 2 - 1) *
      ((normSq ((c * u) ^ 2 - 1))⁻¹ : ℝ))) = ((2 * (normSq ((c * u) ^ 2 - 1))⁻¹ : ℝ) : ℂ) *
      (c * (starRingEnd ℂ) ((c * u) ^ 2 - 1)) by push_cast; ring, im_ofReal_mul, this,
      mul_neg, neg_neg]
    exact mul_pos (mul_pos two_pos (inv_pos.2 (normSq_pos.2 (den_ne q u)))) (by positivity)
  intro h0
  have := integral_pos_of_integrable_nonneg_nonzero (x := 0)
    (f := fun u : ℝ => -(c * ((2 : ℂ) / ((c * u) ^ 2 - 1))).im)
    (by fun_prop (disch := exact den_ne q)) (hint.const_mul c).im.neg (fun u => (him u).le) (him 0).ne'
  have e := integral_im (hint.const_mul c)
  rw [integral_const_mul, h0, mul_zero] at e
  change ∫ u : ℝ, (c * ((2 : ℂ) / ((c * u) ^ 2 - 1))).im = (0 : ℂ).im at e
  rw [integral_neg, e] at this
  simp at this

end OMA.P_mo_425706

open OMA.P_mo_425706

theorem OMA.solution : type_of% @OMA.S_mo_425706.main := by
  intro f hf_smooth hf_supp hf_sub ⟨a, b, ha, hb, hdec⟩
  have hf_cont : Continuous f := hf_smooth.continuous
  have hf_zero_out : ∀ t : ℝ, t ∉ Ioo (-1 : ℝ) 1 → f t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport fun h => ht (hf_sub h)
  have hf_zero_icc : ∀ t : ℝ, t ∉ Icc (-1 : ℝ) 1 → f t = 0 := fun t ht =>
    hf_zero_out t fun h => ht (Ioo_subset_Icc_self h)
  obtain ⟨Cf, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1 : ℝ) 1) hf_cont.continuousOn
  have hCf_nonneg : 0 ≤ Cf := (norm_nonneg _).trans (hCf 0 (by simp))
  let γ : ℝ → ℂ := fun t => (t : ℂ) ^ 2 + Complex.I * (t : ℂ)
  have hγ_cont : Continuous γ := by fun_prop
  have hγ_bd : ∀ t ∈ Icc (-1 : ℝ) 1, ‖γ t‖ ≤ 2 := by
    intro t ht
    have ht_abs : |t| ≤ 1 := abs_le.mpr ht
    calc
      ‖(t : ℂ) ^ 2 + Complex.I * (t : ℂ)‖
          ≤ ‖(t : ℂ) ^ 2‖ + ‖Complex.I * (t : ℂ)‖ := norm_add_le _ _
      _ = |t| ^ 2 + |t| := by simp [sq]
      _ ≤ 1 ^ 2 + 1 := by nlinarith [abs_nonneg t]
      _ = 2 := by norm_num
  let F : ℂ → ℂ := fun z => ∫ t in Icc (-1 : ℝ) 1, f t * Complex.exp (z * γ t)
  have hF_eq_real : ∀ τ : ℝ, F τ =
      ∫ t : ℝ, f t * Complex.exp ((τ : ℂ) * (t : ℂ) ^ 2 + Complex.I * (τ : ℂ) * (t : ℂ)) := by
    intro τ
    have h_eq : F τ = ∫ t in Icc (-1 : ℝ) 1,
        f t * Complex.exp ((τ : ℂ) * (t : ℂ) ^ 2 + Complex.I * (τ : ℂ) * (t : ℂ)) := by
      refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
      congr 2; simp only [γ]; ring
    rw [h_eq]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    simp [hf_zero_icc t ht]
  have hF_real : ∀ τ : ℝ, ‖F τ‖ ≤ a * Real.exp (-b * |τ|) := by
    intro τ; rw [hF_eq_real τ]; exact hdec τ
  let M : ℝ := 2 * Cf + 1
  have hM : 0 < M := by positivity
  have hF_exp : ∀ z : ℂ, ‖F z‖ ≤ M * Real.exp (2 * ‖z‖) := by
    intro z
    calc
      ‖F z‖ ≤ ∫ t in Icc (-1 : ℝ) 1, ‖f t * Complex.exp (z * γ t)‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ _t in Icc (-1 : ℝ) 1, Cf * Real.exp (2 * ‖z‖) := by
        refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_Icc_lt_top.ne))
          measurableSet_Icc fun t ht => ?_
        · exact (hf_cont.mul ((continuous_const.mul hγ_cont).cexp)).norm.continuousOn.integrableOn_Icc
        · rw [norm_mul, norm_exp]
          have hre : (z * γ t).re ≤ 2 * ‖z‖ := by
            refine (Complex.re_le_norm _).trans ?_
            rw [norm_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hγ_bd t ht) (norm_nonneg _)
          exact mul_le_mul (hCf t ht) (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le hCf_nonneg
      _ = 2 * Cf * Real.exp (2 * ‖z‖) := by
        simp; ring
      _ ≤ M * Real.exp (2 * ‖z‖) := by
        gcongr
        simp only [M]
        linarith
  have hF_diff : Differentiable ℂ F := by
    intro z₀
    have h_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (fun t : ℝ => f t * Complex.exp (z * γ t))
        (volume.restrict (Icc (-1 : ℝ) 1)) :=
      Eventually.of_forall fun z =>
        (hf_cont.mul ((continuous_const.mul hγ_cont).cexp)).aestronglyMeasurable
    have h_int₀ : Integrable (fun t : ℝ => f t * Complex.exp (z₀ * γ t))
        (volume.restrict (Icc (-1 : ℝ) 1)) :=
      (hf_cont.mul ((continuous_const.mul hγ_cont).cexp)).continuousOn.integrableOn_Icc
    have h_deriv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds z₀ zero_lt_one) h_meas h_int₀
      (F' := fun z t => f t * (γ t * Complex.exp (z * γ t)))
      (bound := fun _ : ℝ => Cf * 2 * Real.exp (2 * (‖z₀‖ + 1)))
      ((hf_cont.mul (hγ_cont.mul ((continuous_const.mul hγ_cont).cexp))).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht z hz => ?_)
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (ae_restrict_of_forall_mem measurableSet_Icc fun t _ z _ => ?_)
    · exact h_deriv.2.differentiableAt
    · have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
        rw [Metric.mem_ball, dist_eq_norm] at hz
        calc
          ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
          _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
          _ ≤ 1 + ‖z₀‖ := by linarith
          _ = ‖z₀‖ + 1 := by ring
      rw [norm_mul, norm_mul, norm_exp]
      have hre : (z * γ t).re ≤ 2 * (‖z₀‖ + 1) := by
        calc
          (z * γ t).re ≤ ‖z * γ t‖ := Complex.re_le_norm _
          _ = ‖z‖ * ‖γ t‖ := norm_mul _ _
          _ ≤ (‖z₀‖ + 1) * 2 := mul_le_mul hz_norm (hγ_bd t ht) (norm_nonneg _) (by positivity)
          _ = 2 * (‖z₀‖ + 1) := by ring
      calc
        ‖f t‖ * (‖γ t‖ * Real.exp (z * γ t).re)
            ≤ Cf * (2 * Real.exp (2 * (‖z₀‖ + 1))) := by
          gcongr
          · exact hCf t ht
          · exact hγ_bd t ht
        _ = Cf * 2 * Real.exp (2 * (‖z₀‖ + 1)) := by ring
    · have h1 : HasDerivAt (fun z : ℂ => z * γ t) (γ t) z := by
        simpa using (hasDerivAt_id z).mul_const (γ t)
      have h2 := (h1.cexp).const_mul (f t)
      exact h2.congr_deriv (by ring)
  have hF_zero : ∀ z : ℂ, F z = 0 :=
    entire_exp_decay_eq_zero hF_diff hM zero_lt_two ha hb hF_exp hF_real
  let c : ℕ → ℂ := fun n => (∫ t in Icc (-1 : ℝ) 1, f t * γ t ^ n) / (n.factorial : ℂ)
  have h_moments : ∀ n : ℕ, ∫ t in Icc (-1 : ℝ) 1, f t * γ t ^ n = 0 := by
    have h_tsum : ∀ z : ℂ, ‖z‖ < 1 → ∑' n : ℕ, c n * z ^ n = 0 := by
      intro z hz
      have h_int_tsum : F z = ∑' n : ℕ, ∫ t in Icc (-1 : ℝ) 1,
          f t * (γ t ^ n / (n.factorial : ℂ) * z ^ n) := by
        have h_pt : ∀ t : ℝ, f t * Complex.exp (z * γ t) =
            ∑' n : ℕ, f t * (γ t ^ n / (n.factorial : ℂ) * z ^ n) := by
          intro t
          rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_left]
          refine tsum_congr fun n => ?_
          rw [mul_pow]; ring
        simp_rw [F, h_pt]
        refine integral_tsum
          (fun n => (hf_cont.mul (((hγ_cont.pow n).div_const _).mul_const _)).aestronglyMeasurable) ?_
        have h_tsum_ne : (∑' n : ℕ, ∫⁻ _t in Icc (-1 : ℝ) 1,
            ENNReal.ofReal (Cf * (2 ^ n / (n.factorial : ℝ)))) ≠ ⊤ := by
          have h_meas_icc : volume (Icc (-1 : ℝ) 1) = ENNReal.ofReal 2 := by
            rw [Real.volume_Icc]; norm_num
          have h_mul_ofReal : ∀ n : ℕ, ENNReal.ofReal (Cf * (2 ^ n / (n.factorial : ℝ))) * ENNReal.ofReal 2 =
              ENNReal.ofReal (Cf * (2 ^ n / (n.factorial : ℝ)) * 2) := fun n =>
            (ENNReal.ofReal_mul (by positivity)).symm
          simp_rw [lintegral_const, Measure.restrict_apply_univ, h_meas_icc, h_mul_ofReal]
          have h_r_summ : Summable (fun n : ℕ => Cf * (2 ^ n / (n.factorial : ℝ)) * 2) :=
            ((Real.summable_pow_div_factorial 2).mul_left Cf).mul_right 2
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h_r_summ]
          exact ENNReal.ofReal_ne_top
        refine ne_top_of_le_ne_top h_tsum_ne (ENNReal.tsum_le_tsum fun n => ?_)
        refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
        rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)]
        rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast]
        calc
          ‖f t‖ * (‖γ t‖ ^ n / (n.factorial : ℝ) * ‖z‖ ^ n)
              ≤ Cf * (2 ^ n / (n.factorial : ℝ) * 1 ^ n) := by
            gcongr
            · exact hCf t ht
            · exact hγ_bd t ht
          _ = Cf * (2 ^ n / (n.factorial : ℝ)) := by simp
      have h_pull : ∀ n : ℕ, (∫ t in Icc (-1 : ℝ) 1,
          f t * (γ t ^ n / (n.factorial : ℂ) * z ^ n)) = c n * z ^ n := by
        intro n
        have h_eq1 : (fun t : ℝ => f t * (γ t ^ n / (n.factorial : ℂ) * z ^ n)) =
            fun t : ℝ => (z ^ n / (n.factorial : ℂ)) * (f t * γ t ^ n) := by
          ext t; ring
        rw [h_eq1, integral_const_mul]
        simp only [c]; ring
      simp_rw [h_pull] at h_int_tsum
      rw [← h_int_tsum, hF_zero z]
    have hc_bd : ∀ n : ℕ, ‖c n‖ * (1 : ℝ≥0) ^ n ≤ 2 * Cf * Real.exp 2 := by
      intro n
      simp only [NNReal.coe_one, one_pow, mul_one, c, norm_div, Complex.norm_natCast]
      have h_int_bd : ‖∫ t in Icc (-1 : ℝ) 1, f t * γ t ^ n‖ ≤ 2 * Cf * 2 ^ n := by
        calc
          ‖∫ t in Icc (-1 : ℝ) 1, f t * γ t ^ n‖
              ≤ ∫ t in Icc (-1 : ℝ) 1, ‖f t * γ t ^ n‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ _t in Icc (-1 : ℝ) 1, Cf * 2 ^ n := by
            refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_Icc_lt_top.ne))
              measurableSet_Icc fun t ht => ?_
            · exact (hf_cont.mul (hγ_cont.pow n)).norm.continuousOn.integrableOn_Icc
            · rw [norm_mul, norm_pow]; gcongr; exact hCf t ht; exact hγ_bd t ht
          _ = 2 * Cf * 2 ^ n := by simp; ring
      calc
        ‖∫ t in Icc (-1 : ℝ) 1, f t * γ t ^ n‖ / (n.factorial : ℝ)
            ≤ (2 * Cf * 2 ^ n) / (n.factorial : ℝ) := by gcongr
        _ = 2 * Cf * ((2 : ℝ) ^ n / (n.factorial : ℝ)) := by ring
        _ ≤ 2 * Cf * Real.exp 2 := by
          gcongr; exact Real.pow_div_factorial_le_exp 2 (by norm_num) n
    have h_rad : (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
      simpa using (FormalMultilinearSeries.ofScalars ℂ c).le_radius_of_bound
        (2 * Cf * Real.exp 2) (r := 1) fun n =>
        (mul_le_mul_of_nonneg_right (FormalMultilinearSeries.ofScalars_norm ℂ c n).le
          (by positivity)).trans (hc_bd n)
    have h_ps : HasFPowerSeriesOnBall (0 : ℂ → ℂ) (FormalMultilinearSeries.ofScalars ℂ c) 0 1 :=
      { r_le := h_rad
        r_pos := zero_lt_one
        hasSum := fun {z} hz => by
          rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
            show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp,
            ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hz
          have h_summ : Summable (fun n : ℕ => c n * z ^ n) := by
            refine Summable.of_norm_bounded
              (g := fun n : ℕ => 2 * Cf * (2 ^ n / (n.factorial : ℝ)))
              ((Real.summable_pow_div_factorial 2).mul_left (2 * Cf)) fun n => ?_
            rw [norm_mul, norm_pow]
            calc
              ‖c n‖ * ‖z‖ ^ n ≤ (2 * Cf * (2 ^ n / (n.factorial : ℝ))) * 1 ^ n := by
                gcongr
                · simp only [c, norm_div, Complex.norm_natCast]
                  have h_int_bd : ‖∫ t in Icc (-1 : ℝ) 1, f t * γ t ^ n‖ ≤ 2 * Cf * 2 ^ n := by
                    calc
                      ‖∫ t in Icc (-1 : ℝ) 1, f t * γ t ^ n‖
                          ≤ ∫ t in Icc (-1 : ℝ) 1, ‖f t * γ t ^ n‖ :=
                        norm_integral_le_integral_norm _
                      _ ≤ ∫ _t in Icc (-1 : ℝ) 1, Cf * 2 ^ n := by
                        refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_Icc_lt_top.ne))
                          measurableSet_Icc fun t ht => ?_
                        · exact (hf_cont.mul (hγ_cont.pow n)).norm.continuousOn.integrableOn_Icc
                        · rw [norm_mul, norm_pow]; gcongr; exact hCf t ht; exact hγ_bd t ht
                      _ = 2 * Cf * 2 ^ n := by simp; ring
                  rw [div_le_iff₀ (by positivity)]
                  calc
                    ‖∫ t in Icc (-1 : ℝ) 1, f t * γ t ^ n‖ ≤ 2 * Cf * 2 ^ n := h_int_bd
                    _ = 2 * Cf * (2 ^ n / (n.factorial : ℝ)) * (n.factorial : ℝ) := by
                      field_simp
              _ = 2 * Cf * (2 ^ n / (n.factorial : ℝ)) := by simp
          have h_has := h_summ.hasSum
          rw [h_tsum z hz] at h_has
          simpa [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using h_has }
    have h_eq0 := h_ps.hasFPowerSeriesAt.eq_zero
    intro n
    have hcn : c n = 0 := by
      have := congrFun h_eq0 n
      simpa [FormalMultilinearSeries.ofScalars_eq_zero] using this
    simp only [c, div_eq_zero_iff, Nat.cast_eq_zero] at hcn
    exact hcn.resolve_right (Nat.factorial_ne_zero n)
  let U : Set ℂ := (γ '' Icc (-1 : ℝ) 1)ᶜ
  have hU_open : IsOpen U := (isCompact_Icc.image hγ_cont).isClosed.isOpen_compl
  let R : ℂ → ℂ := fun w => ∫ t in Icc (-1 : ℝ) 1, f t / (w - γ t)
  have hR_out : ∀ w : ℂ, 2 < ‖w‖ → R w = 0 := by
    intro w hw
    have hw_ne : w ≠ 0 := norm_pos_iff.mp (by linarith)
    have h_pt : ∀ t ∈ Icc (-1 : ℝ) 1, f t / (w - γ t) =
        ∑' n : ℕ, f t * (γ t ^ n / w ^ (n + 1)) := by
      intro t ht
      have hq : ‖γ t / w‖ < 1 := by
        rw [norm_div, div_lt_one (by linarith)]
        exact (hγ_bd t ht).trans_lt hw
      have h_geom := hasSum_geometric_of_norm_lt_one hq
      have h_eq_inv : (w - γ t)⁻¹ = w⁻¹ * (1 - γ t / w)⁻¹ := by
        have hsub : w - γ t = w * (1 - γ t / w) := by
          rw [mul_sub, mul_one, mul_div_cancel₀ _ hw_ne]
        rw [hsub, mul_inv]
      rw [div_eq_mul_inv, h_eq_inv, ← h_geom.tsum_eq, ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      rw [div_pow, pow_succ]
      ring
    have hR_eq : R w = ∑' n : ℕ, ∫ t in Icc (-1 : ℝ) 1, f t * (γ t ^ n / w ^ (n + 1)) := by
      have h_congr : R w = ∫ t in Icc (-1 : ℝ) 1, ∑' n : ℕ, f t * (γ t ^ n / w ^ (n + 1)) :=
        setIntegral_congr_fun measurableSet_Icc h_pt
      rw [h_congr]
      refine integral_tsum (fun n => (hf_cont.mul ((hγ_cont.pow n).div_const _)).aestronglyMeasurable) ?_
      have h_tsum_ne : (∑' n : ℕ, ∫⁻ _t in Icc (-1 : ℝ) 1,
          ENNReal.ofReal (Cf / ‖w‖ * (2 / ‖w‖) ^ n)) ≠ ⊤ := by
        have h_meas_icc : volume (Icc (-1 : ℝ) 1) = ENNReal.ofReal 2 := by
          rw [Real.volume_Icc]; norm_num
        have h_mul_ofReal : ∀ n : ℕ, ENNReal.ofReal (Cf / ‖w‖ * (2 / ‖w‖) ^ n) * ENNReal.ofReal 2 =
            ENNReal.ofReal (Cf / ‖w‖ * (2 / ‖w‖) ^ n * 2) := fun n =>
          (ENNReal.ofReal_mul (by positivity)).symm
        simp_rw [lintegral_const, Measure.restrict_apply_univ, h_meas_icc, h_mul_ofReal]
        have h_lt : 2 / ‖w‖ < 1 := by rw [div_lt_one (by linarith)]; exact hw
        have h_r_summ : Summable (fun n : ℕ => Cf / ‖w‖ * (2 / ‖w‖) ^ n * 2) :=
          ((summable_geometric_of_lt_one (by positivity) h_lt).mul_left (Cf / ‖w‖)).mul_right 2
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h_r_summ]
        exact ENNReal.ofReal_ne_top
      refine ne_top_of_le_ne_top h_tsum_ne (ENNReal.tsum_le_tsum fun n => ?_)
      refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
      rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)]
      rw [norm_mul, norm_div, norm_pow, norm_pow, pow_succ]
      calc
        ‖f t‖ * (‖γ t‖ ^ n / (‖w‖ ^ n * ‖w‖))
            ≤ Cf * (2 ^ n / (‖w‖ ^ n * ‖w‖)) := by
          gcongr
          · exact hCf t ht
          · exact hγ_bd t ht
        _ = Cf / ‖w‖ * (2 / ‖w‖) ^ n := by rw [div_pow]; ring
    rw [hR_eq]
    have h_zero_term : ∀ n : ℕ, (∫ t in Icc (-1 : ℝ) 1, f t * (γ t ^ n / w ^ (n + 1))) = 0 := by
      intro n
      have h_pull : (fun t : ℝ => f t * (γ t ^ n / w ^ (n + 1))) =
          fun t : ℝ => (w ^ (n + 1))⁻¹ * (f t * γ t ^ n) := by
        ext t; ring
      rw [h_pull, integral_const_mul, h_moments n, mul_zero]
    simp [h_zero_term]
  have hR_diff : DifferentiableOn ℂ R U := by
    intro w₀ hw₀
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hU_open w₀ hw₀
    let r : ℝ := δ / 2
    have hr : 0 < r := half_pos hδ
    have h_dist : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ w ∈ Metric.ball w₀ r, r ≤ ‖w - γ t‖ := by
      intro t ht w hw
      have h_not : γ t ∉ Metric.ball w₀ δ := fun h => hδ_sub h ⟨t, ht, rfl⟩
      rw [Metric.mem_ball, dist_eq_norm, not_lt, norm_sub_rev] at h_not
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have h_tri := norm_add_le (w₀ - w) (w - γ t)
      have heq : (w₀ - w) + (w - γ t) = w₀ - γ t := by ring
      rw [heq, norm_sub_rev w₀ w] at h_tri
      dsimp only [r] at hw ⊢
      linarith
    have h_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (fun t : ℝ => f t / (w - γ t))
        (volume.restrict (Icc (-1 : ℝ) 1)) := by
      filter_upwards [Metric.ball_mem_nhds w₀ hr] with w hw
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Icc
      refine hf_cont.continuousOn.div (continuous_const.sub hγ_cont).continuousOn fun t ht => ?_
      exact norm_pos_iff.mp (lt_of_lt_of_le hr (h_dist t ht w hw))
    have h_int₀ : Integrable (fun t : ℝ => f t / (w₀ - γ t))
        (volume.restrict (Icc (-1 : ℝ) 1)) := by
      refine ContinuousOn.integrableOn_Icc ?_
      refine hf_cont.continuousOn.div (continuous_const.sub hγ_cont).continuousOn fun t ht => ?_
      exact norm_pos_iff.mp (lt_of_lt_of_le hr (h_dist t ht w₀ (Metric.mem_ball_self hr)))
    have h_F' : AEStronglyMeasurable (fun t : ℝ => -f t / (w₀ - γ t) ^ 2)
        (volume.restrict (Icc (-1 : ℝ) 1)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Icc
      refine (hf_cont.neg.continuousOn).div ((continuous_const.sub hγ_cont).pow 2).continuousOn
        fun t ht => pow_ne_zero 2 (norm_pos_iff.mp (lt_of_lt_of_le hr
          (h_dist t ht w₀ (Metric.mem_ball_self hr))))
    have h_deriv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds w₀ hr) h_meas h_int₀
      (F' := fun w t => -f t / (w - γ t) ^ 2) h_F'
      (bound := fun _ : ℝ => Cf / r ^ 2)
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht w hw => by
        rw [norm_div, norm_neg, norm_pow]
        have h_lb : r ^ 2 ≤ ‖w - γ t‖ ^ 2 := by
          gcongr; exact h_dist t ht w hw
        calc
          ‖f t‖ / ‖w - γ t‖ ^ 2 ≤ Cf / r ^ 2 := by
            gcongr
            exact hCf t ht)
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht w hw => by
        have hne : w - γ t ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr (h_dist t ht w hw))
        have hd : HasDerivAt (fun w : ℂ => f t / (w - γ t)) (-f t / (w - γ t) ^ 2) w := by
          have := ((hasDerivAt_id w).sub_const (γ t)).inv hne
          simpa [div_eq_mul_inv, mul_comm, neg_div] using this.const_mul (f t)
        exact hd)
    exact h_deriv.2.differentiableAt.differentiableWithinAt
  have hR_zero : EqOn R 0 U := by
    have hU_pre : IsPreconnected U := pathConnected_compl_parabola.isConnected.isPreconnected
    have h3 : (-3 : ℂ) ∈ U := by
      rintro ⟨t, _, ht⟩
      have := congrArg Complex.re ht
      simp [γ, sq] at this
      nlinarith
    refine (hR_diff.analyticOnNhd hU_open).eqOn_zero_of_preconnected_of_frequently_eq_zero
      hU_pre h3 ?_
    have h_ev : ∀ᶠ w in 𝓝[≠] (-3 : ℂ), R w = 0 := by
      refine nhdsWithin_le_nhds ?_
      filter_upwards [Metric.ball_mem_nhds (-3 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
      refine hR_out w ?_
      rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hw
      have h_tri := norm_add_le (-3 - w) w
      simp only [sub_add_cancel] at h_tri
      have h3n : ‖(-3 : ℂ)‖ = 3 := by norm_num
      linarith
    exact h_ev.frequently
  ext t₀
  simp only [Pi.zero_apply]
  by_cases ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1
  · have hγ_im : ∀ s : ℝ, (γ s).im = s := fun s => by
      simp [γ, sq, ← ofReal_mul]
    have hγ_re : ∀ s : ℝ, (γ s).re = s ^ 2 := fun s => by
      simp [γ, sq]
    let F_eps : ℝ → ℝ → ℂ := fun ε u => f (t₀ + ε * u) *
      ((2 : ℂ) / (((((2 * t₀ + ε * u : ℝ) : ℂ) + Complex.I) * (u : ℂ)) ^ 2 - 1))
    have h_diff_eps : ∀ ε : ℝ, 0 < ε → (∫ u : ℝ, F_eps ε u) = 0 := by
      intro ε hε
      let w₁ : ℂ := γ t₀ - ε
      let w₂ : ℂ := γ t₀ + ε
      have hw₁ : w₁ ∈ U := by
        rintro ⟨t, _, ht⟩
        have him : t = t₀ := by
          have := congrArg Complex.im ht
          simpa [w₁, hγ_im] using this
        have hre : t ^ 2 = t₀ ^ 2 - ε := by
          have := congrArg Complex.re ht
          simpa [w₁, hγ_re] using this
        rw [him] at hre; linarith
      have hw₂ : w₂ ∈ U := by
        rintro ⟨t, _, ht⟩
        have him : t = t₀ := by
          have := congrArg Complex.im ht
          simpa [w₂, hγ_im] using this
        have hre : t ^ 2 = t₀ ^ 2 + ε := by
          have := congrArg Complex.re ht
          simpa [w₂, hγ_re] using this
        rw [him] at hre; linarith
      have hR_sub : R w₁ - R w₂ = 0 := by
        have hw10 : R w₁ = 0 := hR_zero hw₁
        have hw20 : R w₂ = 0 := hR_zero hw₂
        rw [hw10, hw20, sub_zero]
      have h_int1 : Integrable (fun t : ℝ => f t / (w₁ - γ t)) (volume.restrict (Icc (-1 : ℝ) 1)) := by
        refine ContinuousOn.integrableOn_Icc ?_
        refine hf_cont.continuousOn.div (continuous_const.sub hγ_cont).continuousOn fun t ht h => ?_
        exact hw₁ ⟨t, ht, (sub_eq_zero.mp h).symm⟩
      have h_int2 : Integrable (fun t : ℝ => f t / (w₂ - γ t)) (volume.restrict (Icc (-1 : ℝ) 1)) := by
        refine ContinuousOn.integrableOn_Icc ?_
        refine hf_cont.continuousOn.div (continuous_const.sub hγ_cont).continuousOn fun t ht h => ?_
        exact hw₂ ⟨t, ht, (sub_eq_zero.mp h).symm⟩
      have h_rw : R w₁ - R w₂ =
          ∫ t : ℝ, f t * ((2 * (ε : ℂ)) / ((γ t - γ t₀) ^ 2 - (ε : ℂ) ^ 2)) := by
        rw [← integral_sub h_int1 h_int2]
        have h_congr : (∫ t in Icc (-1 : ℝ) 1, f t / (w₁ - γ t) - f t / (w₂ - γ t)) =
            ∫ t in Icc (-1 : ℝ) 1, f t * ((2 * (ε : ℂ)) / ((γ t - γ t₀) ^ 2 - (ε : ℂ) ^ 2)) := by
          refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
          have hne1 : w₁ - γ t ≠ 0 := fun h => hw₁ ⟨t, ht, (sub_eq_zero.mp h).symm⟩
          have hne2 : w₂ - γ t ≠ 0 := fun h => hw₂ ⟨t, ht, (sub_eq_zero.mp h).symm⟩
          have hne3 : (γ t - γ t₀) ^ 2 - (ε : ℂ) ^ 2 ≠ 0 := by
            have hfac : (γ t - γ t₀) ^ 2 - (ε : ℂ) ^ 2 = (w₁ - γ t) * (w₂ - γ t) := by
              simp only [w₁, w₂]; ring
            rw [hfac]
            exact mul_ne_zero hne1 hne2
          rw [div_sub_div _ _ hne1 hne2]
          simp only [w₁, w₂]
          rw [← mul_div_assoc, div_eq_div_iff (mul_ne_zero hne1 hne2) hne3]
          ring
        rw [h_congr]
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
        simp [hf_zero_icc t ht]
      rw [h_rw] at hR_sub
      have h_cov : (∫ t : ℝ, f t * ((2 * (ε : ℂ)) / ((γ t - γ t₀) ^ 2 - (ε : ℂ) ^ 2))) =
          ∫ u : ℝ, F_eps ε u := by
        let g : ℝ → ℂ := fun t => f t * ((2 * (ε : ℂ)) / ((γ t - γ t₀) ^ 2 - (ε : ℂ) ^ 2))
        have h_shift : (∫ t : ℝ, g t) = ∫ s : ℝ, g (t₀ + s) :=
          (integral_add_left_eq_self g t₀).symm
        have h_scale := Measure.integral_comp_mul_left (fun s : ℝ => g (t₀ + s)) ε
        have h_abs : |ε⁻¹| = ε⁻¹ := abs_of_pos (inv_pos.mpr hε)
        rw [h_abs] at h_scale
        have h_mul : (∫ s : ℝ, g (t₀ + s)) = ε • ∫ u : ℝ, g (t₀ + ε * u) := by
          rw [h_scale, ← smul_assoc, smul_eq_mul, mul_inv_cancel₀ hε.ne', one_smul]
        rw [h_shift, h_mul, ← integral_smul]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        let A : ℂ := (((2 * t₀ + ε * u : ℝ) : ℂ) + Complex.I) * (u : ℂ)
        have h_gdiff : γ (t₀ + ε * u) - γ t₀ = (ε : ℂ) * A := by
          simp only [γ, A]; push_cast; ring
        simp only [g, F_eps]
        rw [h_gdiff, real_smul, mul_left_comm, ← mul_div_assoc]
        congr 1
        rw [div_eq_div_iff (by
          rw [show ((ε : ℂ) * A) ^ 2 - (ε : ℂ) ^ 2 = (ε : ℂ) ^ 2 * (A ^ 2 - 1) by ring]
          exact mul_ne_zero (pow_ne_zero 2 (ofReal_ne_zero.mpr hε.ne')) (den_ne _ u)) (den_ne _ u)]
        ring
      rw [← h_cov]
      exact hR_sub
    have h_bd : ∀ ε u : ℝ, ‖F_eps ε u‖ ≤ (6 * Cf) * (1 + u ^ 2)⁻¹ := by
      intro ε u
      by_cases h : t₀ + ε * u ∈ Icc (-1 : ℝ) 1
      · have hq : ‖((2 * t₀ + ε * u : ℝ) : ℂ) + Complex.I‖ ≤ 3 := (norm_add_le _ _).trans (by
          rw [norm_real, norm_I, Real.norm_eq_abs]
          linarith [abs_le.2 (⟨by linarith [ht₀.1, h.1], by linarith [ht₀.2, h.2]⟩ :
            -2 ≤ 2 * t₀ + ε * u ∧ 2 * t₀ + ε * u ≤ 2)])
        rw [norm_mul]
        calc _ ≤ Cf * (2 * 3 * (1 + u ^ 2)⁻¹) :=
              mul_le_mul (hCf _ h) ((norm_frac_le _ u).trans (by gcongr)) (norm_nonneg _) hCf_nonneg
          _ = _ := by ring
      · simp only [F_eps, hf_zero_icc _ h, zero_mul, norm_zero]; positivity
    have hc : ∀ u : ℝ, Continuous fun ε : ℝ => F_eps ε u := fun u =>
      (hf_cont.comp (by fun_prop)).mul (continuous_const.div (by fun_prop) fun _ => den_ne _ u)
    have h_tend := tendsto_integral_filter_of_dominated_convergence
      (fun u => (6 * Cf) * (1 + u ^ 2)⁻¹) (l := 𝓝[>] (0 : ℝ)) (F := F_eps) (f := F_eps 0)
      (Eventually.of_forall fun ε => ((hf_cont.comp (by fun_prop)).mul
        (continuous_const.div (by fun_prop) fun u => den_ne _ u)).aestronglyMeasurable)
      (Eventually.of_forall fun ε => Eventually.of_forall (h_bd ε))
      (integrable_inv_one_add_sq.const_mul _)
      (Eventually.of_forall fun u => (hc u).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have h0 := tendsto_nhds_unique h_tend (tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun ε hε => (h_diff_eps ε hε).symm))
    simp only [F_eps, zero_mul, add_zero, integral_const_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_right (integral_jump_nonzero _)
  · exact hf_zero_out t₀ ht₀
