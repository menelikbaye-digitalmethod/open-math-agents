import OMAStatements.S_mo_347538
import Mathlib

open MeasureTheory Filter Topology Real Complex GaussianFourier
open scoped FourierTransform ComplexConjugate InnerProductSpace ContDiff

namespace OMA_mo_347538

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

private noncomputable def gaussR {d : ℕ} (b : ℝ) (a y : E d) : ℝ :=
  Real.exp (-b * ‖y - a‖ ^ 2)

private noncomputable def gaussC {d : ℕ} (a y : E d) : ℂ :=
  ((Real.exp (-‖y - a‖ ^ 2) : ℝ) : ℂ)

private lemma integrable_rexp_neg_mul_sq_norm {d : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun y : E d => Real.exp (-b * ‖y‖ ^ 2)) (volume : Measure (E d)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E d) (b := (b : ℂ))
    (by simpa using hb) 0 0).norm
  refine h.congr (ae_of_all _ fun y => ?_)
  simp only [zero_mul, add_zero, Complex.norm_exp]
  congr 1
  rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma integrable_gaussR {d : ℕ} {b : ℝ} (hb : 0 < b) (a : E d) :
    Integrable (gaussR b a) (volume : Measure (E d)) :=
  (integrable_rexp_neg_mul_sq_norm (d := d) hb).comp_sub_right a

private lemma memLp_gaussR {d : ℕ} {b : ℝ} (hb : 0 < b) (a : E d) :
    MemLp (gaussR b a) 2 (volume : Measure (E d)) := by
  have hcont : Continuous (gaussR b a) := by
    unfold gaussR; fun_prop
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  have h2 : Integrable (gaussR (2 * b) a) (volume : Measure (E d)) :=
    integrable_gaussR (by linarith) a
  refine h2.congr (ae_of_all _ fun y => ?_)
  simp only [gaussR, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
  congr 1; ring

private lemma memLp_gaussC {d : ℕ} (a : E d) :
    MemLp (gaussC a) 2 (volume : Measure (E d)) := by
  have hcont : Continuous (gaussC a) := by
    unfold gaussC; fun_prop
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  have h2 : Integrable (gaussR 2 a) (volume : Measure (E d)) :=
    integrable_gaussR (by norm_num) a
  refine h2.congr (ae_of_all _ fun y => ?_)
  simp only [gaussR, gaussC, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
  congr 1; ring

private lemma norm_gaussC {d : ℕ} (a y : E d) :
    ‖gaussC a y‖ = Real.exp (-‖y - a‖ ^ 2) := by
  simp only [gaussC, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

private lemma continuous_integral_gaussC_mul {d : ℕ} (g : Lp ℂ 2 (volume : Measure (E d))) :
    Continuous (fun a : E d => ∫ y : E d, gaussC a y * g y) := by
  rw [continuous_iff_continuousAt]
  intro a₀
  let bound : E d → ℝ := fun y => Real.exp 1 * gaussR (1 / 2) a₀ y * ‖g y‖
  have hbound_int : Integrable bound (volume : Measure (E d)) := by
    have h1 : MemLp (fun y => Real.exp 1 * gaussR (1 / 2) a₀ y) 2 (volume : Measure (E d)) :=
      (memLp_gaussR (by norm_num) a₀).const_mul _
    have h2 : MemLp (fun y => ‖g y‖) 2 (volume : Measure (E d)) := (Lp.memLp g).norm
    exact h1.integrable_mul h2
  refine MeasureTheory.continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
  · refine Filter.Eventually.of_forall fun a => ?_
    exact (Continuous.aestronglyMeasurable (by unfold gaussC; fun_prop)).mul
      (Lp.aestronglyMeasurable g)
  · filter_upwards [Metric.ball_mem_nhds a₀ zero_lt_one] with a ha
    have ha' : ‖a - a₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using ha
    filter_upwards with y
    rw [norm_mul, norm_gaussC]
    have htri : ‖y - a₀‖ ≤ ‖y - a‖ + ‖a - a₀‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (y - a) (a - a₀)
    have hsq : ‖y - a₀‖ ^ 2 ≤ 2 * ‖y - a‖ ^ 2 + 2 := by
      have h1 : ‖y - a₀‖ ≤ ‖y - a‖ + 1 := by linarith
      have h2 : 0 ≤ ‖y - a₀‖ := norm_nonneg _
      nlinarith [sq_nonneg (‖y - a‖ - 1)]
    have hexp : Real.exp (-‖y - a‖ ^ 2) ≤ Real.exp 1 * gaussR (1 / 2) a₀ y := by
      rw [gaussR, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
    exact mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
  · filter_upwards with y
    have hc : Continuous (fun a : E d => gaussC a y * g y) := by
      unfold gaussC; fun_prop
    exact hc.continuousAt

private lemma integral_gaussC_conv_mul_eq_zero {d : ℕ}
    (g : Lp ℂ 2 (volume : Measure (E d)))
    (hzero : ∀ a : E d, ∫ y : E d, gaussC a y * g y = 0)
    (ψ : SchwartzMap (E d) ℂ) :
    ∫ y : E d, (∫ a : E d, ψ a * gaussC a y) * g y = 0 := by
  have hint_prod : Integrable (Function.uncurry fun a y : E d => ψ a * gaussC a y * g y)
      ((volume : Measure (E d)).prod (volume : Measure (E d))) := by
    rw [MeasureTheory.integrable_prod_iff]
    · constructor
      · refine ae_of_all _ fun a => ?_
        have h1 : Integrable (fun y => gaussC a y * g y) (volume : Measure (E d)) :=
          (memLp_gaussC a).integrable_mul (Lp.memLp g)
        simpa [mul_assoc] using h1.const_mul (ψ a)
      · let C : ℝ := ((∫ y : E d, Real.exp (-2 * ‖y‖ ^ 2)) + ∫ y : E d, ‖g y‖ ^ 2) / 2
        have hdom : Integrable (fun a : E d => ‖ψ a‖ * C) (volume : Measure (E d)) :=
          ψ.integrable.norm.mul_const C
        refine hdom.mono' ?_ (ae_of_all _ fun a => ?_)
        · have hmeas : AEStronglyMeasurable (Function.uncurry fun a y : E d => ‖ψ a * gaussC a y * g y‖)
              ((volume : Measure (E d)).prod (volume : Measure (E d))) := by
            have h1 : Continuous (fun p : E d × E d => ψ p.1 * gaussC p.1 p.2) := by
              have hc1 : Continuous (fun p : E d × E d => ψ p.1) := ψ.continuous.comp continuous_fst
              have hc2 : Continuous (fun p : E d × E d => gaussC p.1 p.2) := by
                unfold gaussC; fun_prop
              exact hc1.mul hc2
            have h2 : AEStronglyMeasurable (fun p : E d × E d => g p.2)
                ((volume : Measure (E d)).prod (volume : Measure (E d))) :=
              (Lp.aestronglyMeasurable g).comp_snd
            exact (h1.aestronglyMeasurable.mul h2).norm
          exact hmeas.integral_prod_right'
        · rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
          have hpull : (∫ y : E d, ‖ψ a * gaussC a y * g y‖) =
              ‖ψ a‖ * ∫ y : E d, ‖gaussC a y‖ * ‖g y‖ := by
            rw [← MeasureTheory.integral_const_mul]
            congr 1; ext y; simp [norm_mul, mul_assoc]
          dsimp only [Function.uncurry]
          rw [hpull]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          have h1 : Integrable (fun y : E d => ‖gaussC a y‖ * ‖g y‖) (volume : Measure (E d)) :=
            (memLp_gaussC a).norm.integrable_mul (Lp.memLp g).norm
          have h2 : Integrable (fun y : E d => (‖gaussC a y‖ ^ 2 + ‖g y‖ ^ 2) / 2)
              (volume : Measure (E d)) := by
            have ha : Integrable (fun y : E d => ‖gaussC a y‖ ^ 2) (volume : Measure (E d)) :=
              (memLp_two_iff_integrable_sq_norm (memLp_gaussC a).aestronglyMeasurable).mp (memLp_gaussC a)
            have hg : Integrable (fun y : E d => ‖g y‖ ^ 2) (volume : Measure (E d)) :=
              (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
            exact (ha.add hg).div_const 2
          calc ∫ y : E d, ‖gaussC a y‖ * ‖g y‖
              ≤ ∫ y : E d, (‖gaussC a y‖ ^ 2 + ‖g y‖ ^ 2) / 2 := by
                refine integral_mono h1 h2 fun y => ?_
                nlinarith [sq_nonneg (‖gaussC a y‖ - ‖g y‖)]
            _ = ((∫ y : E d, ‖gaussC a y‖ ^ 2) + ∫ y : E d, ‖g y‖ ^ 2) / 2 := by
                rw [integral_div, integral_add
                  ((memLp_two_iff_integrable_sq_norm (memLp_gaussC a).aestronglyMeasurable).mp (memLp_gaussC a))
                  ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g))]
            _ = C := by
                congr 2
                have heq : (fun y : E d => ‖gaussC a y‖ ^ 2) = fun y => Real.exp (-2 * ‖y - a‖ ^ 2) := by
                  ext y
                  rw [norm_gaussC, ← Real.exp_nat_mul]
                  congr 1; ring
                rw [heq, MeasureTheory.integral_sub_right_eq_self (fun y : E d => Real.exp (-2 * ‖y‖ ^ 2)) a]
    · have h1 : Continuous (fun p : E d × E d => ψ p.1 * gaussC p.1 p.2) := by
        have hc1 : Continuous (fun p : E d × E d => ψ p.1) := ψ.continuous.comp continuous_fst
        have hc2 : Continuous (fun p : E d × E d => gaussC p.1 p.2) := by
          unfold gaussC; fun_prop
        exact hc1.mul hc2
      have h2 : AEStronglyMeasurable (fun p : E d × E d => g p.2)
          ((volume : Measure (E d)).prod (volume : Measure (E d))) :=
        (Lp.aestronglyMeasurable g).comp_snd
      exact h1.aestronglyMeasurable.mul h2
  calc ∫ y : E d, (∫ a : E d, ψ a * gaussC a y) * g y
      = ∫ y : E d, ∫ a : E d, ψ a * gaussC a y * g y := by
        congr 1; ext y
        rw [← MeasureTheory.integral_mul_const]
    _ = ∫ a : E d, ∫ y : E d, ψ a * gaussC a y * g y :=
        (MeasureTheory.integral_integral_swap hint_prod).symm
    _ = ∫ a : E d, ψ a * ∫ y : E d, gaussC a y * g y := by
        congr 1; ext a
        simp_rw [mul_assoc]
        exact MeasureTheory.integral_const_mul (ψ a) _
    _ = 0 := by simp [hzero]

private lemma gauss_fourier_eval {d : ℕ} (ξ y : E d) :
    ∫ a : E d, Complex.exp (↑(2 * Real.pi * ⟪ξ, a⟫_ℝ) * Complex.I) * gaussC a y =
      Complex.exp (↑(2 * Real.pi * ⟪ξ, y⟫_ℝ) * Complex.I) *
        ((Real.pi : ℂ) ^ (Module.finrank ℝ (E d) / 2 : ℂ) *
          Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2)) := by
  have hsub := MeasureTheory.integral_sub_left_eq_self
    (fun u : E d => Complex.exp (↑(2 * Real.pi * ⟪ξ, y - u⟫_ℝ) * Complex.I) *
      ((Real.exp (-‖u‖ ^ 2) : ℝ) : ℂ)) (volume : Measure (E d)) y
  have hlhs : (∫ a : E d, Complex.exp (↑(2 * Real.pi * ⟪ξ, a⟫_ℝ) * Complex.I) * gaussC a y) =
      ∫ u : E d, Complex.exp (↑(2 * Real.pi * ⟪ξ, y - u⟫_ℝ) * Complex.I) *
        ((Real.exp (-‖u‖ ^ 2) : ℝ) : ℂ) := by
    rw [← hsub]
    congr 1; ext a
    simp [gaussC, sub_sub_cancel]
  rw [hlhs]
  have hsplit : (fun u : E d => Complex.exp (↑(2 * Real.pi * ⟪ξ, y - u⟫_ℝ) * Complex.I) *
        ((Real.exp (-‖u‖ ^ 2) : ℝ) : ℂ)) =
      fun u : E d => Complex.exp (↑(2 * Real.pi * ⟪ξ, y⟫_ℝ) * Complex.I) *
        (Complex.exp (↑(-(2 * Real.pi * ⟪u, ξ⟫_ℝ)) * Complex.I) *
          Complex.exp (-(1 : ℂ) * (‖u‖ : ℂ) ^ 2)) := by
    ext u
    rw [inner_sub_right, real_inner_comm ξ u, Complex.ofReal_exp, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hsplit, MeasureTheory.integral_const_mul]
  congr 1
  have hfg := fourier_gaussian_innerProductSpace (V := E d) (b := (1 : ℂ)) (by norm_num) ξ
  simp only [div_one] at hfg
  rw [← hfg, Real.fourier_eq']
  congr 1; ext u
  simp only [smul_eq_mul]
  congr 1; congr 1
  push_cast; ring

private lemma conv_fourierInv_gaussC {d : ℕ}
    {η : E d → ℂ} (hη_cs : HasCompactSupport η) (hη_cd : ContDiff ℝ ∞ η) :
    ∃ ψ : SchwartzMap (E d) ℂ, ∀ y : E d,
      ∫ a : E d, ψ a * gaussC a y = starRingEnd ℂ ((𝓕⁻ (hη_cs.toSchwartzMap hη_cd)) y) := by
  let ηtilde : E d → ℂ := fun ξ => starRingEnd ℂ (η (-ξ))
  have hηtilde_cs : HasCompactSupport ηtilde := by
    have h1 : HasCompactSupport (fun ξ : E d => η (-ξ)) :=
      hη_cs.comp_homeomorph (Homeomorph.neg (E d))
    exact h1.comp_left (map_zero _)
  have hηtilde_cd : ContDiff ℝ ∞ ηtilde :=
    Complex.conjCLE.contDiff.comp (hη_cd.comp contDiff_neg)
  let c₀ : ℂ := (Real.pi : ℂ) ^ (-(Module.finrank ℝ (E d) / 2 : ℂ))
  let w : E d → ℂ := fun ξ => c₀ * ((Real.exp (Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ)
  have hw_cd : ContDiff ℝ ∞ w := by
    have hnsq : ContDiff ℝ ∞ (fun ξ : E d => ‖ξ‖ ^ 2) := contDiff_norm_sq ℝ
    have hexp : ContDiff ℝ ∞ (fun ξ : E d => Real.exp (Real.pi ^ 2 * ‖ξ‖ ^ 2)) :=
      Real.contDiff_exp.comp (contDiff_const.mul hnsq)
    exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hexp)
  let ψhat_fn : E d → ℂ := fun ξ => w ξ * ηtilde ξ
  have hψhat_cs : HasCompactSupport ψhat_fn := hηtilde_cs.mul_left
  have hψhat_cd : ContDiff ℝ ∞ ψhat_fn := hw_cd.mul hηtilde_cd
  let ψhat : SchwartzMap (E d) ℂ := hψhat_cs.toSchwartzMap hψhat_cd
  refine ⟨𝓕⁻ ψhat, fun y => ?_⟩
  have hψ_eval : ∀ a : E d, (𝓕⁻ ψhat) a =
      ∫ ξ : E d, Complex.exp (↑(2 * Real.pi * ⟪ξ, a⟫_ℝ) * Complex.I) * ψhat ξ := fun a => by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    simp [smul_eq_mul]
  have hint_prod : Integrable
      (Function.uncurry fun a ξ : E d =>
        Complex.exp (↑(2 * Real.pi * ⟪ξ, a⟫_ℝ) * Complex.I) * ψhat ξ * gaussC a y)
      ((volume : Measure (E d)).prod (volume : Measure (E d))) := by
    have hnorm_eq : ∀ p : E d × E d,
        ‖Complex.exp (↑(2 * Real.pi * ⟪p.2, p.1⟫_ℝ) * Complex.I) * ψhat p.2 * gaussC p.1 y‖ =
          Real.exp (-‖y - p.1‖ ^ 2) * ‖ψhat p.2‖ := fun p => by
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_gaussC, mul_comm]
    have hdom : Integrable (fun p : E d × E d => Real.exp (-‖y - p.1‖ ^ 2) * ‖ψhat p.2‖)
        ((volume : Measure (E d)).prod (volume : Measure (E d))) := by
      have h1 : Integrable (fun a : E d => Real.exp (-‖y - a‖ ^ 2)) (volume : Measure (E d)) := by
        simpa [gaussR] using (integrable_rexp_neg_mul_sq_norm (d := d) zero_lt_one).comp_sub_left y
      exact h1.mul_prod ψhat.integrable.norm
    have hcont : Continuous (fun p : E d × E d =>
        Complex.exp (↑(2 * Real.pi * ⟪p.2, p.1⟫_ℝ) * Complex.I) * ψhat p.2 * gaussC p.1 y) := by
      have hc1 : Continuous (fun p : E d × E d =>
          Complex.exp (↑(2 * Real.pi * ⟪p.2, p.1⟫_ℝ) * Complex.I)) := by fun_prop
      have hc2 : Continuous (fun p : E d × E d => ψhat p.2) := ψhat.continuous.comp continuous_snd
      have hc3 : Continuous (fun p : E d × E d => gaussC p.1 y) := by unfold gaussC; fun_prop
      exact (hc1.mul hc2).mul hc3
    exact hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun p => (hnorm_eq p).le)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcancel : ∀ ξ : E d,
      ψhat ξ * ((Real.pi : ℂ) ^ (Module.finrank ℝ (E d) / 2 : ℂ) *
        Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2)) = ηtilde ξ := fun ξ => by
    change c₀ * ((Real.exp (Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * ηtilde ξ *
      ((Real.pi : ℂ) ^ (Module.finrank ℝ (E d) / 2 : ℂ) *
        Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2)) = ηtilde ξ
    have hc1 : c₀ * (Real.pi : ℂ) ^ (Module.finrank ℝ (E d) / 2 : ℂ) = 1 := by
      dsimp only [c₀]
      rw [← Complex.cpow_add _ _ hpi_ne, neg_add_cancel, Complex.cpow_zero]
    have hc2 : ((Real.exp (Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
        Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2) = 1 := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      have h0 : ((Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) + -(Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 = 0 := by
        push_cast; ring
      rw [h0, Complex.exp_zero]
    calc c₀ * ((Real.exp (Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * ηtilde ξ *
          ((Real.pi : ℂ) ^ (Module.finrank ℝ (E d) / 2 : ℂ) *
            Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2))
        = (c₀ * (Real.pi : ℂ) ^ (Module.finrank ℝ (E d) / 2 : ℂ)) *
          (((Real.exp (Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
            Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2)) * ηtilde ξ := by ring
      _ = ηtilde ξ := by rw [hc1, hc2, one_mul, one_mul]
  calc ∫ a : E d, (𝓕⁻ ψhat) a * gaussC a y
      = ∫ a : E d, ∫ ξ : E d,
          Complex.exp (↑(2 * Real.pi * ⟪ξ, a⟫_ℝ) * Complex.I) * ψhat ξ * gaussC a y := by
        congr 1; ext a
        rw [hψ_eval a, ← MeasureTheory.integral_mul_const]
    _ = ∫ ξ : E d, ∫ a : E d,
          Complex.exp (↑(2 * Real.pi * ⟪ξ, a⟫_ℝ) * Complex.I) * ψhat ξ * gaussC a y :=
        MeasureTheory.integral_integral_swap hint_prod
    _ = ∫ ξ : E d, ψhat ξ * ∫ a : E d,
          Complex.exp (↑(2 * Real.pi * ⟪ξ, a⟫_ℝ) * Complex.I) * gaussC a y := by
        congr 1; ext ξ
        rw [← MeasureTheory.integral_const_mul]
        congr 1; ext a; ring
    _ = ∫ ξ : E d, Complex.exp (↑(2 * Real.pi * ⟪ξ, y⟫_ℝ) * Complex.I) * ηtilde ξ := by
        congr 1; ext ξ
        rw [gauss_fourier_eval ξ y]
        calc ψhat ξ * (Complex.exp (↑(2 * Real.pi * ⟪ξ, y⟫_ℝ) * Complex.I) *
              ((Real.pi : ℂ) ^ (Module.finrank ℝ (E d) / 2 : ℂ) *
                Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2)))
            = Complex.exp (↑(2 * Real.pi * ⟪ξ, y⟫_ℝ) * Complex.I) *
              (ψhat ξ * ((Real.pi : ℂ) ^ (Module.finrank ℝ (E d) / 2 : ℂ) *
                Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2))) := by ring
          _ = Complex.exp (↑(2 * Real.pi * ⟪ξ, y⟫_ℝ) * Complex.I) * ηtilde ξ := by
              rw [hcancel ξ]
    _ = starRingEnd ℂ ((𝓕⁻ (hη_cs.toSchwartzMap hη_cd)) y) := by
        rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', ← integral_conj]
        have hneg := MeasureTheory.integral_neg_eq_self
          (fun ξ : E d => starRingEnd ℂ
            (Complex.exp (↑(2 * Real.pi * ⟪ξ, y⟫_ℝ) * Complex.I) • η ξ))
          (volume : Measure (E d))
        have hrhs : (∫ x : E d, starRingEnd ℂ
              (Complex.exp (↑(2 * Real.pi * ⟪x, y⟫_ℝ) * Complex.I) •
                (hη_cs.toSchwartzMap hη_cd) x)) =
            ∫ x : E d, starRingEnd ℂ
              (Complex.exp (↑(2 * Real.pi * ⟪x, y⟫_ℝ) * Complex.I) • η x) := rfl
        rw [hrhs, ← hneg]
        congr 1; ext ξ
        simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, inner_neg_left,
          mul_neg, Complex.ofReal_neg, neg_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
          neg_neg, ηtilde]

private lemma eq_zero_of_ortho_gaussC {d : ℕ}
    {x : ℕ → E d} (hx : DenseRange x)
    {hG : ∀ n : ℕ, MemLp (gaussC (x n)) 2 (volume : Measure (E d))}
    {g : Lp ℂ 2 (volume : Measure (E d))}
    (hortho : ∀ n : ℕ, ⟪(hG n).toLp _, g⟫_ℂ = 0) :
    g = 0 := by
  have hzero_seq : ∀ n : ℕ, ∫ y : E d, gaussC (x n) y * g y = 0 := fun n => by
    have h1 := hortho n
    rw [MeasureTheory.L2.inner_def] at h1
    rw [← h1]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [(hG n).coeFn_toLp] with y hy
    rw [hy, RCLike.inner_apply]
    simp only [gaussC, Complex.conj_ofReal, mul_comm]
  have hzero_all : ∀ a : E d, ∫ y : E d, gaussC a y * g y = 0 := by
    have hcont := continuous_integral_gaussC_mul g
    have heq : (fun a : E d => ∫ y : E d, gaussC a y * g y) = fun _ => 0 :=
      hx.equalizer hcont continuous_const (funext hzero_seq)
    intro a
    exact congrFun heq a
  have hinner_cc : ∀ {η : E d → ℂ} (hη_cs : HasCompactSupport η) (hη_cd : ContDiff ℝ ∞ η),
      ⟪(hη_cs.toSchwartzMap hη_cd).toLp 2 (volume : Measure (E d)), 𝓕 g⟫_ℂ = 0 := by
    intro η hη_cs hη_cd
    let ηS : SchwartzMap (E d) ℂ := hη_cs.toSchwartzMap hη_cd
    obtain ⟨ψ, hψ⟩ := conv_fourierInv_gaussC hη_cs hη_cd
    have hpl : ⟪ηS.toLp 2 (volume : Measure (E d)), 𝓕 g⟫_ℂ =
        ⟪(𝓕⁻ ηS).toLp 2 (volume : Measure (E d)), g⟫_ℂ := by
      have hff : 𝓕 (𝓕⁻ (ηS.toLp 2 (volume : Measure (E d)))) = ηS.toLp 2 (volume : Measure (E d)) :=
        (MeasureTheory.Lp.fourierTransformₗᵢ (E d) ℂ).apply_symm_apply _
      conv_lhs => rw [← hff]
      rw [MeasureTheory.Lp.inner_fourier_eq, SchwartzMap.toLp_fourierInv_eq]
    rw [hpl, MeasureTheory.L2.inner_def]
    have hcongr : ∫ y : E d, ⟪((𝓕⁻ ηS).toLp 2 (volume : Measure (E d)) : E d → ℂ) y, g y⟫_ℂ =
        ∫ y : E d, (∫ a : E d, ψ a * gaussC a y) * g y := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [(𝓕⁻ ηS).coeFn_toLp 2 (volume : Measure (E d))] with y hy
      rw [hy, RCLike.inner_apply, hψ y, mul_comm]
    rw [hcongr]
    exact integral_gaussC_conv_mul_eq_zero g hzero_all ψ
  let Fg : Lp ℂ 2 (volume : Measure (E d)) := 𝓕 g
  have hFg_zero : Fg = 0 := by
    by_contra hne
    have hpos : 0 < ‖Fg‖ := norm_pos_iff.mpr hne
    obtain ⟨η, hη_cs, hη_cd, hη_close⟩ :=
      MemLp.exist_eLpNorm_sub_le (p := 2) (by norm_num) (by norm_num)
        (Lp.memLp Fg) (half_pos hpos)
    let ηLp : Lp ℂ 2 (volume : Measure (E d)) := (hη_cs.toSchwartzMap hη_cd).toLp 2 volume
    have hdist : ‖Fg - ηLp‖ ≤ ‖Fg‖ / 2 := by
      have hae : ((Fg - ηLp : Lp ℂ 2 (volume : Measure (E d))) : E d → ℂ) =ᵐ[volume]
          fun y => (Fg : E d → ℂ) y - η y := by
        filter_upwards [Lp.coeFn_sub Fg ηLp,
          (hη_cs.toSchwartzMap hη_cd).coeFn_toLp 2 (volume : Measure (E d))] with y hy1 hy2
        rw [hy1, Pi.sub_apply, hy2]
        rfl
      rw [Lp.norm_def, eLpNorm_congr_ae hae]
      calc (eLpNorm (fun y => (Fg : E d → ℂ) y - η y) 2 volume).toReal
          ≤ (ENNReal.ofReal (‖Fg‖ / 2)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hη_close
        _ = ‖Fg‖ / 2 := ENNReal.toReal_ofReal (half_pos hpos).le
    have hsq : ‖Fg‖ ^ 2 ≤ ‖Fg - ηLp‖ * ‖Fg‖ := by
      have h1 : ⟪Fg - ηLp, Fg⟫_ℂ = ((‖Fg‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_sub_left, hinner_cc hη_cs hη_cd, sub_zero, inner_self_eq_norm_sq_to_K]
        norm_cast
      have h2 := congrArg Complex.re h1
      simp only [Complex.ofReal_re] at h2
      have h3 : (⟪Fg - ηLp, Fg⟫_ℂ).re ≤ ‖⟪Fg - ηLp, Fg⟫_ℂ‖ := Complex.re_le_norm _
      have h4 : ‖⟪Fg - ηLp, Fg⟫_ℂ‖ ≤ ‖Fg - ηLp‖ * ‖Fg‖ := norm_inner_le_norm _ _
      linarith
    have hle : ‖Fg‖ ≤ ‖Fg‖ / 2 := by nlinarith
    linarith
  have hnorm0 : ‖g‖ = 0 := by
    rw [← MeasureTheory.Lp.norm_fourier_eq g]
    change ‖Fg‖ = 0
    rw [hFg_zero, norm_zero]
  exact norm_eq_zero.mp hnorm0

end OMA_mo_347538

theorem OMA.solution : type_of% @OMA.S_mo_347538.main := by
  intro d
  obtain ⟨x, hx⟩ := TopologicalSpace.exists_dense_seq (EuclideanSpace ℝ (Fin d))
  have hG : ∀ n : ℕ, MeasureTheory.MemLp
      (fun y : EuclideanSpace ℝ (Fin d) => ((Real.exp (-‖y - x n‖ ^ 2) : ℝ) : ℂ)) 2
      MeasureTheory.volume := fun n => OMA_mo_347538.memLp_gaussC (x n)
  refine ⟨x, hG, ?_⟩
  set K : Submodule ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
    (Submodule.span ℂ (Set.range fun n : ℕ => (hG n).toLp _)).topologicalClosure
  rw [Submodule.eq_top_iff']
  intro f
  have hK_closed : IsClosed (K : Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) :=
    Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace K := hK_closed.completeSpace_coe
  obtain ⟨u, huK, v, hvO, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := K) f
  have hortho : ∀ n : ℕ, ⟪(hG n).toLp _, v⟫_ℂ = 0 := fun n => by
    have hmemK : (hG n).toLp _ ∈ K :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)
    exact (Submodule.mem_orthogonal K v).mp hvO _ hmemK
  have hv0 : v = 0 := OMA_mo_347538.eq_zero_of_ortho_gaussC hx hortho
  simpa [hv0] using huK
