import OMAStatements.S_mo_206023

open MeasureTheory Filter Set Topology
open scoped Interval

namespace GaussianSmearing

open OMA.S_mo_206023

lemma normKernel {b R : ℝ} (hb : 0 ≤ b) (ζ : ℂ) (hq : ‖ζ‖ ≤ R) (t : ℝ) :
    ‖gaussianKernel b ζ t‖ ≤ Real.exp (2 * b * R ^ 2) * Real.exp (-(b / 2) * t ^ 2) := by
  have hR : 0 ≤ R := (norm_nonneg ζ).trans hq
  have hre := (Complex.abs_re_le_norm ζ).trans hq
  have him := (Complex.abs_im_le_norm ζ).trans hq
  have hre2 : ζ.re ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg hR] using hre)
  have him2 : ζ.im ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg hR] using him)
  have hsq : t ^ 2 / 2 - ζ.re ^ 2 ≤ (t - ζ.re) ^ 2 := by
    nlinarith [sq_nonneg (t - 2 * ζ.re)]
  have hr : (-(b : ℂ) * (((t : ℂ) - ζ) ^ 2)).re =
      -b * ((t - ζ.re) ^ 2 - ζ.im ^ 2) := by
    simp [pow_two, Complex.mul_re, Complex.sub_re, Complex.sub_im]
  rw [gaussianKernel, Complex.norm_exp, hr, ← Real.exp_add, Real.exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_left hsq hb, mul_le_mul_of_nonneg_left hre2 hb,
    mul_le_mul_of_nonneg_left him2 hb]

set_option maxHeartbeats 1000000 in
lemma riemannAgrees {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    {f : ℝ → A} (hc : Continuous f) (hf : Integrable f) : RiemannAgrees f := by
  constructor
  · intro a b hab
    let e := MeasurableEquiv.funUnique (Fin 1) ℝ
    have he : e ⁻¹' Ioc a b = (intervalBox a b hab : Set (Fin 1 → ℝ)) := by
      ext v
      simp [e, intervalBox, BoxIntegral.Box.mem_def, Fin.forall_fin_one]
    rw [intervalIntegral.integral_of_le hab.le, ←
      (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
        e.measurableEmbedding f (Ioc a b), he]
    have hcont : Continuous (fun v : Fin 1 → ℝ ↦ f (v 0)) :=
      hc.comp (continuous_apply (0 : Fin 1))
    exact hcont.continuousOn.hasBoxIntegral (I := intervalBox a b hab)
      (volume : Measure (Fin 1 → ℝ)) BoxIntegral.IntegrationParams.Riemann
  · exact intervalIntegral_tendsto_integral hf Filter.tendsto_fst Filter.tendsto_snd

variable {A : Type} [NonUnitalCStarAlgebra A]
variable {α : ℝ → A ≃⋆ₐ[ℂ] A} {x : A}

lemma integrandContinuous (hα : Continuous (fun t ↦ α t x)) (b : ℝ) (ζ : ℂ) :
    Continuous (integrand α x b ζ) := by
  unfold integrand
  apply Continuous.smul _ hα
  unfold gaussianKernel
  fun_prop

lemma integrandIntegrable (hα : Continuous (fun t ↦ α t x)) {b : ℝ} (hb : 0 < b) (ζ : ℂ) :
    Integrable (integrand α x b ζ) := by
  have hG : Integrable (fun t : ℝ ↦ Real.exp (-(b / 2) * t ^ 2)) :=
    integrable_exp_neg_mul_sq (half_pos hb)
  refine (hG.const_mul (‖x‖ * Real.exp (2 * b * ‖ζ‖ ^ 2))).mono'
    (integrandContinuous hα b ζ).aestronglyMeasurable ?_
  filter_upwards [] with t
  rw [integrand, norm_smul, StarAlgEquiv.norm_map, mul_comm _ ‖x‖, mul_assoc]
  exact mul_le_mul_of_nonneg_left (normKernel hb.le ζ le_rfl t) (norm_nonneg x)

noncomputable def derivativeIntegrand (α : ℝ → A ≃⋆ₐ[ℂ] A) (x : A)
    (b : ℝ) (ζ : ℂ) (t : ℝ) : A :=
  (2 * (b : ℂ) * ((t : ℂ) - ζ) * gaussianKernel b ζ t) • α t x

lemma derivIntegrand (b : ℝ) (ζ : ℂ) (t : ℝ) :
    HasDerivAt (fun w ↦ integrand α x b w t) (derivativeIntegrand α x b ζ t) ζ := by
  have h := ((hasDerivAt_const ζ (t : ℂ)).sub (hasDerivAt_id ζ)).pow 2
  have h' := (h.const_mul (-(b : ℂ))).cexp.smul_const (α t x)
  unfold integrand
  refine h'.congr_deriv ?_
  simp only [derivativeIntegrand, gaussianKernel, Pi.sub_apply, Pi.pow_apply, id_eq]
  congr 1
  ring

lemma derivNormBound {b R : ℝ} (hb : 0 ≤ b) (ζ : ℂ) (hR : ‖ζ‖ ≤ R) (t : ℝ) :
    ‖derivativeIntegrand α x b ζ t‖ ≤
      (2 * b * ‖x‖ * Real.exp (2 * b * R ^ 2)) *
        ((|t| + R) * Real.exp (-(b / 2) * t ^ 2)) := by
  have ht : ‖(t : ℂ) - ζ‖ ≤ |t| + R := by
    simpa [Real.norm_eq_abs] using
      (norm_sub_le (t : ℂ) ζ).trans (add_le_add_right hR ‖(t : ℂ)‖)
  rw [derivativeIntegrand, norm_smul, norm_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb,
    StarAlgEquiv.norm_map]
  have hR₀ : 0 ≤ R := (norm_nonneg ζ).trans hR
  calc
    _ ≤ (2 * b * (|t| + R) * (Real.exp (2 * b * R ^ 2) * Real.exp (-(b / 2) * t ^ 2))) *
        ‖x‖ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity)) (normKernel hb ζ hR t)
          (norm_nonneg _) (by positivity))
        (norm_nonneg x)
    _ = _ := by ring

lemma derivEnvelopeIntegrable {b : ℝ} (hb : 0 < b) (R C : ℝ) :
    Integrable (fun t : ℝ ↦ C * ((|t| + R) * Real.exp (-(b / 2) * t ^ 2))) := by
  have hG : Integrable (fun t : ℝ ↦ Real.exp (-(b / 2) * t ^ 2)) :=
    integrable_exp_neg_mul_sq (half_pos hb)
  have htG : Integrable (fun t : ℝ ↦ |t| * Real.exp (-(b / 2) * t ^ 2)) := by
    simpa [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] using
      (integrable_mul_exp_neg_mul_sq (half_pos hb)).norm
  convert ((htG.add (hG.const_mul R)).const_mul C) using 1
  ext t
  simp only [Pi.add_apply]
  ring

lemma differentiableSmear (hα : Continuous (fun t ↦ α t x)) {n : ℕ} (hn : 0 < n) :
    Differentiable ℂ (smear α x n) := by
  have hb : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold smear
  apply Differentiable.const_smul
  intro ζ
  let R := ‖ζ‖ + 1
  let C := 2 * (n : ℝ) * ‖x‖ * Real.exp (2 * (n : ℝ) * R ^ 2)
  have hmeas : AEStronglyMeasurable (derivativeIntegrand α x n ζ) volume := by
    apply Continuous.aestronglyMeasurable
    unfold derivativeIntegrand
    apply Continuous.smul _ hα
    unfold gaussianKernel
    fun_prop
  have hbnd : ∀ᵐ t : ℝ ∂volume, ∀ w ∈ Metric.ball ζ 1,
      ‖derivativeIntegrand α x n w t‖ ≤
        C * ((|t| + R) * Real.exp (-((n : ℝ) / 2) * t ^ 2)) := by
    filter_upwards [] with t w hw
    have hw' : ‖w - ζ‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hwr : ‖w‖ ≤ R := by
      dsimp [R]
      have hadd := norm_add_le (w - ζ) ζ
      rw [sub_add_cancel] at hadd
      linarith
    exact derivNormBound hb.le w hwr t
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds ζ zero_lt_one)
    (Eventually.of_forall (fun w ↦ (integrandContinuous hα n w).aestronglyMeasurable))
    (integrandIntegrable hα hb ζ) hmeas hbnd (derivEnvelopeIntegrable hb R C)
    (Eventually.of_forall (fun t w _ ↦ derivIntegrand n w t))).2.differentiableAt

lemma extension (hα : Continuous (fun t ↦ α t x))
    (hadd : ∀ s t y, α (s + t) y = α s (α t y)) {n : ℕ} (hn : 0 < n) (s : ℝ) :
    smear α x n (s : ℂ) = α s (smear α x n 0) := by
  have hb : 0 < (n : ℝ) := by exact_mod_cast hn
  let L : A →L[ℂ] A :=
    { toFun := α s
      map_add' := map_add _
      map_smul' := map_smul _
      cont := (StarAlgEquiv.isometry (α s)).continuous }
  have hshift :
      (∫ t, integrand α x n (s : ℂ) t) = ∫ t, L (integrand α x n 0 t) := by
    calc
      _ = ∫ t, integrand α x n (s : ℂ) (s + t) := (integral_add_left_eq_self _ s).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with t
        change integrand α x n (s : ℂ) (s + t) = α s (integrand α x n 0 t)
        simp [integrand, gaussianKernel, hadd, add_sub_cancel_left]
  rw [smear, smear, hshift, L.integral_comp_comm (integrandIntegrable hα hb 0), map_smul]
  rfl

lemma entireUnique {F G : ℂ → A} (hF : AnalyticOnNhd ℂ F univ)
    (hG : AnalyticOnNhd ℂ G univ) (h : ∀ t : ℝ, F (t : ℂ) = G (t : ℂ)) : F = G := by
  have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
      have ht' : t ≠ 0 := ne_of_gt ht
      simpa using ht'
  exact hF.eq_of_frequently_eq hG (ht.frequently (Eventually.of_forall h).frequently)

end GaussianSmearing

open OMA.S_mo_206023 GaussianSmearing

theorem OMA.solution : type_of% @OMA.S_mo_206023.main := by
  intro A _ α _ hadd hα x n hn
  have hb : 0 < (n : ℝ) := by exact_mod_cast hn
  have ha : AnalyticOnNhd ℂ (smear α x n) univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr (differentiableSmear (hα x) hn)
  have he := extension (hα x) hadd hn
  refine ⟨fun ζ ↦ ⟨integrandIntegrable (hα x) hb ζ, ?_⟩, ha, he, ?_⟩
  · exact riemannAgrees (integrandContinuous (hα x) n ζ) (integrandIntegrable (hα x) hb ζ)
  · exact fun F hF hF' ↦ entireUnique hF ha (fun t ↦ (hF' t).trans (he t).symm)
