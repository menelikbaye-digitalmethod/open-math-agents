import OMAStatements.S_mo_322728
import Mathlib

namespace OMA.W232_322728

open MeasureTheory ProbabilityTheory

lemma gint (c : ℝ) (hc : c < 1 / 2) :
    ∫ y, Real.exp (c * y ^ 2) ∂(gaussianReal 0 1) =
      Real.sqrt (Real.pi / (1 / 2 - c)) / Real.sqrt (2 * Real.pi) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have e : ∀ y : ℝ, gaussianPDFReal 0 1 y • Real.exp (c * y ^ 2)
      = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - c) * y ^ 2) := by
    intro y
    rw [gaussianPDFReal_def, smul_eq_mul, mul_assoc, ← Real.exp_add]
    congr 2
    · simp
    · simp; ring
  simp_rw [e]
  rw [integral_const_mul, integral_gaussian]
  ring

lemma gintegrable (c : ℝ) (hc : c < 1 / 2) :
    Integrable (fun y => Real.exp (c * y ^ 2)) (gaussianReal 0 1) := by
  by_contra h
  have h1 := integral_undef h
  rw [gint c hc] at h1
  have : 0 < Real.sqrt (Real.pi / (1 / 2 - c)) / Real.sqrt (2 * Real.pi) := by
    apply div_pos
    · apply Real.sqrt_pos.mpr; apply div_pos Real.pi_pos; linarith
    · apply Real.sqrt_pos.mpr; linarith [Real.pi_pos]
  linarith

end OMA.W232_322728

open MeasureTheory ProbabilityTheory OMA.W232_322728 in
theorem OMA.solution : type_of% @OMA.S_mo_322728.main := by
  intro d δ p q hδ hpq hpδ μ a ha hab
  have hp : 0 < p := hpq.pos
  have hq1 : 1 ≤ q := hpq.symm.lt.le
  have hq : 0 < q := hpq.symm.pos
  set F : (Fin d → ℝ) → ℝ := fun x => Real.exp (δ * ∑ i, (x i) ^ 2) with hF
  have hFc : Continuous F := by rw [hF]; fun_prop
  have hFp : ∀ x, F x ^ p = ∏ i, Real.exp ((p * δ) * (x i) ^ 2) := by
    intro x
    rw [hF]
    simp only
    rw [← Real.exp_mul, ← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hint : Integrable (fun x => F x ^ p) μ := by
    simp_rw [hFp]
    exact Integrable.fintype_prod (f := fun _ y => Real.exp ((p * δ) * y ^ 2))
      (fun _ => gintegrable _ hpδ)
  have hFint : ∫ x, F x ^ p ∂μ =
      (Real.sqrt (Real.pi / (1 / 2 - p * δ)) / Real.sqrt (2 * Real.pi)) ^ d := by
    simp_rw [hFp]
    rw [integral_fintype_prod_eq_prod (f := fun _ y => Real.exp ((p * δ) * y ^ 2))]
    simp only [gint _ hpδ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hFmem : MemLp F (ENNReal.ofReal p) μ := by
    rw [← integrable_norm_rpow_iff hFc.aestronglyMeasurable (by simpa using hp) ENNReal.ofReal_ne_top]
    rw [ENNReal.toReal_ofReal hp.le]
    refine hint.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hamem : ∀ r : ENNReal, MemLp a r μ := fun r => memLp_of_bounded hab ha r
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)
    (hab.mono fun x hx => hx.1) hFmem (hamem _)
  rw [hFint] at hH
  refine hH.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (pow_nonneg (div_nonneg
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) _) _))
  apply Real.rpow_le_rpow (integral_nonneg_of_ae ?_) ?_ (by positivity)
  · exact hab.mono fun x hx => Real.rpow_nonneg hx.1 _
  · apply integral_mono_ae
    · have hm : AEStronglyMeasurable (fun x => a x ^ q) μ :=
        (ha.aemeasurable.pow_const q).aestronglyMeasurable
      have : ∀ᵐ x ∂μ, (fun x => a x ^ q) x ∈ Set.Icc (0 : ℝ) 1 := hab.mono fun x hx =>
        ⟨Real.rpow_nonneg hx.1 _, Real.rpow_le_one hx.1 hx.2 hq.le⟩
      exact memLp_one_iff_integrable.mp (memLp_of_bounded this hm 1)
    · exact memLp_one_iff_integrable.mp (hamem 1)
    · refine hab.mono fun x hx => ?_
      calc a x ^ q ≤ a x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge' hx.1 hx.2 zero_le_one hq1
        _ = a x := Real.rpow_one _
