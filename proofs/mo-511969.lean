import OMAStatements.S_mo_511969
import Mathlib

namespace OMA.P_mo_511969

open MeasureTheory Set Filter OMA.S_mo_511969

private theorem no_kernel {c : ℝ} (hc : 0 < c) : ¬ hasKernel c := by
  rintro ⟨G, hG⟩
  have hOne : ∀ᵐ x ∂unitMeasure, (∫ y, G x y ∂unitMeasure) = c := by
    simpa using hG (fun _ => 1) measurable_const (by intro x; norm_num)
  have hRational : ∀ᵐ x ∂unitMeasure, ∀ q : ℚ,
      (∫ y in Iic (q : ℝ), G x y ∂unitMeasure) = if x ≤ (q : ℝ) then c else 0 := by
    rw [ae_all_iff]
    intro q
    let f : ℝ → ℝ := (Iic (q : ℝ)).indicator (fun _ => 1)
    have hf : Measurable f := measurable_const.indicator measurableSet_Iic
    have hBound : ∀ y, |f y| ≤ 1 := by
      intro y
      by_cases hy : y ≤ (q : ℝ) <;> simp [f, hy]
    filter_upwards [hG f hf hBound] with x hx
    have hMul : (fun y => G x y * f y) =
        (Iic (q : ℝ)).indicator (G x) := by
      funext y
      by_cases hy : y ≤ (q : ℝ) <;> simp [f, hy]
    rw [hMul, integral_indicator measurableSet_Iic] at hx
    rw [hx]
    by_cases hq : x ≤ (q : ℝ) <;> simp [f, hq]
  have hMember : ∀ᵐ x ∂unitMeasure, x ∈ Icc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  have hMass : unitMeasure univ = 1 := by
    simp [unitMeasure, Measure.restrict_apply_univ, Real.volume_Icc]
  letI : NeBot (ae unitMeasure) := ae_neBot.mpr (by
    intro h
    simp [h] at hMass)
  obtain ⟨x, hx, hOneX, hRationalX⟩ := (hMember.and (hOne.and hRational)).exists
  have hInt : Integrable (G x) unitMeasure := by
    by_contra h
    exact hc.ne' (hOneX.symm.trans (integral_undef h))
  letI : NullSingletonClass unitMeasure :=
    inferInstanceAs (NullSingletonClass (volume.restrict (Icc (0 : ℝ) 1)))
  let F : ℝ → ℝ := fun q => ∫ y in Iic q, G x y ∂unitMeasure
  have hContinuous : ContinuousAt F x :=
    (hInt.integrableOn (s := Iic (2 : ℝ))).continuousOn_Iic_primitive_Iic.continuousAt
      (Iic_mem_nhds (lt_of_le_of_lt hx.2 (by norm_num)))
  obtain ⟨δ, hδ, hNear⟩ := Metric.continuousAt_iff.mp hContinuous (c / 3) (by positivity)
  obtain ⟨p, hp₁, hp₂⟩ := exists_rat_btwn (show x - δ < x by linarith)
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show x < x + δ by linarith)
  have hp : dist (p : ℝ) x < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hp₂)]
    linarith
  have hq : dist (q : ℝ) x < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq₁)]
    linarith
  have hpValue : F p = 0 := by
    simpa [F, not_le_of_gt hp₂] using hRationalX p
  have hqValue : F q = c := by
    simpa [F, hq₁.le] using hRationalX q
  have hpDist := hNear hp
  have hqDist := hNear hq
  rw [hpValue] at hpDist
  rw [hqValue, dist_comm] at hqDist
  have hTriangle := dist_triangle (0 : ℝ) (F x) c
  rw [Real.dist_eq 0 c, zero_sub, abs_neg, abs_of_pos hc] at hTriangle
  linarith

end OMA.P_mo_511969

open MeasureTheory Set OMA.P_mo_511969

theorem OMA.solution : type_of% @OMA.S_mo_511969.main := by
  intro α hα _
  let s : ℝ → ℝ := fun t => t ^ (α - 1) / Real.Gamma α
  have hΓ := Real.Gamma_pos_of_pos hα
  refine ⟨s, ?_, ?_⟩
  · intro freq hFreq
    calc
      _ = (∫ t : ℝ in Ioi 0, t ^ (α - 1) * Real.exp (-(freq * t))) / Real.Gamma α := by
        have he : (fun t : ℝ => Real.exp (-(freq * t)) * s t) =
            (fun t : ℝ => (t ^ (α - 1) * Real.exp (-(freq * t))) / Real.Gamma α) := by
          funext t
          dsimp [s]
          ring
        rw [he]
        simp only [div_eq_mul_inv, integral_mul_const]
      _ = (freq ^ α)⁻¹ := by
        rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hα hFreq, mul_div_cancel_right₀ _ hΓ.ne',
          one_div, Real.inv_rpow hFreq.le]
  · intro t ht
    exact no_kernel (div_pos (Real.rpow_pos_of_pos ht _) hΓ)
