import OMAStatements.S_mo_323531
import Mathlib.Topology.Instances.ENNReal.Lemmas

open Set Filter MeasureTheory OMA.S_mo_323531
open scoped ENNReal NNReal Topology

private theorem vertical_modulus_lt_top {l h : ℝ} (hh : 0 < h) :
    curveModulus (imageFamily (rectInclusion l h) (verticalFamily l h)) < ⊤ := by
  let R := Ioc (-1 : ℝ) (l + 1) ×ˢ Ioc (-1 : ℝ) (h + 1)
  let H := ENNReal.ofReal h
  let ρ : ℝ × ℝ → ℝ≥0∞ := R.indicator (fun _ => H⁻¹)
  have hR : MeasurableSet R := measurableSet_Ioc.prod measurableSet_Ioc
  have hH : H ≠ 0 := (ENNReal.ofReal_pos.mpr hh).ne'
  have hρ : Measurable ρ := measurable_const.indicator hR
  have h_adm : ∀ c ∈ imageFamily (rectInclusion l h) (verticalFamily l h),
      ∀ hc : curveLength c < ⊤,
        1 ≤ ∫⁻ t in Ioc (0 : ℝ) 1,
          ρ ((extendCurve c t).re, (extendCurve c t).im) ∂arcLengthMeasure c hc := by
    rintro _ ⟨c, hends, rfl⟩ hc
    let d := (rectInclusion l h).comp c
    obtain ⟨hbot, htop⟩ : (c 0 : ℂ).im = 0 ∧ (c 1 : ℂ).im = h := hends
    have him0 : (extendCurve d 0).im = 0 := by
      simpa [d, extendCurve, rectInclusion, projIcc_left] using hbot
    have him1 : (extendCurve d 1).im = h := by
      simpa [d, extendCurve, rectInclusion, projIcc_right] using htop
    have hdist : H ≤ edist (extendCurve d 1) (extendCurve d 0) := by
      rw [edist_dist, dist_eq_norm]
      apply ENNReal.ofReal_le_ofReal
      simpa [Complex.sub_im, him0, him1, abs_of_pos hh] using
        Complex.abs_im_le_norm (extendCurve d 1 - extendCurve d 0)
    have hvar_le : eVariationOn (extendCurve d) (Icc (0 : ℝ) 1) ≤ curveLength d :=
      eVariationOn.mono _ (subset_univ _)
    have hlen :
        H ≤ arcLengthMeasure d hc (Ioc (0 : ℝ) 1) := by
      rw [arcLengthMeasure, StieltjesFunction.measure_Ioc]
      change H ≤ ENNReal.ofReal
        (variationOnFromTo (extendCurve d) univ 0 1 -
          variationOnFromTo (extendCurve d) univ 0 0)
      rw [variationOnFromTo.self, sub_zero, variationOnFromTo.eq_of_le _ _ zero_le_one,
        univ_inter, ENNReal.ofReal_toReal (hvar_le.trans_lt hc).ne]
      exact hdist.trans (eVariationOn.edist_le _
        (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one))
    have hbox (t : ℝ) : ((extendCurve d t).re, (extendCurve d t).im) ∈ R := by
      let z := c (projIcc 0 1 zero_le_one t)
      obtain ⟨⟨hre₀, hre⟩, ⟨him₀, him⟩⟩ :
          (z : ℂ).re ∈ Icc 0 l ∧ (z : ℂ).im ∈ Icc 0 h := z.property
      change ((z : ℂ).re, (z : ℂ).im) ∈ R
      have hneg : (-1 : ℝ) < 0 := neg_lt_zero.mpr zero_lt_one
      exact ⟨⟨hneg.trans_le hre₀, hre.trans (le_add_of_nonneg_right zero_le_one)⟩,
        ⟨hneg.trans_le him₀, him.trans (le_add_of_nonneg_right zero_le_one)⟩⟩
    change 1 ≤ ∫⁻ t in Ioc (0 : ℝ) 1,
      ρ ((extendCurve d t).re, (extendCurve d t).im) ∂arcLengthMeasure d hc
    have heq (t : ℝ) : ρ ((extendCurve d t).re, (extendCurve d t).im) = H⁻¹ :=
      indicator_of_mem (hbox t) _
    simp_rw [heq, setLIntegral_const]
    calc
      1 = H⁻¹ * H := (ENNReal.inv_mul_cancel hH ENNReal.ofReal_ne_top).symm
      _ ≤ H⁻¹ * arcLengthMeasure d hc (Ioc (0 : ℝ) 1) := mul_le_mul_right hlen _
  have hcost : (∫⁻ z, ρ z ^ 2 ∂planarArea) ≤ (H⁻¹)^2 * planarArea R := by
    rw [← lintegral_indicator_const hR]
    apply lintegral_mono
    intro z
    by_cases hz : z ∈ R <;> simp [ρ, hz]
  have harea : planarArea R < ⊤ := by
    simp only [R, planarArea, Measure.prod_prod, StieltjesFunction.measure_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hfinite : (H⁻¹)^2 * planarArea R < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.pow_lt_top (ENNReal.inv_ne_top.mpr hH).lt_top) harea
  refine lt_of_le_of_lt ?_ hfinite
  unfold curveModulus
  apply iInf_le_of_le ρ
  apply iInf_le_of_le hρ
  exact iInf_le_of_le h_adm hcost

theorem OMA.solution : type_of% @OMA.S_mo_323531.main := by
  intro l h _ hh f hf _ hdiv Lv Uv Lh Uh _
  let m := curveModulus (imageFamily (rectInclusion l h) (verticalFamily l h))
  let M (n : ℕ) := curveModulus (imageFamily (f n) (verticalFamily l h))
  change Tendsto M atTop (𝓝 ⊤) at hdiv
  change ∃ b : ℕ → ℝ≥0, Tendsto b atTop (𝓝 0) ∧ ∀ n, m ≤ (b n : ℝ≥0∞) * M n
  have hm : m ≠ ⊤ := (vertical_modulus_lt_top hh).ne
  by_cases hm0 : m = 0
  · exact ⟨fun _ => 0, tendsto_const_nhds, by simp [hm0]⟩
  have hM (n : ℕ) : M n ≠ 0 ∧ M n ≠ ⊤ := by
    obtain ⟨K, _, hK⟩ := (hf n).2
    obtain ⟨hlo, hhi⟩ := hK (verticalFamily l h)
    change m ≤ (K : ℝ≥0∞) * M n at hlo
    change M n ≤ (K : ℝ≥0∞) * m at hhi
    refine ⟨?_, (hhi.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hm.lt_top)).ne⟩
    intro h0
    exact hm0 (nonpos_iff_eq_zero.mp (by simpa [h0] using hlo))
  refine ⟨fun n => (m / M n).toNNReal, ?_, ?_⟩
  · have hquot : Tendsto (fun n => m / M n) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_div (a := m) hdiv (Or.inr hm)
    simpa only [Function.comp_def, ENNReal.toNNReal_zero] using
      (ENNReal.tendsto_toNNReal ENNReal.zero_ne_top).comp hquot
  · intro n
    obtain ⟨h0, ht⟩ := hM n
    rw [ENNReal.coe_toNNReal (ENNReal.div_ne_top hm h0), div_eq_mul_inv, mul_assoc,
      ENNReal.inv_mul_cancel h0 ht, mul_one]
