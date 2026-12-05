import OMAStatements.S_mo_435033
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_435033.main := by
  intro X Y _ _ μ _ π κ _ hπ H f g hf hg hbd
  obtain ⟨C, hC⟩ := hbd
  have hT : Measurable (fun x : X => (π x, x)) := hπ.prodMk measurable_id
  have hνprob : IsProbabilityMeasure (μ.map π) := Measure.isProbabilityMeasure_map hπ.aemeasurable
  have hMprob : IsProbabilityMeasure (μ.map (fun x : X => (π x, x))) :=
    Measure.isProbabilityMeasure_map hT.aemeasurable
  -- Step A: the law of `x ↦ (π x, x)` is the composition-product
  have hM : μ.map (fun x : X => (π x, x)) = (μ.map π) ⊗ₘ κ := by
    refine Measure.ext_prod ?_
    intro B A hB hA
    have e3 := Measure.compProd_apply_prod (μ := μ.map π) (κ := κ) hB hA
    have key := H (A.indicator (fun _ => (1 : ℂ))) (B.indicator (fun _ => (1 : ℂ)))
      (measurable_const.indicator hA)
      ⟨1, fun x => by by_cases h : x ∈ A <;> simp [h]⟩
      ((integrable_const (1 : ℂ)).indicator hB)
    have e1 : (fun x => A.indicator (fun _ => (1 : ℂ)) x * B.indicator (fun _ => (1 : ℂ)) (π x))
        = ((fun x : X => (π x, x)) ⁻¹' (B ×ˢ A)).indicator (fun _ => (1 : ℂ)) := by
      ext x
      by_cases h1 : x ∈ A <;> by_cases h2 : π x ∈ B <;> simp [h1, h2]
    have e2 : (fun y => (∫ x, A.indicator (fun _ => (1 : ℂ)) x ∂(κ y))
          * B.indicator (fun _ => (1 : ℂ)) y)
        = B.indicator (fun y => (((κ y A).toReal : ℝ) : ℂ)) := by
      ext y
      rw [integral_indicator_const _ hA]
      by_cases h : y ∈ B <;> simp [h, Measure.real]
    have hmeas : AEMeasurable (fun y => κ y A) ((μ.map π).restrict B) :=
      (κ.measurable_coe hA).aemeasurable
    rw [e1, integral_indicator_const _ (hT (hB.prod hA)), e2, integral_indicator hB,
      integral_complex_ofReal, integral_toReal hmeas (ae_of_all _ fun y => measure_lt_top _ _),
      ← e3] at key
    rw [Measure.map_apply hT (hB.prod hA)]
    have key2 : (μ ((fun x : X => (π x, x)) ⁻¹' (B ×ˢ A))).toReal
        = (((μ.map π) ⊗ₘ κ) (B ×ˢ A)).toReal := by
      have := key
      simp only [Measure.real, Complex.real_smul, mul_one] at this
      exact_mod_cast this
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 key2
  -- Step B
  have hsnd : (μ.map (fun x : X => (π x, x))).map Prod.snd = μ := by
    rw [Measure.map_map measurable_snd hT]
    exact Measure.map_id
  have hf' : Integrable f ((μ.map (fun x : X => (π x, x))).map Prod.snd) := by
    rw [hsnd]; exact hf
  have h1int : Integrable (fun p : Y × X => f p.2) (μ.map (fun x : X => (π x, x))) :=
    hf'.comp_measurable measurable_snd
  have hFm : AEStronglyMeasurable (fun p : Y × X => f p.2 * g p.1)
      (μ.map (fun x : X => (π x, x))) :=
    h1int.aestronglyMeasurable.mul (hg.comp measurable_fst).aestronglyMeasurable
  have hFint : Integrable (fun p : Y × X => f p.2 * g p.1) (μ.map (fun x : X => (π x, x))) := by
    rw [integrable_map_measure hFm hT.aemeasurable]
    refine Integrable.mono' (hf.norm.const_mul C) ?_ (ae_of_all _ fun x => ?_)
    · exact hf.aestronglyMeasurable.mul (hg.comp hπ).aestronglyMeasurable
    · simp only [Function.comp, norm_mul]
      calc ‖f x‖ * ‖g (π x)‖ ≤ ‖f x‖ * C := by gcongr; exact hC _
        _ = C * ‖f x‖ := mul_comm _ _
  have hinner : ∀ y, ∫ x, f x * g y ∂(κ y) = (∫ x, f x ∂(κ y)) * g y :=
    fun y => integral_mul_const (g y) f
  rw [hM] at h1int hFint
  refine ⟨?_, ?_, ?_⟩
  · exact ((Measure.integrable_compProd_iff h1int.aestronglyMeasurable).1 h1int).1
  · have h := hFint
    rw [Measure.compProd] at h
    have h2 := h.integral_compProd
    simp only [Kernel.prodMkLeft_apply, Kernel.const_apply] at h2
    simpa only [hinner] using h2
  · calc ∫ x, f x * g (π x) ∂μ
        = ∫ p, f p.2 * g p.1 ∂(μ.map (fun x : X => (π x, x))) :=
          (integral_map hT.aemeasurable hFm).symm
      _ = ∫ y, ∫ x, f x * g y ∂(κ y) ∂(μ.map π) := by
          rw [hM]; exact Measure.integral_compProd hFint
      _ = _ := by simp only [hinner]
