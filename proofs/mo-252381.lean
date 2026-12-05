import OMAStatements.S_mo_252381
import Mathlib
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal
open OMA.S_mo_252381
theorem OMA.solution : type_of% @OMA.S_mo_252381.main := by
  intro Ω m P _ B hB J hJ
  classical
  let S := Set.range (fun q : ℚ => (q : ℝ))
  let f := S.indicator (fun _ => (1:ℝ))
  have hc : S.Countable := Set.countable_range _
  have hnull : (volume.restrict (Set.Icc (0:ℝ) 1)) S = 0 := hc.measure_zero _
  have hae : (fun p : ℝ × Ω => f p.1) =ᵐ[(volume.restrict (Set.Icc (0:ℝ) 1)).prod P] 0 := by
    have hz : ((volume.restrict (Set.Icc (0:ℝ) 1)).prod P) (S ×ˢ (Set.univ : Set Ω)) = 0 := by simp [Measure.prod_prod, hnull]
    apply ae_iff.mpr
    apply measure_mono_null _ hz
    intro p hp
    by_contra hn
    have hh : p.1 ∉ S := fun h => hn ⟨h, trivial⟩
    exact hp (by simp [f, hh])
  have hf : Measurable f := measurable_const.indicator hc.measurableSet
  refine ⟨f, hf, ?_, ?_, hae, ?_, ?_⟩
  · intro F t
    exact hf.comp (measurable_subtype_coe.comp measurable_fst)
  · rw [memLp_congr_ae hae]
    simp
  · simpa [grid] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hg (n i : ℕ) : f (grid n i) = 1 := by
    apply Set.indicator_of_mem
    exact ⟨(i : ℚ) / (n+1), by simp [grid]⟩
  have hs (n : ℕ) (w : Ω) : sums B f n w = B 1 w - B 0 w := by
    simp only [sums, hg, one_mul]
    rw [Finset.sum_range_sub (fun i => B (grid n i).toNNReal w)]
    simp [grid, ne_of_gt (show 0 < (n:ℝ)+1 by positivity)]
  have hm : ∫ w, (B 1 w - B 0 w)^2 ∂P = 1 := by
    have hl : HasLaw (B 1 - B 0) (gaussianReal 0 1) P := by
      simpa using hB.toIsPreBrownianReal.hasLaw_sub 1 0
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (X := fun x : ℝ => x) measurable_id.aemeasurable] at hv
    simp only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] at hv
    exact (hl.integral_comp (f := fun x : ℝ => x^2) (continuous_id.pow 2).aestronglyMeasurable).trans hv
  have he (n : ℕ) : ∫ w, (sums B f n w - J f w)^2 ∂P = 1 := by
    rw [← hm]
    apply integral_congr_ae
    filter_upwards [hJ f hae] with w hw
    simp [hs, hw]
  simp_rw [he]
  exact fun h => one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
