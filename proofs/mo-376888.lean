import OMAStatements.S_mo_376888

open MeasureTheory
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_376888.main := by
  refine ⟨abs, ⟨1, ?_⟩, ?_, ?_, 1, by norm_num, ?_⟩
  · intro x y
    simp only [edist_dist, ENNReal.coe_one, one_mul]
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y)
  · have hnull : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
      rw [ae_iff]
      simpa using (measure_singleton (μ := (volume : Measure ℝ)) (0 : ℝ))
    filter_upwards [hnull] with x hx
    rcases lt_or_gt_of_ne hx with hn | hp
    · have he : (fun y : ℝ => -y) =ᶠ[𝓝 x] abs := by
        filter_upwards [Iio_mem_nhds hn] with y hy
        exact (abs_of_neg hy).symm
      rw [((hasDerivAt_id x).neg.congr_of_eventuallyEq he.symm).deriv]
      norm_num
    · have he : (fun y : ℝ => y) =ᶠ[𝓝 x] abs := by
        filter_upwards [Ioi_mem_nhds hp] with y hy
        exact (abs_of_pos hy).symm
      rw [((hasDerivAt_id x).congr_of_eventuallyEq he.symm).deriv]
      norm_num
  · simpa [Set.preimage, Set.ofPred_eq_eq_singleton] using
      (isCompact_singleton : IsCompact ({0} : Set ℝ))
  · rintro ⟨f, g, hf, hg, _, _, _, hright⟩
    have hpos : (1 : ℝ) ∈ abs ⁻¹' {1} := by norm_num
    have hneg : (-1 : ℝ) ∈ abs ⁻¹' {1} := by norm_num
    have hp : g 1 = 0 := abs_eq_zero.mp (hg hpos)
    have hn : g (-1) = 0 := abs_eq_zero.mp (hg hneg)
    have h₁ := hright hpos
    have h₂ := hright hneg
    rw [hp] at h₁
    rw [hn] at h₂
    linarith
