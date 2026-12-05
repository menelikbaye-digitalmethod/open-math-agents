import OMAStatements.S_mo_322192

open MeasureTheory OMA.S_mo_322192 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322192.main) := by
  classical
  intro h
  set μ : Measure ℝ := (2⁻¹ : ENNReal) • Measure.dirac (0 : ℝ) + (2⁻¹ : ENNReal) • Measure.dirac (1 : ℝ) with hμdef
  have hμ : ∀ s : Set ℝ, μ.real s = (if (0 : ℝ) ∈ s then 1 / 2 else 0) + (if (1 : ℝ) ∈ s then 1 / 2 else 0) := by
    intro s
    by_cases h0 : (0 : ℝ) ∈ s <;> by_cases h1 : (1 : ℝ) ∈ s <;>
      simp [Measure.real, hμdef, Measure.dirac_apply, Set.indicator, h0, h1, ENNReal.toReal_add]
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp [hμdef, ENNReal.inv_two_add_inv_two]
  have hB : μ.real ({0} : Set ℝ) = 1 / 2 := by
    rw [hμ]; simp
  obtain ⟨δ, hδ, -, p, hp⟩ := h ℝ μ {0} (measurableSet_singleton 0) (by rw [hB]; norm_num)
    (by rw [hB]; norm_num)
  have hc : ContinuousAt (fun ε : ℝ => ε * p.eval ε) 0 :=
    (continuous_id.mul p.continuous).continuousAt
  have hev : ∀ᶠ ε in nhds (0 : ℝ), ε * p.eval ε < 1 / 2 := by
    have := hc.tendsto
    simp only [zero_mul] at this
    exact this.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨r, hr, hr2⟩ := Metric.eventually_nhds_iff.mp hev
  set ε := min (r / 2) (min δ (1 / 2)) with hε
  have hεpos : 0 < ε := by
    rw [hε]; exact lt_min (by linarith) (lt_min hδ (by norm_num))
  have hεr : ε ≤ r / 2 := min_le_left _ _
  have hεδ : ε ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hεh : ε ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have h1 := hp ε hεpos hεδ
  have h2 := hr2 (y := ε) (by rw [Real.dist_eq, sub_zero, abs_of_pos hεpos]; linarith)
  have hbl : μ.real (blowup ({0} : Set ℝ) ε) = 1 / 2 := by
    rw [hμ]
    have a0 : (0 : ℝ) ∈ blowup ({0} : Set ℝ) ε := by
      simp [blowup]; linarith
    have a1 : (1 : ℝ) ∉ blowup ({0} : Set ℝ) ε := by
      simp [blowup]; linarith
    simp [a0, a1]
  rw [hbl] at h1
  linarith
