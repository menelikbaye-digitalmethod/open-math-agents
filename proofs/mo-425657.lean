import OMAStatements.S_mo_425657

open MeasureTheory Set Real OMA.S_mo_425657

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_425657.main) := by
  intro h
  let g : ℝ → ℝ := fun y => π / 2 - y
  have hg : MemLp g 2 spatialMeasure := by
    rw [spatialMeasure, restrict_Ioc_eq_restrict_Icc]
    apply AntitoneOn.memLp_isCompact isCompact_Icc
    intro x hx y hy hxy
    exact sub_le_sub_left hxy _
  have hmean : (∫ y, (hg.toLp g) y ∂spatialMeasure) = 0 := by
    rw [integral_congr_ae hg.coeFn_toLp]
    change (∫ y in Ioc 0 π, π / 2 - y) = 0
    rw [← intervalIntegral.integral_of_le pi_pos.le,
      intervalIntegral.integral_sub (μ := volume)
        (f := fun _ : ℝ => π / 2) (g := fun y : ℝ => y)
        intervalIntegrable_const (continuous_id.intervalIntegrable 0 π)]
    simp [integral_id, smul_eq_mul] <;> ring
  let u : H10 := ⟨hg.toLp g, hmean⟩
  let t₀ : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let f : C(Icc (0 : ℝ) 1, H10) := ContinuousMap.const _ u
  obtain ⟨K, hK, _⟩ := h 1 zero_lt_one t₀ (fun p => cos p.2)
    (Real.contDiff_cos.comp contDiff_snd).contDiffOn
  have hzero := hK f 0 ⟨le_rfl, pi_pos.le⟩
  have hvalue : value (K f) 0 = 0 := by simp [value]
  have hcalc : (∫ y, cos y * sin ((f t₀).val y) ∂spatialMeasure) = π / 2 := by
    calc
      _ = ∫ y, cos y ^ 2 ∂spatialMeasure := by
        apply integral_congr_ae
        filter_upwards [hg.coeFn_toLp] with y hy
        change cos y * sin ((hg.toLp g) y) = cos y ^ 2
        rw [hy, show g y = π / 2 - y from rfl, sin_pi_div_two_sub, pow_two]
      _ = ∫ y in 0..π, cos y ^ 2 := (intervalIntegral.integral_of_le pi_pos.le).symm
      _ = π / 2 := by simp [integral_cos_sq]
  rw [hvalue, hcalc] at hzero
  linarith [pi_pos]
