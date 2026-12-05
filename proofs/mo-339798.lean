import OMAStatements.S_mo_339798
import Mathlib

open Filter Topology in
theorem OMA.aux_bound (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    (1 - r) / (2 * Real.pi) * (1 / (16 * (1 - r) ^ 4)) ≤
      ∫ t in (0:ℝ)..1,
        ‖(1 : ℂ) / (1 - r * Complex.exp (2 * Real.pi * t * Complex.I)) ^ 2‖ ^ 2 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hs : 0 < 1 - r := by linarith
  have hnorm : ∀ t : ℝ, ‖(r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)‖ = r := by
    intro t
    have : (2 * (Real.pi : ℂ) * t * Complex.I) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [norm_mul, this, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr0.le]
  have hne : ∀ t : ℝ, (1 - (r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)) ^ 2 ≠ 0 := by
    intro t
    apply pow_ne_zero
    intro h
    have h1 : (r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I) = 1 := by
      linear_combination -h
    have h2 := hnorm t
    rw [h1, norm_one] at h2
    linarith
  have hcont : Continuous (fun t : ℝ =>
      ‖(1 : ℂ) / (1 - r * Complex.exp (2 * Real.pi * t * Complex.I)) ^ 2‖ ^ 2) := by
    apply Continuous.pow
    apply Continuous.norm
    exact Continuous.div continuous_const (by fun_prop) hne
  set g : ℝ → ℝ := fun t : ℝ =>
      ‖(1 : ℂ) / (1 - r * Complex.exp (2 * Real.pi * t * Complex.I)) ^ 2‖ ^ 2 with hg
  set δ : ℝ := (1 - r) / (2 * Real.pi) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    linarith
  have hsplit : (∫ t in (0:ℝ)..1, g t) = (∫ t in (0:ℝ)..δ, g t) + ∫ t in δ..1, g t :=
    (intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)).symm
  have hnn : 0 ≤ ∫ t in δ..1, g t :=
    intervalIntegral.integral_nonneg hδ1 (fun t _ => by positivity)
  have hpt : ∀ t ∈ Set.Icc (0:ℝ) δ, 1 / (16 * (1 - r) ^ 4) ≤ g t := by
    intro t ht
    have ht2 : 2 * Real.pi * t ≤ 1 - r := by
      have := ht.2
      rw [hδ, le_div_iff₀ (by positivity)] at this
      linarith
    have ht0 : 0 ≤ 2 * Real.pi * t := by have := ht.1; positivity
    have hexp : ‖Complex.exp (2 * Real.pi * t * Complex.I) - 1‖ ≤ 2 * Real.pi * t := by
      have h := @Real.norm_exp_I_mul_ofReal_sub_one_le (2 * Real.pi * t)
      rw [Real.norm_of_nonneg ht0] at h
      have e : (2 * (Real.pi : ℂ) * t * Complex.I) = Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) := by
        push_cast; ring
      rw [e]
      exact h
    have hb : ‖1 - (r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)‖ ≤ 2 * (1 - r) := by
      have e : 1 - (r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)
          = ((1 - r : ℝ) : ℂ) - r * (Complex.exp (2 * Real.pi * t * Complex.I) - 1) := by
        push_cast; ring
      rw [e]
      calc ‖((1 - r : ℝ) : ℂ) - r * (Complex.exp (2 * Real.pi * t * Complex.I) - 1)‖
          ≤ ‖((1 - r : ℝ) : ℂ)‖ + ‖(r : ℂ) * (Complex.exp (2 * Real.pi * t * Complex.I) - 1)‖ :=
            norm_sub_le _ _
        _ = (1 - r) + r * ‖Complex.exp (2 * Real.pi * t * Complex.I) - 1‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg hs.le, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hr0.le]
        _ ≤ (1 - r) + 1 * (2 * Real.pi * t) := by
            have := norm_nonneg (Complex.exp (2 * Real.pi * t * Complex.I) - 1)
            nlinarith
        _ ≤ 2 * (1 - r) := by linarith
    have hpos : 0 < ‖1 - (r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)‖ := by
      rw [norm_pos_iff]
      intro h
      exact hne t (by rw [h]; ring)
    have hval : g t = 1 / ‖1 - (r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)‖ ^ 4 := by
      simp only [hg, norm_div, norm_one, norm_pow, div_pow, one_pow]
      rw [← pow_mul]
    rw [hval]
    apply one_div_le_one_div_of_le (by positivity)
    calc ‖1 - (r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)‖ ^ 4
        ≤ (2 * (1 - r)) ^ 4 := pow_le_pow_left₀ hpos.le hb 4
      _ = 16 * (1 - r) ^ 4 := by ring
  have hlow : δ * (1 / (16 * (1 - r) ^ 4)) ≤ ∫ t in (0:ℝ)..δ, g t := by
    have hi1 : IntervalIntegrable (fun _ : ℝ => 1 / (16 * (1 - r) ^ 4)) MeasureTheory.volume 0 δ :=
      continuous_const.intervalIntegrable _ _
    have hi2 : IntervalIntegrable g MeasureTheory.volume 0 δ := hcont.intervalIntegrable _ _
    have h := intervalIntegral.integral_mono_on hδ0.le hi1 hi2 hpt
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
    exact h
  rw [hsplit]
  linarith

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_339798.main := by
  refine ⟨fun z => 1 / (1 - z) ^ 2, ?_, ?_⟩
  · intro z hz
    have hz1 : ‖z‖ < 1 := by simpa using hz
    have hne : (1 - z) ^ 2 ≠ 0 := by
      apply pow_ne_zero
      intro h
      have : z = 1 := by linear_combination -h
      rw [this, norm_one] at hz1
      exact lt_irrefl _ hz1
    apply DifferentiableAt.differentiableWithinAt
    exact DifferentiableAt.div (differentiableAt_const _) (by fun_prop) hne
  · have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have h1 : Tendsto (fun r : ℝ => 1 - r) (𝓝[<] 1) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have : Tendsto (fun r : ℝ => 1 - r) (𝓝 1) (𝓝 0) := by
          have h : Tendsto (fun r : ℝ => 1 - r) (𝓝 1) (𝓝 (1 - 1)) :=
            (by fun_prop : Continuous fun r : ℝ => 1 - r).tendsto 1
          rwa [sub_self] at h
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        simpa using hr
    have h2 : Tendsto (fun r : ℝ => (1 - r)⁻¹) (𝓝[<] 1) atTop :=
      tendsto_inv_nhdsGT_zero.comp h1
    have h3 : Tendsto (fun r : ℝ => (1 / (32 * Real.pi)) * (1 - r)⁻¹) (𝓝[<] 1) atTop :=
      Tendsto.const_mul_atTop (by positivity) h2
    refine tendsto_atTop_mono' _ ?_ h3
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ) < 1)] with r hr
    have hs : 0 < 1 - r := by linarith [hr.2]
    have hb := OMA.aux_bound r hr.1 hr.2
    have hmul := mul_le_mul_of_nonneg_left hb hs.le
    refine le_trans ?_ hmul
    rw [show (1 - r) * ((1 - r) / (2 * Real.pi) * (1 / (16 * (1 - r) ^ 4)))
        = (1 / (32 * Real.pi)) * ((1 - r)⁻¹ * (1 - r)⁻¹) by field_simp; ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hinv : 1 ≤ (1 - r)⁻¹ := by
      rw [one_le_inv₀ hs]
      linarith [hr.1]
    nlinarith [inv_pos.mpr hs]
