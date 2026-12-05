import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R2

theorem OMAdec_main (C c e : ℝ) (hC : 0 < C) (hc : 0 < c) (he : 0 < e) (m : ℕ) :
    ∀ᶠ x : ℝ in Filter.atTop, x ^ m * (C * Real.exp (-c * x ^ e)) < 1 := by
  have h1 : Filter.Tendsto (fun y : ℝ => y ^ ((m : ℝ) / e) * Real.exp (-c * y))
      Filter.atTop (nhds 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ hc
  have h2 : Filter.Tendsto (fun x : ℝ => x ^ e) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop he
  have h3 : Filter.Tendsto
      (fun x : ℝ => (x ^ e) ^ ((m : ℝ) / e) * Real.exp (-c * x ^ e))
      Filter.atTop (nhds 0) := h1.comp h2
  have h4 : Filter.Tendsto
      (fun x : ℝ => C * ((x ^ e) ^ ((m : ℝ) / e) * Real.exp (-c * x ^ e)))
      Filter.atTop (nhds (C * 0)) := h3.const_mul C
  rw [mul_zero] at h4
  have h5 := h4.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
  filter_upwards [h5, Filter.eventually_gt_atTop (0 : ℝ)] with x hx hx0
  have hme : e * ((m : ℝ) / e) = (m : ℝ) := by
    field_simp
  have hpow : (x ^ e) ^ ((m : ℝ) / e) = x ^ m := by
    rw [← Real.rpow_mul hx0.le, hme, Real.rpow_natCast]
  rw [hpow] at hx
  have hre : x ^ m * (C * Real.exp (-c * x ^ e)) = C * (x ^ m * Real.exp (-c * x ^ e)) := by
    ring
  rw [hre]
  exact hx

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R2.H2 := by
  intro C c e hC hc he m
  exact OMAdec_main C c e hC hc he m
