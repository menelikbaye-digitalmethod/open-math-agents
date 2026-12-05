import OMAStatements.S_mo_268012
import Mathlib
open OMA.S_mo_268012 MeasureTheory Filter Topology
private theorem kpos (x : ℝ) : 0 < kZero x := by
  unfold kZero
  apply lt_of_lt_of_le _ (lintegral_mono' (Measure.restrict_mono (Set.Ioo_subset_Ioi_self : Set.Ioo (0:ℝ) 1 ⊆ _) le_rfl) (fun t => le_rfl))
  rw [lintegral_pos_iff_support (by fun_prop)]
  simp [Function.support, Real.exp_pos]
private theorem km : Measurable kZero := by
  exact Measurable.lintegral_prod_right' (ν := volume.restrict (Set.Ioi (0:ℝ))) (f := fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-p.1 * Real.cosh p.2))) (by fun_prop)
private theorem sp : 0 < stade 1 1 1 := by
  unfold stade
  rw [lintegral_pos_iff_support (by apply Measurable.mul; apply Measurable.mul <;> apply km.comp <;> fun_prop; fun_prop)]
  simp [Function.support, (kpos _).ne', Set.Ioi_def]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_268012.main) := by
  rintro ⟨A,C,hA,hC,h⟩
  have bounded (t : ℝ) (ht : 0 < t) : stade 1 1 1 ≤ ENNReal.ofReal (C*t^A) := by
    simpa [stade, div_self ht.ne'] using h t t t ht ht ht (Or.inl le_rfl)
  have lim : Tendsto (fun t : ℝ => ENNReal.ofReal (C*t^A)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => ENNReal.ofReal (C*t^A)) := ENNReal.continuous_ofReal.comp (by fun_prop (disch := positivity))
    simpa [Real.zero_rpow hA.ne'] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hz : stade 1 1 1 ≤ 0 := by
    apply ge_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact bounded t ht
  exact (not_lt_of_ge hz) sp
