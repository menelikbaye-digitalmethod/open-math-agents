import OMAStatements.S_mo_267506
import Mathlib
open OMA.S_mo_267506 MeasureTheory Filter Set
open scoped Topology
private theorem calcQ {Ω : Type} (B : ℝ → Ω → ℝ) (C : Ω → ℝ) (w : Ω) (h : Continuous (fun s => B s w)) (t : ℝ) (ht : 0 ≤ t) : Tendsto (fun e => Q B C t e w) (𝓝[>] 0) (𝓝 (C w * (B t w - B 0 w))) := by
  let f := fun s : ℝ => B (min s t) w
  have hf : Continuous f := h.comp (continuous_id.min continuous_const)
  let F := fun u : ℝ => ∫ x in (0:ℝ)..u, f x
  have lim (a : ℝ) : Tendsto (fun e : ℝ => e⁻¹ * (F (a+e) - F a)) (𝓝[>] 0) (𝓝 (f a)) := ((hf.integral_hasStrictDerivAt 0 a).hasDerivAt.tendsto_slope_zero).mono_left (nhdsWithin_mono _ (by intro x hx; exact ne_of_gt hx))
  have hl := tendsto_const_nhds (x := C w) |>.mul ((lim t).sub (lim 0))
  have diff (a b : ℝ) : ∫ x in a..b, f x = F b - F a := by
    have hh := intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (μ:=volume) 0 a) (hf.intervalIntegrable a b)
    dsimp [F]; linarith
  convert hl using 1
  · funext e
    unfold Q
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hi : IntervalIntegrable (fun x => f (x+e)) volume 0 t := (hf.comp (continuous_id.add continuous_const)).intervalIntegrable ..
    calc
      _ = ∫ s in (0:ℝ)..t, (f (s+e) - f s) / e := by
        apply intervalIntegral.integral_congr; intro s hs; rw [uIcc_of_le ht] at hs; simp [f, min_eq_left hs.2]
      _ = _ := by rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hi (hf.intervalIntegrable 0 t), intervalIntegral.integral_comp_add_right, diff (0+e) (t+e), diff 0 t, div_eq_mul_inv]; ring
  · simp [f, min_eq_left ht]
theorem OMA.solution : type_of% @OMA.S_mo_267506.main := by
  intro Ω m _ μ _ B h hB
  have good (C : Ω → ℝ) (hc : Measurable C) : Good μ B C := by
    intro t ht
    have hm (e : ℝ) : Measurable (Q B C t e) := by
      unfold Q intervalIntegral
      have hh : StronglyMeasurable (Function.uncurry (fun w s => C w * ((B (min (s+e) t) w - B s w) / e))) := by
        apply Measurable.stronglyMeasurable
        exact (hc.comp measurable_fst).mul (((hB.comp (((measurable_snd.add_const e).min measurable_const).prodMk measurable_fst)).sub (hB.comp (measurable_snd.prodMk measurable_fst))).div_const e)
      exact hh.integral_prod_right.measurable.sub hh.integral_prod_right.measurable
    intro d hd
    apply tendsto_iff_seq_tendsto.mpr
    intro x hx
    exact tendstoInMeasure_of_tendsto_ae (fun n => (hm (x n)).aestronglyMeasurable) (ae_of_all _ (fun w => (calcQ B C w (h w) t ht).comp hx)) d hd
  refine ⟨good, ?_⟩
  obtain ⟨C,hC⟩ := exists_measurableEmbedding_real Ω
  refine ⟨C,hC.measurable,good C hC.measurable,fun t ht => iSup_le fun s => ?_⟩
  apply le_trans _ (le_iSup (fun _ : Icc 0 t => MeasurableSpace.comap C inferInstance) s)
  rw [hC.comap_eq]
  exact (hB.comp (measurable_const.prodMk measurable_id)).comap_le
