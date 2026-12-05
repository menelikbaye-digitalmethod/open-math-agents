import OMAReductions.R_mo_117478_R1

open OMA.S_mo_117478 MeasureTheory Filter
open scoped Topology

theorem OMA.solution : OMA.R_mo_117478_R1.H2 := by
  intro f hf
  let coord : Space →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hk : coord.ker ≠ ⊤ := by
    intro ht
    have h : EuclideanSpace.single (0 : Fin 3) (1:ℝ) ∈ coord.ker := ht ▸ Submodule.mem_top
    change (EuclideanSpace.single (0 : Fin 3) (1:ℝ)) 0 = 0 at h
    simp at h
  have good : ∀ᵐ x : Space ∂volume, x 0 ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    have heq : {x : Space | x 0 = 0} = (coord.ker : Set Space) := by
      ext x
      rfl
    rw [heq]
    exact Measure.addHaar_submodule volume coord.ker hk
  have halfM : MeasurableSet half := isOpen_lt continuous_const coord.continuous |>.measurableSet
  have capM (n : ℕ) : MeasurableSet (cap n) :=
    (isOpen_lt continuous_const ((continuous_const.mul coord.continuous).add
      (continuous_const.mul (continuous_norm.pow 2)))).measurableSet
  simp_rw [← integral_indicator (capM _), ← integral_indicator halfM]
  apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
  · exact fun n => hf.aestronglyMeasurable.indicator (capM n)
  · exact hf.norm
  · intro n
    exact ae_of_all _ fun x => by
      by_cases hx : x ∈ cap n <;> simp [hx]
  · filter_upwards [good] with x hx
    have hscale : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Tendsto (fun n : ℕ => 2*x 0 + (1/((n:ℝ)+1))*‖x‖^2) atTop (𝓝 (2*x 0)) := by
      simpa only [zero_mul,add_zero] using
        (tendsto_const_nhds (x := 2*x 0)).add (hscale.mul_const (‖x‖^2))
    rcases lt_or_gt_of_ne hx with hn | hp
    · have hneg : 2*x 0 < 0 := by linarith
      apply tendsto_congr' _ |>.mpr tendsto_const_nhds
      filter_upwards [hlim.eventually (gt_mem_nhds hneg)] with n hn'
      have hc : x ∉ cap n := not_lt_of_ge hn'.le
      have hh : x ∉ half := not_lt_of_ge hn.le
      simp only [Set.indicator_of_notMem hc,Set.indicator_of_notMem hh]
    · have hpos : 0 < 2*x 0 := by linarith
      apply tendsto_congr' _ |>.mpr tendsto_const_nhds
      filter_upwards [hlim.eventually (lt_mem_nhds hpos)] with n hp'
      have hc : x ∈ cap n := hp'
      have hh : x ∈ half := hp
      simp only [Set.indicator_of_mem hc,Set.indicator_of_mem hh]
