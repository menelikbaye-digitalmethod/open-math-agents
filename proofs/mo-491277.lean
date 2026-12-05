import OMAStatements.S_mo_491277
import Mathlib
open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_491277.main := by
  intro n A _ hfr B _
  have hb : ∃ C : ℝ, ∀ x ∈ BoxIntegral.Box.Icc B, ‖A.indicator (fun _ => (1:ℝ)) x‖ ≤ C := by
    refine ⟨1, fun x _ => ?_⟩
    by_cases hx : x ∈ A <;> simp [Set.indicator, hx]
  have hc : ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)), ContinuousAt (A.indicator (fun _ => (1:ℝ))) x := by
    have hae : ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)), x ∉ frontier A :=
      measure_eq_zero_iff_ae_notMem.mp hfr
    filter_upwards [hae] with x hx
    rw [frontier, Set.mem_diff, not_and_or, not_not] at hx
    rcases hx with hx | hx
    · have hc : Aᶜ ∈ 𝓝 x := by
        rw [← mem_interior_iff_mem_nhds, interior_compl, Set.mem_compl_iff]
        exact hx
      apply (continuousAt_const (y := (0:ℝ))).congr
      filter_upwards [hc] with y hy
      rw [Set.indicator_of_notMem hy]
    · have hc : A ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
      apply (continuousAt_const (y := (1:ℝ))).congr
      filter_upwards [hc] with y hy
      rw [Set.indicator_of_mem hy]
  exact BoxIntegral.integrable_of_bounded_and_ae_continuous BoxIntegral.IntegrationParams.Riemann hb volume hc
