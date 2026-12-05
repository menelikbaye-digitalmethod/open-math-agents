import OMAStatements.S_mo_434969
import Mathlib
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_434969.main := by
  intro X Y _ _ _ _ _ _ _ _ μ ν π _ _ _ hμ hν c ψ φ hc hc0 hψ hψtop hφtop S hK hmass hrel
  classical
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  obtain ⟨K,hK,rfl⟩ := hK
  let S := ⋃ n, K n
  have hs : MeasurableSet S := MeasurableSet.iUnion fun n => (hK n).isClosed.measurableSet
  have ha : ∀ᵐ z ∂π, z ∈ S := by
    rw [ae_iff]; change π Sᶜ = 0; rw [measure_compl hs (by finiteness), measure_univ, show π S = 1 from hmass]; simp
  let ρ := π.map Prod.swap
  have : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map measurable_swap.aemeasurable
  have hfst : ρ.fst = ν := by
    change (π.map Prod.swap).map Prod.fst = ν
    rw [Measure.map_map measurable_fst measurable_swap]; exact hν
  let κ := ρ.condKernel
  have hswap : ∀ᵐ z ∂ρ, z.swap ∈ S := by
    apply (ae_map_iff measurable_swap.aemeasurable (hs.preimage measurable_swap)).2
    simpa using ha
  have hsec : ∀ᵐ y ∂ν, ∀ᵐ x ∂κ y, (x,y) ∈ S := by
    rw [← hfst]; apply Measure.ae_ae_of_ae_compProd (p := fun z => z.swap ∈ S); rw [ρ.disintegrate κ]; exact hswap
  let g := fun (x : X) (y : Y) => ENNReal.ofReal (Real.exp (c (x,y) + (ψ x).toReal))
  have hg : Measurable (Function.uncurry g) := (Real.measurable_exp.comp (hc.add (hψ.ereal_toReal.comp measurable_fst))).ennreal_ofReal
  let m := fun y => ∫⁻ x, g x y ∂κ y
  have hm : Measurable m := hg.lintegral_kernel_prod_left
  refine ⟨fun y => (Real.log (m y).toReal : ℝ), ?_, ?_⟩
  · exact (Real.measurable_log.comp hm.ennreal_toReal).coe_real_ereal
  · filter_upwards [hsec] with y hy
    have hv : m y = ENNReal.ofReal (Real.exp (φ y).toReal) := by
      change (∫⁻ x, g x y ∂κ y) = _
      calc
        _ = ∫⁻ _x : X, ENNReal.ofReal (Real.exp (φ y).toReal) ∂κ y := by
          apply lintegral_congr_ae
          filter_upwards [hy] with x hx
          have he := (hrel (x,y) hx).2.2
          change ENNReal.ofReal (Real.exp (c (x,y) + (ψ x).toReal)) = _
          rw [← he]; simp
        _ = _ := by simp
    obtain ⟨x,hx⟩ := hy.exists
    simp only [hv, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
    exact EReal.coe_toReal (hφtop y) (hrel (x,y) hx).2.1
