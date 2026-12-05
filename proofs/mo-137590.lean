import OMAStatements.S_mo_137590

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_137590 MeasureTheory
open scoped Interval Matrix Matrix.Norms.Elementwise

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_137590.main := by
  intro p q u hu hgroup
  have hi : Continuous (fun s => (u s)⁻¹) := by
    have h (s) : (u s)⁻¹ = (u s).adjugate := by
      simp [Matrix.inv_def, (hgroup s).2]
    simpa only [h] using hu.continuous.matrix_adjugate
  let A := fun (v : V) (s : V) => (u s)⁻¹ * (fderiv ℝ u s v)
  have hA (v : V) : Continuous (A v) := by
    exact hi.mul ((hu.continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk (continuous_const (y := v))))
  have hc : Continuous (coeff u) := by
    let a : V := (1,0,0)
    let b : V := (0,1,0)
    let c : V := (0,0,1)
    have triple (v w z : V) := ((hA v).mul (hA w)).mul (hA z)
    have cyclic := ((triple a b c).add (triple b c a)).add (triple c a b)
    exact (((cyclic.sub (triple a c b)).sub (triple b a c)).sub (triple c b a)).matrix_trace
  refine ⟨?_, ?_, ?_⟩
  · have h := intervalIntegral.continuous_parametric_primitive_of_continuous
      (μ := volume) (a₀ := 0) (f := fun z : P => fun t : ℝ => coeff u (t,z))
      (hc.comp (continuous_snd.prodMk continuous_fst))
    change Continuous (fun s : V => ∫ t in (0:ℝ)..s.1, coeff u (t,s.2))
    exact h.comp (continuous_swap : Continuous (Prod.swap : V → P × ℝ))
  · intro t z
    have hz : Continuous (fun r : ℝ => coeff u (r,z)) :=
      hc.comp (continuous_id.prodMk continuous_const)
    exact intervalIntegral.integral_hasDerivAt_right (hz.intervalIntegrable ..)
      hz.stronglyMeasurable.stronglyMeasurableAtFilter hz.continuousAt
  · simp [F, H]
