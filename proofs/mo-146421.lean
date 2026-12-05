import OMAStatements.S_mo_146421

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_146421 MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_146421.main := by
  intro μ _ Ω _ P _ C Z hC _ init trans conv g hg bound
  have law (n : ℕ) (f : S → ENNReal) :
      (∫⁻ ω, f (C n ω) ∂P) = ((step μ)^[n] f) (1,1) := by
    induction n generalizing f with
    | zero =>
      calc
        _ = ∫⁻ _ : Ω, f (1,1) ∂P := lintegral_congr_ae (init.mono fun ω h => congrArg f h)
        _ = _ := by simp
    | succ n ih => rw [trans, ih, Function.iterate_succ_apply]
  simp_rw [← law, Function.comp_apply]
  apply tendsto_lintegral_of_dominated_convergence (fun _ => 1)
  · intro n
    exact hg.measurable.comp (measurable_of_countable frac |>.comp (hC n))
  · exact fun n => Eventually.of_forall fun ω => bound _
  · simp
  · exact conv.mono fun ω h => (hg.tendsto _).comp h
