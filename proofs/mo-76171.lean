import OMAStatements.S_mo_76171

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_76171 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_76171.main := by
  intro Ω _ μ _ n a b F _ _ _ regular
  have pathwise : ∀ᵐ ω ∂μ, flux (a ω) (b ω) (F ω) = divVolume (a ω) (b ω) (F ω) := by
    filter_upwards [regular] with ω h
    obtain ⟨hle, hd, hi⟩ := h
    exact (integral_divergence_of_hasFDerivAt_off_countable
      (a ω) (b ω) hle (F ω) (fderiv ℝ (F ω)) ∅ Set.countable_empty
      hd.continuous.continuousOn (fun x _ => (hd x).hasFDerivAt) hi).symm
  refine ⟨pathwise, fun p _ => integral_congr_ae ?_⟩
  filter_upwards [pathwise] with ω h using congrArg (· ^ p) h
