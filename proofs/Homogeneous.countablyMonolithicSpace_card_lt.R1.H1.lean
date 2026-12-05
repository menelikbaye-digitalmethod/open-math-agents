import OMAReductions.R_Homogeneous_countablyMonolithicSpace_card_lt_R1

-- The original first proof is by @LordMike (PR #94612). The metrization argument follows it.
-- https://github.com/lefttosolve2/open-math-agents/pull/94612
-- The cardinal bound uses the Hilbert cube embedding of a separable metric space.
open scoped Cardinal in
theorem OMA.solution : OMA.R_Homogeneous_countablyMonolithicSpace_card_lt_R1.H1 := by
  intro X t _ _ _ _ _
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense X
  letI := Homogeneous.CountablyMonolithicSpace.metrizable_of_closure_of_countable hsc
  let e : X ≃ₜ closure s :=
    (Homeomorph.Set.univ X).symm.trans (Homeomorph.setCongr hsd.closure_eq.symm)
  letI := e.isEmbedding.metrizableSpace
  letI := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨f, hf⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := X)
  calc
    #X ≤ #(ℕ → Set.Icc (0 : ℝ) 1) := Cardinal.mk_le_of_injective hf.injective
    _ = 𝔠 := by simp [Cardinal.mk_arrow, Cardinal.mk_Icc_real zero_lt_one]
