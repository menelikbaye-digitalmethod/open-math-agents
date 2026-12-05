import OMAReductions.R_mo_188253_R1
/-! Counting the blocks from a certified recombination space.
Credit: @RGerhardt-Pressmind. -/
open OMA.S_mo_188253 OMA.R_mo_188253_R1
theorem OMA.solution : OMA.R_mo_188253_R1.H1 := by
  intro r s block hs
  have hi : LinearIndependent ℚ (indicator block) := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro c h j
    obtain ⟨i,hi⟩ := hs j
    have e := congrFun h i
    simpa [Finset.sum_apply, Pi.smul_apply, indicator, hi, smul_eq_mul] using e
  simpa using finrank_span_eq_card hi
