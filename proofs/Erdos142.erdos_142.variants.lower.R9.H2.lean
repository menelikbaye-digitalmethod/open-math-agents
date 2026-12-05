import OMAReductions.R_Erdos142_erdos_142_variants_lower_R9

-- Step Erdos142.erdos_142.variants.lower.R9.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R9
-- Shorter proof (the first solve keeps its credit). Credit: @harrisonsmoove
-- A k-AP-free subset of {1, ..., M} is also one of {1, ..., N} when M <= N, so the supremum for M is at most the one for N.

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R9.H2 := by
  intro k _ M N h
  refine csSup_le' ?_
  rintro _ ⟨S, hS, f, rfl⟩
  exact le_csSup ⟨N, by rintro _ ⟨T, hT, -, rfl⟩; simpa using Finset.card_le_card hT⟩
    ⟨S, hS.trans (Finset.Icc_subset_Icc_right h), f, rfl⟩
