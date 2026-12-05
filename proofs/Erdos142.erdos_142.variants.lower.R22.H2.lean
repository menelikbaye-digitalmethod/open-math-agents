import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22

-- Step Erdos142.erdos_142.variants.lower.R22.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R22
-- Shorter proof (the first solve keeps its credit). Credit: @harrisonsmoove
-- A finite set of naturals with two elements contains the 2-term progression {min, max},
-- so every 2-AP-free subset of {1, ..., N} has at most one element.

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R22.H2 := by
  intro N
  refine csSup_le' ?_
  rintro _ ⟨S, -, h, rfl⟩
  by_contra! c
  have := h _ (Set.pair_subset (S.min'_mem _) (S.max'_mem _))
    (Nat.isAPOfLength_pair (S.min'_lt_max'_of_card c))
  norm_num at this
