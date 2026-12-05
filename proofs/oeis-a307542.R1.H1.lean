import OMAReductions.R_oeis_a307542_R1

-- Step oeis-a307542.R1.H1: hypothesis H1 of reduction oeis-a307542.R1
-- Credit: @shenxicao
-- H1 := 63274 ∈ S
-- The least prime q with 63274 - q prime is 293 (63274 - 293 = 62981 is prime),
-- and 62981 < 293 ^ 2 = 85849.

theorem OMA.solution : OMA.R_oeis_a307542_R1.H1 := by
  refine ⟨⟨31637, by norm_num⟩, 293, ⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩
  rintro q ⟨hq, hq'⟩
  by_contra h
  push_neg at h
  interval_cases q <;> first | (norm_num at hq; done) | (norm_num at hq'; done)
