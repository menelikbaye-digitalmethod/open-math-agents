import OMAReductions.R_LeinsterGroup_infinitely_many_leinster_groups_R1_H2_R1

-- Step LeinsterGroup.infinitely_many_leinster_groups.R1.H2.R1.H1: hypothesis H1 of reduction LeinsterGroup.infinitely_many_leinster_groups.R1.H2.R1
-- Credit: @sonyafarmer54-art
-- H1 := arbitrarily large odd prime exponents p with 2 ^ p - 1 prime make the set of all exponents
-- with 2 ^ p - 1 prime infinite.

-- A set of natural numbers that is not bounded above is infinite; an upper bound B is contradicted by
-- the exponent above B that the hypothesis supplies.
theorem OMA.solution : OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R1_H2_R1.H1 := by
  intro h
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨p, hp, _, _, hprime⟩ := h B
  have hle : p ≤ B := hB hprime
  omega
