import OMAReductions.R_Erdos564_erdos_564_R1_H1_R1_H2_R2

-- Step Erdos564.erdos_564.R1.H1.R1.H2.R2.H1: hypothesis H1 of reduction Erdos564.erdos_564.R1.H1.R1.H2.R2
-- Credit: @sonyafarmer54-art
-- H1 := a strict counting bound (sum of the single events below the number of completions plus one
-- parent intersection per nonroot candidate) produces a completion with no monochromatic k-set.

-- The merged reduction file already carries a complete proof of this hypothesis: its theorem
-- completion_certificate counts the completions of the free triples, bounds the union of the bad events
-- by the forest inequality finset_card_biUnion_add_sum_parent_inter_le, and picks a completion outside
-- that union. This file only records that theorem as the solution; the argument is due to the author of
-- the reduction.
theorem OMA.solution : OMA.R_Erdos564_erdos_564_R1_H1_R1_H2_R2.H1 :=
  OMA.R_Erdos564_erdos_564_R1_H1_R1_H2_R2.completion_certificate
