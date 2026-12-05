import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R1_H2_R1.H2 := by
  intro S f q hq hf
  rw [Nat.factorization_prod hf, Finsupp.finsetSum_apply, Finset.card_filter]
  refine Finset.sum_le_sum fun p hp => ?_
  split_ifs with h
  · exact (hq.dvd_iff_one_le_factorization (hf p hp)).mp h
  · exact Nat.zero_le _
