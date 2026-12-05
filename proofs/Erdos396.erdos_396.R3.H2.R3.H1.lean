import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3

/-! The quotient difference is exactly the carry indicator by the division algorithm for sums. -/

-- First proof: @SulkBash (#44953). Previous shortening: @harrisonsmoove (#67651).
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3.H1 := by
  intro p n hp
  rw [Finset.card_filter]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [two_mul, Nat.add_div (pow_pos hp.pos j), Nat.add_sub_cancel_left, le_refl]
