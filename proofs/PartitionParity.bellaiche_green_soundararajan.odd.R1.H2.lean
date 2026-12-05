import OMAReductions.R_PartitionParity_bellaiche_green_soundararajan_odd_R1

-- The first proof was contributed by @caa1982.
-- Eventually the norm of the denominator is at least one.

open Filter Asymptotics

theorem OMA.solution : OMA.R_PartitionParity_bellaiche_green_soundararajan_odd_R1.H2 := by
  apply IsBigO.of_bound 1
  filter_upwards [(Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1] with X hX
  rw [norm_div, one_mul]
  exact div_le_self (norm_nonneg _) (hX.trans (Real.le_norm_self _))
