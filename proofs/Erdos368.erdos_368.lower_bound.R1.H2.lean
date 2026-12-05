import OMAReductions.R_Erdos368_erdos_368_lower_bound_R1

theorem OMA.solution : OMA.R_Erdos368_erdos_368_lower_bound_R1.H2 := fun n _ =>
  Nat.cast_pos.2 (Nat.prime_maxPrimeFac_of_one_lt _ (by nlinarith)).pos
