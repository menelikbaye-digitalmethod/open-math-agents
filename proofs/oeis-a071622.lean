import OMAStatements.S_oeis_a071622
set_option maxRecDepth 100000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a071622.main) := fun h => by
  have := h 20480 (by decide)
  rw [show OMA.S_oeis_a071622.a 20480 = -48 by decide +kernel] at this
  exact (not_lt_of_ge (sq_nonneg _)) (this.trans_le (by norm_num))
