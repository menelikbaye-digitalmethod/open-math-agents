import OMAStatements.S_oeis_a274000
theorem OMA.solution : type_of% @OMA.S_oeis_a274000.main := fun p => and_congr_right fun _ => exists_congr fun k => and_congr_right fun _ => ⟨fun h j => pow_right_comm 4 k j ▸ h.trans (Nat.sub_one_dvd_pow_sub_one _ j), fun h => by simpa using h 1⟩
