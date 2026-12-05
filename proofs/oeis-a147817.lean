import OMAStatements.S_oeis_a147817

open OMA.S_oeis_a147817 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a147817.main := by
  refine ⟨?_, fun n hn => ?_⟩
  · ext n
    ring_nf
    rcases n with _|_|_|_|_|_|_|_|_|n <;> simp [← map_ofNat C, coeff_mul_X_pow', a, Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_eval] <;> ring
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    qify
    simp [a, Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_eval]
    ring
