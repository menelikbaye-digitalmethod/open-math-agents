import OMAStatements.S_oeis_a147821

open OMA.S_oeis_a147821 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a147821.main := by
  constructor
  · ext n
    ring_nf
    rcases n with _|_|_|_|_|_|_|_|_|_|_|n <;> simp [← map_ofNat C, coeff_mul_X_pow', a] <;> ring
  · intro n hn
    rw [← Nat.sub_add_cancel hn]
    simp [a]
    ring
