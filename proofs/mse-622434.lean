import OMAStatements.S_mse_622434

-- A face diagonal d of a cube with edge a > 0 satisfies d ^ 2 = 2 * a ^ 2.
-- Original proof: @Genbox (#44563); factorization argument: @adamwoodland-personal (#71820).
-- Reduce the exponent of 2 modulo 2 to close the parity contradiction directly.
theorem OMA.solution : type_of% @OMA.S_mse_622434.main := by
  rintro a ⟨ha, -, -, ⟨d, hd⟩, -⟩
  have := congrArg (·.factorization 2 % 2) hd
  norm_num [Nat.factorization_mul, ha.ne', ← two_mul, Nat.prime_two] at *
