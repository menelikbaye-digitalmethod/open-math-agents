import OMAStatements.S_oeis_a074976
open OMA.S_oeis_a074976 Real

-- a 4 = round (1/(sqrt 11 - sqrt 7)) < 2 since 2/3 + sqrt 7 < sqrt 11.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a074976.main) := fun h => by
  have := h.1 4 le_rfl
  simp [a, nthPrime, round_eq, Int.le_floor] at this
  linarith [inv_lt_of_inv_lt₀ (by norm_num) (by linarith [(lt_sqrt_of_sq_lt (by nlinarith [sq_sqrt (x := 7) (by norm_num)]) : 2/3 + √7 < √11)] : (3/2:ℝ)⁻¹ < √11 - √7)]
