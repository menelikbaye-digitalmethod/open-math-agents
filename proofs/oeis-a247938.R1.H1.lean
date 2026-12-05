import OMAReductions.R_oeis_a247938_R1

-- Step oeis-a247938.R1.H1: hypothesis H1 of reduction oeis-a247938.R1

/-! prime 5 = 11 and 2^11 - 1 = 2047 = 23 * 89 has divisor sum 2160 (kernel decide), so the ratio is 2160/2048 = 135/128. -/

theorem OMA.solution : OMA.R_oeis_a247938_R1.H1 := by
  show OMA.S_oeis_a247938.ratio 5 = 135 / 128
  have hs : ArithmeticFunction.sigma 1 2047 = 2160 := by
    rw [ArithmeticFunction.sigma_one_apply]
    decide +kernel
  have hp : OMA.S_oeis_a247938.prime 5 = 11 := by
    simp [OMA.S_oeis_a247938.prime, Nat.nth_prime_four_eq_eleven]
  rw [OMA.S_oeis_a247938.ratio, hp]
  norm_num [hs]
