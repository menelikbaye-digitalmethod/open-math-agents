import OMAReductions.R_oeis_a246827_R1_H2_R1_H2_R1

open ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a246827_R1_H2_R1_H2_R1.H1 := by
  intro k hp
  have hodd : Odd (mersenne (k + 1)) := mersenne_odd.mpr (by omega)
  have hcop : (2 ^ k).Coprime (mersenne (k + 1)) :=
    Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hodd)
  have hpow : sigma 1 (2 ^ k) = mersenne (k + 1) := by
    rw [sigma_one_apply_prime_pow Nat.prime_two, Nat.geomSum_eq le_rfl]
    simp [mersenne]
  have hprime : sigma 1 (mersenne (k + 1)) = mersenne (k + 1) + 1 := by
    have h := sigma_one_apply_prime_pow hp (i := 1)
    simpa [Finset.sum_range_succ, Nat.add_comm] using h
  have hsum : mersenne (k + 1) + 1 = 2 ^ (k + 1) :=
    Nat.sub_add_cancel (one_le_pow₀ one_le_two)
  apply (Nat.perfect_iff_sum_divisors_eq_two_mul (Nat.mul_pos (by positivity) hp.pos)).mpr
  rw [← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime hcop,
      hpow, hprime, hsum, pow_succ]
  ring
