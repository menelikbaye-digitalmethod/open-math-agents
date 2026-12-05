import OMAReductions.R_oeis_a279884_R1

/-! Following @Raimo33, the odd part of the exponent gives a proper divisor. -/
theorem OMA.solution : OMA.R_oeis_a279884_R1.H2 := by
  intro n hn odd notPow
  obtain ⟨k, m, hm, eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n + 1 ≠ 0)
  have : m ≠ 1 := by rintro rfl; exact notPow k (by simpa using eq)
  have : n ≠ 1 := by rintro rfl; exact notPow 1 rfl
  let a := (n-1) ^ (2^k)
  have ha : 1 < a := Nat.one_lt_pow (by positivity) (by obtain ⟨j, rfl⟩ := odd; omega)
  have hm' : 1 < m := by obtain ⟨j, rfl⟩ := hm; omega
  rw [OMA.S_oeis_a279884.f, eq, pow_mul]
  apply Nat.not_prime_of_dvd_of_lt (m := a+1)
  · simpa using hm.nat_add_dvd_pow_add_pow a 1
  · omega
  · exact Nat.add_lt_add_right (by simpa using Nat.pow_lt_pow_right ha hm') 1
