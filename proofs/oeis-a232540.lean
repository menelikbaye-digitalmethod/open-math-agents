import OMAStatements.S_oeis_a232540

-- n = 2r with r = 6s + 5 prime, sigma n = 3(r + 1), and n(n+1)/2 = 1 + sigma n * (4s + 3), so the remainder is 1.
open OMA.S_oeis_a232540 ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_oeis_a232540.main := fun n ⟨⟨p, q, hp, hq, e⟩, h⟩ hne => by
  obtain ⟨r, hr, rfl⟩ : ∃ r, r.Prime ∧ n = 2 * r := by
    rcases Nat.prime_two.dvd_mul.1 (show 2 ∣ p * q by omega) with d | d
    · exact ⟨q, hq, by rw [e, ← (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 d]⟩
    · exact ⟨p, hp, by rw [e, ← (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 d, mul_comm]⟩
  have := hr.eq_two_or_odd
  obtain ⟨s, rfl⟩ : ∃ s, r = 6 * s + 5 := ⟨r / 6, by omega⟩
  have e : 2 * (6 * s + 5) * (2 * (6 * s + 5) + 1) / 2 = 1 + (2 + 1) * (6 * s + 5 + 1) * (4 * s + 3) :=
    Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)
  refine ⟨by omega, ?_⟩
  rw [isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_two_left.2 ⟨3*s+2, by omega⟩), sigma_one_apply,
    sigma_one_apply, Nat.prime_two.sum_divisors, hr.sum_divisors, e, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)
