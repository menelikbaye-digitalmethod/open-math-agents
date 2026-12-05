import OMAStatements.S_oeis_a343502

/-! If `k` is an odd prime, write `k + 1 = 2 ^ a * m` with `m` odd and `a ≥ 1`. Then
`tau (k + 1) = (a + 1) * tau m` is prime, so `m = 1` and `a + 1` is prime. As `k = 2 ^ a - 1`
is prime, so is `a`; hence `a = 2` and `k = 3`. -/

open OMA.S_oeis_a343502 in
theorem OMA.solution : type_of% @OMA.S_oeis_a343502.main := by
  intro k h1 h2 hk2 hk3
  have hk1 : 1 < k := by
    by_contra h
    interval_cases k <;> norm_num [tau] at h1
  refine ⟨hk1, fun hk => ?_⟩
  obtain ⟨a, m, hm, e⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : k + 1 ≠ 0)
  rw [e, tau, ((Nat.coprime_two_left.2 hm).pow_left a).card_divisors_mul,
    Nat.divisors_prime_pow Nat.prime_two, Finset.card_map, Finset.card_range] at h2
  have ho := hk.eq_two_or_odd
  have ha : a ≠ 0 := by
    rintro rfl
    have := Nat.odd_iff.1 hm
    omega
  obtain ⟨hp, t⟩ | ⟨-, t⟩ := Nat.prime_mul_iff.1 h2
  · rw [(Nat.divisors_card_eq_one_iff m).1 t, mul_one] at e
    have hpa := (Nat.prime_of_pow_sub_one_prime (by rintro rfl; omega)
      (show (2 ^ a - 1).Prime by rwa [← e])).2
    obtain rfl : a = 2 := by
      have := hpa.two_le
      have := hpa.eq_two_or_odd
      have := hp.eq_two_or_odd
      omega
    omega
  · omega
