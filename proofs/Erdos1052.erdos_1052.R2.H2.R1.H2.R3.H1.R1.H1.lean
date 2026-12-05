import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H1.R1
-- Credit: @HomelessNoodles
-- H1 := ∀ D k a : ℕ, ∀ T : Finset ℕ,     Odd D → 1 ≤ a →     (∀ p ∈ T, p.Prime ∧ p ≠ 2) →     (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * D * (∏ p ∈ T, p) →     (∑ p ∈ T, (1 + p).factorization 2) = a + 1 - k ∧ T.card ≤ a + 1 - k

/-
Compare the exponent of 2 on both sides. On the left, 2 ^ a + 1 is odd (a is at least 1), so the
exponent is the sum over T of the exponent of 2 in 1 + p. On the right, D and every p in T are odd,
so the exponent is a + 1 - k. Each 1 + p is even, so every summand is at least 1, which bounds the
number of primes in T by the same quantity.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R1.H1 := by
  intro D k a T hD ha hT h
  have hT0 : ∀ p ∈ T, p ≠ 0 := fun p hp => (hT p hp).1.ne_zero
  have hT1 : ∀ p ∈ T, 1 + p ≠ 0 := fun p _ => by omega
  have hP0 : (∏ p ∈ T, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr hT0
  have hP1 : (∏ p ∈ T, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hT1
  have hD0 : D ≠ 0 := by
    rintro rfl
    exact absurd hD (by decide)
  have hz : ¬ 2 ∣ 2 ^ a + 1 := by
    rw [Nat.dvd_add_right (dvd_pow_self 2 (by omega : a ≠ 0))]
    norm_num
  have hDn : ¬ 2 ∣ D := by
    rw [← even_iff_two_dvd]
    exact Nat.not_even_iff_odd.mpr hD
  have hPn : ¬ 2 ∣ ∏ p ∈ T, p := by
    intro h2
    obtain ⟨p, hp, hdp⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h2
    have h2p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hT p hp).1).mp hdp
    exact (hT p hp).2 h2p.symm
  have key := congrArg (fun x => x.factorization 2) h
  rw [Nat.factorization_mul (by omega) hP1, Nat.factorization_mul (by positivity) hP0,
    Nat.factorization_mul (by positivity) hD0, Nat.factorization_prod hT1] at key
  simp only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hz,
    Nat.factorization_eq_zero_of_not_dvd hDn, Nat.factorization_eq_zero_of_not_dvd hPn,
    Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_two.factorization_self, smul_eq_mul,
    mul_one, zero_add, add_zero, Finsupp.coe_finsetSum, Finset.sum_apply] at key
  refine ⟨key, ?_⟩
  rw [← key, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro p hp
  have hodd : Odd p := (hT p hp).1.odd_of_ne_two (hT p hp).2
  have h2 : 2 ∣ 1 + p := by
    rw [add_comm, ← even_iff_two_dvd]
    exact hodd.add_one
  exact (Nat.prime_two.dvd_iff_one_le_factorization (hT1 p hp)).mp h2
