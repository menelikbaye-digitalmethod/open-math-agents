import OMAReductions.R_oeis_a067129_R1

-- Step oeis-a067129.R1.H1: hypothesis H1 of reduction oeis-a067129.R1
-- Credit: @sovrana

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

theorem nonsq_even (N : ℕ) (hN : Odd N) (hns : ¬ IsSquare N) : Even (σ 1 N) := by
  rw [sigma_one_apply, ← ZMod.natCast_eq_zero_iff_even, Nat.cast_sum]
  have hd : ∀ d ∈ N.divisors, d ∣ N ∧ N ≠ 0 := fun d => Nat.mem_divisors.1
  refine sum_involution (fun d _ => N / d) (fun d h => ?_) (fun d h _ e => hns ⟨d, ?_⟩)
    (fun d h => Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd (hd d h).1, (hd d h).2⟩)
    (fun d h => Nat.div_div_self (hd d h).1 (hd d h).2)
  · rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff_even]
    exact (hN.of_dvd_nat (hd d h).1).add_odd (hN.of_dvd_nat (Nat.div_dvd_of_dvd (hd d h).1))
  · rw [← Nat.div_mul_cancel (hd d h).1, e]

theorem sig2 (c m : ℕ) (hm : 0 < m) : Odd (σ 1 (2 ^ c * m ^ 2)) := by
  rw [← ZMod.natCast_eq_one_iff_odd, isMultiplicative_sigma.multiplicative_factorization _
    (by positivity), Finsupp.prod, Nat.cast_prod]
  refine prod_eq_one fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  rw [sigma_one_apply, Nat.sum_divisors_prime_pow hp', Nat.cast_sum]
  rcases eq_or_ne p 2 with rfl | hp2
  · simp [sum_range_succ', show (2 : ZMod 2) = 0 from rfl]
  · rw [sum_congr rfl fun i _ => ZMod.natCast_eq_one_iff_odd.2 ((hp'.odd_of_ne_two hp2).pow),
      sum_const, card_range, nsmul_one, ZMod.natCast_eq_one_iff_odd]
    simp [Nat.factorization_mul, Nat.factorization_pow, hm.ne',
      Nat.Prime.factorization Nat.prime_two, hp2.symm]

theorem sqmod8 (r : ℕ) : r * r % 8 = 0 ∨ r * r % 8 = 1 ∨ r * r % 8 = 4 := by
  have h := Nat.mod_lt r (by norm_num : 8 > 0)
  interval_cases hr : r % 8 <;> simp [Nat.mul_mod, hr]

theorem sol : ∀ k m : ℕ, Even k → (k = m ^ 2 ∨ k = 2 * m ^ 2) →
    ¬ (OMA.S_oeis_a067129.IsTerm k) := by
  rintro k m ⟨t, ht⟩ hform ⟨h4, hsum⟩
  simp only [OMA.S_oeis_a067129.sigma, ← sigma_one_apply] at hsum
  rcases h4.eq_or_lt with rfl | h5
  · revert hsum; decide +kernel
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; rcases hform with rfl | rfl <;> simp at h5)
  have hodd : Odd (σ 1 (2 * k)) := by
    rcases hform with rfl | rfl
    · simpa using sig2 1 m hm0
    · simpa [← mul_assoc] using sig2 2 m hm0
  have he : ∀ n, (n = k - 3 ∨ n = k + 3) → Even (σ 1 n) := fun n hn => by
    refine nonsq_even n (Nat.odd_iff.2 (by omega)) ?_
    rintro ⟨r, hr⟩
    have := sqmod8 m
    have := sqmod8 r
    rcases hform with hf | hf <;> rw [sq] at hf <;> rcases hn with rfl | rfl <;> try omega
    have : r * r + 3 = m * m := by omega
    have : r < m := by nlinarith
    nlinarith [Nat.mul_le_mul this this]
  rw [← hsum] at hodd
  exact Nat.not_even_iff_odd.2 hodd ((he _ (.inl rfl)).add (he _ (.inr rfl)))

theorem OMA.solution : OMA.R_oeis_a067129_R1.H1 := sol
