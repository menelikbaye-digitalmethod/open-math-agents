import OMAStatements.S_oeis_a281882

/-!
C. R. Greathouse IV's argument for A281882. The original Lean proof is by
@zarnab222-dev, with a shorter version by @jured100.
-/

open OMA.S_oeis_a281882

theorem OMA.solution : type_of% @OMA.S_oeis_a281882.main := by
  intro p hp
  rw [IsTerm, ArithmeticFunction.sigma_one_apply, Nat.Prime.sum_divisors hp]
  constructor
  · intro hτ
    by_cases h₂ : p = 2
    · exact Or.inl h₂
    right
    obtain ⟨e, m, hm, h⟩ := Nat.exists_eq_two_pow_mul_odd (show p + 1 ≠ 0 by omega)
    have he : e ≠ 0 := by
      rintro rfl
      simp only [pow_zero, one_mul] at h
      exact (Nat.not_even_iff_odd.mpr hm) (h ▸ (hp.odd_of_ne_two h₂).add_one)
    -- Primality of the divisor count forces its odd-part factor to be 1.
    rw [h, Nat.Coprime.card_divisors_mul ((Nat.coprime_two_left.mpr hm).pow_left e),
      Nat.divisors_prime_pow Nat.prime_two, Finset.card_map, Finset.card_range,
      Nat.prime_mul_iff] at hτ
    obtain ⟨hnext, hm₁⟩ := hτ.resolve_right (by omega)
    rw [(Nat.divisors_card_eq_one_iff m).mp hm₁, mul_one] at h
    have hM : (2 ^ e - 1).Prime := (show p = 2 ^ e - 1 by omega) ▸ hp
    have he₁ : e ≠ 1 := by
      rintro rfl
      norm_num at hM
    -- Consecutive primes e and e+1 force e = 2.
    have hprime := (Nat.prime_of_pow_sub_one_prime he₁ hM).2
    have : e = 2 := by
      have := hprime.eq_two_or_odd
      have := hnext.eq_two_or_odd
      omega
    subst e
    norm_num at h
    omega
  · rintro (rfl | rfl) <;> decide
