import OMAStatements.S_mo_412192

-- Problem: MathOverflow 412192 (prime factorization of 744^2 + 744*3 - 196884*2)
-- Credit: @SulkBash

/-- The value is `162000 = 2^4 * 3^4 * 5^3`; a prime divides it iff it is `2`, `3` or `5`. -/
theorem OMA.solution : type_of% @OMA.S_mo_412192.main := by
  refine ⟨by norm_num, ?_⟩
  intro p hp
  constructor
  · intro h
    have e : (162000 : ℕ) = 2 ^ 4 * 3 ^ 4 * 5 ^ 3 := by norm_num
    rw [e] at h
    rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
          (hp.dvd_of_dvd_pow h)))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp (hp.dvd_of_dvd_pow h)))
  · rintro (rfl | rfl | rfl) <;> norm_num
