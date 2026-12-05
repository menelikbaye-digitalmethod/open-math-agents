import OMAReductions.R_OeisA114137_conjecture1_R1

-- Step OeisA114137.conjecture1.R1.H1: hypothesis H1 of reduction OeisA114137.conjecture1.R1
-- Credit: @mr-lock
-- H1 := ∀ M : ℕ, M ≤ 43 → ∃ n : ℕ, M < n ∧ n ≤ 64 ∧ OeisA114137.a n = 1
-- Witness n = 64: 2^64 + 1 = 274177 * 67280421310721 (Fermat number F6), a product of two primes,
-- so the first odd semiprime above 2^64 is 2^64 + 1 itself. The Lucas certificate for the large
-- factor follows the one in proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R3.H1.R1.H1.lean.

theorem OMA.solution : OMA.R_OeisA114137_conjecture1_R1.H1 := by
  have hbig : Nat.Prime 67280421310721 := by
    refine lucas_primality 67280421310721 (3 : ZMod 67280421310721) (by reduce_mod_char) ?_
    intro r hr hd
    rw [show 67280421310721 - 1 = 2 ^ 8 * 5 * 47 * 373 * 2998279 by decide] at hd
    simp only [hr.dvd_mul, or_assoc] at hd
    rcases hd with h | h | h | h | h
    · have he := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)
      subst r
      reduce_mod_char
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp h
      subst r
      reduce_mod_char
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 47)).mp h
      subst r
      reduce_mod_char
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 373)).mp h
      subst r
      reduce_mod_char
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2998279)).mp h
      subst r
      reduce_mod_char
      decide
  have hsmall : Nat.Prime 274177 := by norm_num
  have hsemi : (2 ^ 64 + 1 : ℕ).IsSemiprime := by
    rw [show (2 ^ 64 + 1 : ℕ) = 274177 * 67280421310721 by norm_num]
    exact hsmall.mul_isAlmostPrime_two hbig
  have hodd : Odd (2 ^ 64 + 1 : ℕ) := Nat.odd_iff.mpr (by norm_num)
  have ha : OeisA114137.a 64 = 1 := by
    rw [OeisA114137.a_eq_of 64 (2 ^ 64 + 1) ⟨hsemi, hodd⟩ (Nat.lt_succ_self _)
      (fun x h1 h2 => absurd h2 (not_lt.mpr (Nat.succ_le_of_lt h1)))]
    exact Nat.add_sub_cancel_left _ _
  intro M hM
  exact ⟨64, by omega, le_refl _, ha⟩
