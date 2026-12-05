import OMAStatements.S_oeis_a138220

-- Reduction oeis-a138220.R1 of A138220: generalized Fermat primes (30*k)^(2^m) + 1.
-- Credit: @markgoho
-- Proves the base cases m = 0 (k = 1, p = 31), m = 1 (k = 3, p = 8101), and
-- m = 2 (k = 3, p = 65610001, certified via Lucas primality with base 11),
-- and splits the remaining exponents into the finite search range 3 <= m <= 10
-- and the open asymptotic range m > 10.

namespace OMA.R_oeis_a138220_R1

private lemma pow_step {p : ℕ} {a b c : ZMod p} {e s n : ℕ}
    (he : e * s = n) (h1 : a ^ e = b) (h2 : b ^ s = c) : a ^ n = c := by
  rw [← he, pow_mul, h1, h2]

private lemma base_pow_65610001 : (11 : ZMod 65610001) ^ 2187000 = 48740272 := by
  have h1 : (11 : ZMod 65610001) ^ 2 = 121 := by decide
  have h2 : (11 : ZMod 65610001) ^ 4 = 14641 := pow_step (s := 2) (by norm_num) h1 (by decide)
  have h3 : (11 : ZMod 65610001) ^ 8 = 17528878 := pow_step (s := 2) (by norm_num) h2 (by decide)
  have h4 : (11 : ZMod 65610001) ^ 24 = 14200948 := pow_step (s := 3) (by norm_num) h3 (by decide)
  have h5 : (11 : ZMod 65610001) ^ 72 = 39843094 := pow_step (s := 3) (by norm_num) h4 (by decide)
  have h6 : (11 : ZMod 65610001) ^ 216 = 23810941 := pow_step (s := 3) (by norm_num) h5 (by decide)
  have h7 : (11 : ZMod 65610001) ^ 648 = 1902098 := pow_step (s := 3) (by norm_num) h6 (by decide)
  have h8 : (11 : ZMod 65610001) ^ 1944 = 44394603 := pow_step (s := 3) (by norm_num) h7 (by decide)
  have h9 : (11 : ZMod 65610001) ^ 5832 = 6381112 := pow_step (s := 3) (by norm_num) h8 (by decide)
  have h10 : (11 : ZMod 65610001) ^ 17496 = 2952991 := pow_step (s := 3) (by norm_num) h9 (by decide)
  have h11 : (11 : ZMod 65610001) ^ 87480 = 18609032 := pow_step (s := 5) (by norm_num) h10 (by decide)
  have h12 : (11 : ZMod 65610001) ^ 437400 = 57658724 := pow_step (s := 5) (by norm_num) h11 (by decide)
  exact pow_step (s := 5) (by norm_num) h12 (by decide)

private lemma prime_65610001 : Nat.Prime 65610001 := by
  have hdiv2 : (11 : ZMod 65610001) ^ (65610000 / 2) = 65610000 :=
    pow_step (s := 15) (by norm_num) base_pow_65610001 (by decide)
  have hdiv3 : (11 : ZMod 65610001) ^ (65610000 / 3) = 19595239 :=
    pow_step (s := 10) (by norm_num) base_pow_65610001 (by decide)
  have hdiv5 : (11 : ZMod 65610001) ^ (65610000 / 5) = 22488394 :=
    pow_step (s := 6) (by norm_num) base_pow_65610001 (by decide)
  have hfull : (11 : ZMod 65610001) ^ 65610000 = 1 :=
    pow_step (s := 2) (by norm_num) hdiv2 (by decide)
  apply lucas_primality 65610001 (11 : ZMod 65610001) hfull
  intro q hq hdvd
  have hfac : (65610001 - 1 : ℕ) = 2 ^ 4 * (3 ^ 8 * 5 ^ 4) := by norm_num
  rw [hfac] at hdvd
  rcases hq.dvd_mul.mp hdvd with h2 | h35
  · have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)
    subst hq2; rw [show 65610001 - 1 = 65610000 by rfl, hdiv2]; decide
  · rcases hq.dvd_mul.mp h35 with h3 | h5
    · have hq3 : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h3)
      subst hq3; rw [show 65610001 - 1 = 65610000 by rfl, hdiv3]; decide
    · have hq5 : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h5)
      subst hq5; rw [show 65610001 - 1 = 65610000 by rfl, hdiv5]; decide

/-- Finite witness search for exponents 3 <= m <= 10. -/
def H1 : Prop := ∀ m : ℕ, 3 ≤ m → m ≤ 10 → ∃ k : ℕ, 0 < k ∧ ((30 * k) ^ (2 ^ m) + 1).Prime

/-- Open asymptotic core for exponents m > 10. -/
def H2 : Prop := ∀ m : ℕ, 10 < m → ∃ k : ℕ, 0 < k ∧ ((30 * k) ^ (2 ^ m) + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a138220.main := by
  intro h1 h2 m
  by_cases h0 : m = 0
  · subst h0
    exact ⟨1, by omega, by norm_num⟩
  · by_cases h1' : m = 1
    · subst h1'
      exact ⟨3, by omega, by norm_num⟩
    · by_cases h2' : m = 2
      · subst h2'
        refine ⟨3, by omega, ?_⟩
        have heq : (30 * 3) ^ (2 ^ 2) + 1 = 65610001 := by norm_num
        rw [heq]
        exact prime_65610001
      · by_cases h10 : m ≤ 10
        · exact h1 m (by omega) h10
        · exact h2 m (by omega)

end OMA.R_oeis_a138220_R1
