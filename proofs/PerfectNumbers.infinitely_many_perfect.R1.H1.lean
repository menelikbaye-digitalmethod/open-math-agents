import OMAReductions.R_PerfectNumbers_infinitely_many_perfect_R1

-- Credit: @LordMike
-- The proof is the merged proof of PerfectNumbers.infinitely_many_even_perfect.R1.H2 by @596050, word
-- for word; H1 here is that hypothesis character for character. Its credits: @JamesSlash for the original merged proof; Aaron Anderson for the Mathlib Archive
-- Euclid proof, also used in @ivillar's pending PR #12646. This version replaces the auxiliary
-- theorem with Mathlib's prime-power divisor sum and geometric-sum formula.

open ArithmeticFunction

theorem OMA.solution : OMA.R_PerfectNumbers_infinitely_many_perfect_R1.H1 := by
  intro k pr
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul, ← mul_assoc, ← pow_succ',
    ← sigma_one_apply, mul_comm,
    isMultiplicative_sigma.map_mul_of_coprime
      ((Odd.coprime_two_right (by simp)).pow_right _),
    sigma_one_apply_prime_pow Nat.prime_two, Nat.geomSum_eq (by decide)]
  · simp [pr, sigma_one_apply]
    rfl
  · positivity
