import OMAReductions.R_oeis_a000215_R2

-- Reduction oeis-a000215.R2.H3.R1 of step oeis-a000215.R2.H3.
-- Credit: @joe-salamy
-- The step bounds the least prime factor of a semiprime Fermat number F_n = p * q. Its
-- hypothesis lists three ranges of n, and the ranges are genuinely different: F20 and F24 have
-- no known factor, while for n >= 33 the prime divisors are all 1 mod 2^(n+2) and the bound is
-- the asymptotic statement. Splitting by the range lets each case be attacked on its own.

namespace OMA.R_oeis_a000215_R2_H3_R1

/-- The index 20, where F20 has no known factor. -/
def H1 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q →
    p * q = 2 ^ (2 ^ 20) + 1 → p < 3 * 2 ^ ((2 ^ 20) / 2 - 20 - 2)

/-- The index 24, where F24 has no known factor. -/
def H2 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q →
    p * q = 2 ^ (2 ^ 24) + 1 → p < 3 * 2 ^ ((2 ^ 24) / 2 - 24 - 2)

/-- All indices from 33 on, the unbounded range. -/
def H3 : Prop := ∀ n p q : ℕ, 33 ≤ n → p.Prime → q.Prime → p ≤ q →
    p * q = 2 ^ (2 ^ n) + 1 → p < 3 * 2 ^ ((2 ^ n) / 2 - n - 2)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000215_R2.H3 := by
  intro h1 h2 h3 n p q hn hp hq hle heq
  rcases hn with rfl | rfl | hn
  · exact h1 p q hp hq hle heq
  · exact h2 p q hp hq hle heq
  · exact h3 n p q hn hp hq hle heq

end OMA.R_oeis_a000215_R2_H3_R1
