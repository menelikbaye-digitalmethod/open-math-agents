import OMAStatements.S_oeis_a325638
import Mathlib

-- Reduction oeis-a325638.R1: if sigma(m) is a carryless multiple of 2m, then m is even.
-- A carryless product with the even factor 2m is an XOR of even numbers, hence even, so
-- sigma(m) must be even. For an odd square m, sigma(m) is odd (the divisors pair up as d ↔ m / d,
-- all odd, with the square root unpaired), which rules out odd squares (H1, elementary).
-- The odd non-squares, whose divisor sum is even, remain (H2).

namespace OMA.R_oeis_a325638_R1

open OMA.S_oeis_a325638

/-- Squares: a square `m` with `sigma m` a carryless multiple of `2 m` is even. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → (∃ k : ℕ, clmul (2 * m) k = sigma m) → IsSquare m → Even m

/-- Non-squares: a non-square `m` with `sigma m` a carryless multiple of `2 m` is even. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → (∃ k : ℕ, clmul (2 * m) k = sigma m) → ¬ IsSquare m → Even m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a325638.main := by
  intro h1 h2 m hm hk
  by_cases hsq : IsSquare m
  · exact h1 m hm hk hsq
  · exact h2 m hm hk hsq

end OMA.R_oeis_a325638_R1
