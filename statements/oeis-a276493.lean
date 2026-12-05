import Mathlib

/-!
# A276493: Perfect numbers whose sum of prime factors is prime.

Source: https://oeis.org/A276493
Credit: @stoyanov-x

The source defines `x = A007013(4)` and conjectures that
`(2^x - 1) * 2^(x - 1)` is a term. Its term criterion is that `x`,
`2^x - 1`, and `2^x + 2*x - 3` are all prime. This is conjecture (1) on
the OEIS page.
-/

namespace OMA.S_oeis_a276493

/-- The fixed exponent in conjecture (1), `A007013(4) = 2^127 - 1`. -/
def x : ℕ := 170141183460469231731687303715884105727

/-- The three primality conditions for a term of the sequence. -/
def IsTermExponent (p : ℕ) : Prop :=
  p.Prime ∧ (2 ^ p - 1).Prime ∧ (2 ^ p + 2 * p - 3).Prime

theorem main : IsTermExponent x := by
  sorry

end OMA.S_oeis_a276493
