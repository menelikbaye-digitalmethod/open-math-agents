import Mathlib

/-!
# A179113: Infinitely many primes that never divide `2^a + 2^b + 1`

Source: https://oeis.org/A179113

The sequence lists the odd primes `p` that never divide
`2 ^ a + 2 ^ b + 1`, where `a` and `b` range over the natural numbers. Mariusz Skałba
conjectured that the sequence is infinite.

## Formalization choices

* Natural-number exponents are nonnegative; this matches the OEIS program, which starts with
  `2^0`.
* Divisibility is stated for every ordered pair of exponents, allowing equal exponents.
-/

namespace OMA.S_oeis_a179113

/-- A prime is a term of A179113 if no two powers of two, plus one, are divisible by it. -/
def IsTerm (p : ℕ) : Prop :=
  p.Prime ∧ Odd p ∧ ∀ a b : ℕ, ¬ p ∣ 2 ^ a + 2 ^ b + 1

/-- The conjecture recorded in A179113. -/
theorem main : Set.Infinite {p : ℕ | IsTerm p} := by
  sorry

end OMA.S_oeis_a179113
