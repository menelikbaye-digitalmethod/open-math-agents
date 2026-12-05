import Mathlib

/-!
# OEIS A168545: infinitely many primes p with p followed by 29 a perfect square

Source: https://oeis.org/A168545 (OEIS Foundation, CC BY-SA 4.0).

Entry: primes p such that the concatenation of p and 29 is a square number (offset 1, data
5, 7, 53, 59, 151, 313, 1069, ...; for example 529 = 23^2 gives a(1) = 5).

Conjecture (from the entry): the sequence is infinite.

Formalization notes:
* Appending the two digits 29 to p gives the number 100 * p + 29.
-/

namespace OMA.S_oeis_a168545

/-- There are infinitely many primes p such that 100 * p + 29 is a perfect square. -/
theorem main : {p : ℕ | p.Prime ∧ IsSquare (100 * p + 29)}.Infinite := by
  sorry

end OMA.S_oeis_a168545
