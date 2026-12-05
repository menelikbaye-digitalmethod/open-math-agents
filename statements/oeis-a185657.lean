import Mathlib

/-!
# A185657: every term is congruent to 1 or 41 modulo 43

Source: https://oeis.org/A185657
Credit: @ivillar

Status: known result (Robert Israel, Jul 09 2017), as stated in the entry.

A185657 (offset 1, Michel Lagneau, Feb 08 2011): numbers n such that (n^2 + n + 41) / 43 is prime;
data 41, 44, 84, 87, 127, 130, 170, 173, 213, 216, ...

Comment of the entry (Robert Israel, Jul 09 2017): All terms == 1 or 41 (mod 43). Bunyakovsky's
conjecture implies there are infinitely many terms in both these classes.

Formalization notes:
* As in the programs of the entry (PrimeQ[(n^2+n+41)/43], isprime((n^2+n+41)/43)), a positive
  integer n is a term when the quotient (n^2 + n + 41)/43 is an integer and that integer is prime:
  `IsTerm n` says 43 divides n^2 + n + 41 and (n^2 + n + 41)/43 (exact natural division) is prime.
* `main` is the first sentence of the comment, the stated result: every term n satisfies
  n == 1 (mod 43) or n == 41 (mod 43). The second sentence is conditional on Bunyakovsky's
  conjecture, an open problem, and is not part of `main`.
-/

namespace OMA.S_oeis_a185657

/-- n is a term of A185657: (n^2 + n + 41)/43 is an integer and is prime. -/
def IsTerm (n : ℕ) : Prop :=
  0 < n ∧ 43 ∣ n ^ 2 + n + 41 ∧ ((n ^ 2 + n + 41) / 43).Prime

/-- Robert Israel's remark: all terms are congruent to 1 or 41 modulo 43. -/
theorem main : ∀ n : ℕ, IsTerm n → n % 43 = 1 ∨ n % 43 = 41 := by
  sorry

end OMA.S_oeis_a185657
