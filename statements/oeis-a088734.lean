import Mathlib

/-!
# A088734: First primes in p^p - 2m where p is prime and m = 1,2..

Source: https://oeis.org/A088734
Author of the entry: Cino Hilliard, Nov 23 2003.

Conjecture (from the entry): "Conjecture: 2,3,5,7,11,13,17,19 are the only 1 and 2 digit
primes in the sequence."

Formalization notes.
* For m = 1, 2, 3, ... the term belonging to m is the first prime in the list p^p - 2m,
  where p runs through the primes in increasing order (this is what the PARI program does:
  for each even number 2m it runs through the primes x and prints the first x^x - 2m that
  is prime). Only positive values count as primes (PARI's isprime is false on negative
  numbers, and the data never shows a negative term), so we require 2m < p^p and use
  natural number subtraction there, which is then exact.
* Since it is not known that a term exists for every m, the sequence is described by the
  predicate `IsTerm y`: y is the term belonging to some m >= 1. The data begins
  2, 23, 3119, 19, 17, 302875106592241, 13, 11, ... (m = 1, 2, 3, ...).
* "1 and 2 digit" means y < 100. The conjecture says every term below 100 lies in
  {2, 3, 5, 7, 11, 13, 17, 19}.
-/

namespace OMA.S_oeis_a088734

/-- `IsTerm y`: for some m >= 1, y is the first prime among p^p - 2m, p prime. -/
def IsTerm (y : ℕ) : Prop :=
  ∃ m p : ℕ, 1 ≤ m ∧ p.Prime ∧ 2 * m < p ^ p ∧ y = p ^ p - 2 * m ∧ y.Prime ∧
    ∀ q : ℕ, q < p → q.Prime → 2 * m < q ^ q → ¬ (q ^ q - 2 * m).Prime

theorem main : ∀ y : ℕ, IsTerm y → y < 100 →
    y ∈ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a088734
