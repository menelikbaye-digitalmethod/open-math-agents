import Mathlib

/-!
# OEIS A269666: prime sums of five Mersenne primes

Source: https://oeis.org/A269666 (OEIS Foundation, CC BY-SA 4.0).

Entry: Prime sums of five Mersenne primes, i.e. primes of the form
A000668(i_1) + ... + A000668(i_5) with i_1 <= i_2 <= ... <= i_5 (so repeated
summands are allowed: a(1) = 3 + 3 + 3 + 3 + 7 = 19).

Conjecture (in the entry): the sequence is finite.

Formalization notes:
* A Mersenne prime (A000668) is a prime of the form 2^k - 1.
* The five summands form a list of length 5 (repetitions allowed; the order
  does not matter for the sum).
-/

namespace OMA.S_oeis_a269666

/-- m is a Mersenne prime (A000668): m is prime and m = 2^k - 1 for some k. -/
def IsMersennePrime (m : ℕ) : Prop := m.Prime ∧ ∃ k : ℕ, m = 2 ^ k - 1

/-- Only finitely many primes are sums of five Mersenne primes. -/
theorem main :
    {q : ℕ | q.Prime ∧ ∃ l : List ℕ, l.length = 5 ∧ (∀ m ∈ l, IsMersennePrime m) ∧ l.sum = q}.Finite := by
  sorry

end OMA.S_oeis_a269666
