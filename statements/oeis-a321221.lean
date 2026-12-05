import Mathlib

/-!
# A321221: Numbers of the form 6n-2 which are not a sum of two numbers that are the lesser of twin primes.

Source: https://oeis.org/A321221
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A321221 (Marcin Barylski, Oct 31 2018): Conjecture:
This sequence is finite.

Conventions:
* The sequence has offset 1 (data 4, 94, 400, 514, 784, 904, 1114, 1144, 1264, 1354, 3244, 4204,
  ...).
* A lesser of twin primes is a prime a with a + 2 prime. The terms are the numbers m = 6n - 2 (n
  >= 1) that are not a sum a + b of two lessers of twin primes (not necessarily distinct, as in
  the example 6 = 3 + 3); `finite` is `Set.Finite` of the set of all terms.
-/

namespace OMA.S_oeis_a321221

/-- The conjecture recorded in A321221. -/
theorem main : Set.Finite {m : ℕ | (∃ n : ℕ, 1 ≤ n ∧ m = 6 * n - 2) ∧
    ¬ ∃ a b : ℕ, a.Prime ∧ (a + 2).Prime ∧ b.Prime ∧ (b + 2).Prime ∧ m = a + b} := by
  sorry

end OMA.S_oeis_a321221
