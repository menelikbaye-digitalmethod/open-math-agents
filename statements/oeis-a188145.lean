import Mathlib

/-!
# A188145: Solutions of the equation n" - n' - n = 0, where n' and n" are the first and second arithmetic derivatives (see A003415).

Source: https://oeis.org/A188145
Credit: @rantech-za

Conjecture (comment in A188145): the solutions of the similar equation `n'' - n' + n = 0`,
namely 30, 858, 1722, ..., are apparently the Giuga numbers whose arithmetic derivative is a
prime number. (The comment notes that the equation reads `n' = n + n''`, and that when
`n'' = 1` this is the conjecture in A007850.)

Conventions:
* The arithmetic derivative (A003415): `0' = 1' = 0`, `p' = 1` for primes, `(ab)' = a'b + ab'`;
  for `n = ∏ pᵢ^{eᵢ}` it equals `∑ eᵢ n / pᵢ`.
* A Giuga number (A007850) is a composite `n` such that `p ∣ n/p - 1` for every prime
  divisor `p` of `n`.
* The equation `n'' - n' + n = 0` is written over `ℕ` without subtraction as `n'' + n = n'`.
* `n = 0` is excluded: it solves the equation trivially (`0' = 0`) and is not listed.
* "The solutions are apparently the Giuga numbers whose derivative is prime" is read as a
  characterization of the solution set: for every positive `n`, `n` solves the equation iff
  `n` is a Giuga number and `n'` is prime.

Check: a Python search over `1 ≤ n < 2·10^6` finds exactly the solutions 30, 858, 1722, each a
Giuga number with prime derivative (31, 859, 1723); the next Giuga number 66198 has derivative
66199 = 7 · 9457, which is not prime, and it is not a solution.
-/

namespace OMA.S_oeis_a188145

/-- The arithmetic derivative `n'` (A003415), with `0' = 1' = 0`. -/
def arithDeriv (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, n.factorization p * (n / p)

/-- Giuga numbers (A007850). -/
def IsGiuga (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ ∀ p ∈ n.primeFactors, p ∣ n / p - 1

theorem main : ∀ n : ℕ, 0 < n →
    (arithDeriv (arithDeriv n) + n = arithDeriv n ↔ IsGiuga n ∧ (arithDeriv n).Prime) := by
  sorry

end OMA.S_oeis_a188145
