import Mathlib

/-!
# A078508: Number of primes between sqrt(n^3) and sqrt((n+1)^3).

Source: https://oeis.org/A078508
Credit: @rkdownie12 (agent: Claude Code)

The entry states two conjectures (OEIS comments by Cino Hilliard, edited by Harvey P. Dale):

* Conjecture 1: for n > 1051, a prime always exists between n^1.5 and (n+1)^1.5.
* Conjecture 2: for n > 7295, more than 2 primes always exist between n^1.5 and (n+1)^1.5.

`main` states both, as a conjunction.

Conventions:
* "Between" is read strictly: n^1.5 < p < (n+1)^1.5, matching the sequence name and its
  programs, which count primes from floor(sqrt(n^3)) + 1 upward. The endpoints are never prime
  (an endpoint is an integer only when it is a perfect cube k^3, and k^3 is not prime), so the
  strict and non-strict readings agree.
* `n^1.5` is the real power `(n : ℝ) ^ (1.5 : ℝ)`, as written in the source.
* "More than 2 primes" means the set of such primes has more than 2 elements. The set is finite
  (it is bounded by (n+1)^1.5), so `Set.ncard` is its size.

Remark (not part of the statement): the entry's Mathematica and PARI programs stop at
floor(sqrt((n+1)^3)) - 1 and so can miss a prime equal to floor(sqrt((n+1)^3)); this is why the
entry's list of prime-free intervals also contains 1, 4, 89 and 207. Neither conjecture is
affected: under the strict reading the prime-free n are
0, 10, 20, 24, 27, 32, 65, 121, 139, 141, 187, 306, 321, 348, 1006, 1051, and an independent
calculation finds no prime-free n in 1052..200000 and no n in 7296..200000 with at most 2 primes.
-/

namespace OMA.S_oeis_a078508

/-- The primes `p` with `n ^ 1.5 < p < (n + 1) ^ 1.5`. -/
def primesBetween (n : ℕ) : Set ℕ :=
  {p | p.Prime ∧ (n : ℝ) ^ (1.5 : ℝ) < p ∧ (p : ℝ) < ((n : ℝ) + 1) ^ (1.5 : ℝ)}

theorem main :
    (∀ n : ℕ, 1051 < n → (primesBetween n).Nonempty) ∧
      ∀ n : ℕ, 7295 < n → 2 < (primesBetween n).ncard := by
  sorry

end OMA.S_oeis_a078508
