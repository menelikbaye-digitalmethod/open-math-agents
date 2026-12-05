import Mathlib

/-!
# A224534: Prime numbers that are the sum of three distinct prime numbers.

Source: https://oeis.org/A224534 (OEIS Foundation, CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

The sequence lists the primes that can be written as a sum of three distinct primes
(19 = 3 + 5 + 11 is the first). The entry records (R. J. Mathar, Apr 19 2013):

  Primes in A124867, and by the comment in A124867 also the set of all primes >=19.

and notes that the question is similar to Goldbach's weak conjecture. What is stated here is that
claim: a prime is a sum of three distinct primes exactly when it is at least 19.

Reading of the source.
* Distinct means pairwise distinct; the three primes are written in increasing order `a < b < c`.
* The statement is an equivalence over primes `p`: the direction from right to left says that
  every prime `p >= 19` is a sum of three distinct primes, and the other direction says that no
  smaller prime is (2, 3, 5, 7, 11, 13 and 17 are not).
-/

namespace OMA.S_oeis_a224534

/-- A prime is a sum of three distinct primes if and only if it is at least 19. -/
theorem main : ∀ p : ℕ, p.Prime →
    (19 ≤ p ↔ ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a < b ∧ b < c ∧ p = a + b + c) := by
  sorry

end OMA.S_oeis_a224534
