import Mathlib

/-!
# A235592: numbers `k` such that `k*(k+1) - prime(k)` is prime

Source: https://oeis.org/A235592
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A235592 lists the numbers `k` such that `k*(k+1) - prime(k)` is prime:
2, 3, 4, 5, 6, 8, 9, 11, 14, 15, 18, 19, 20, 21, 26, 27, 29, ... (It is known that
`prime(k) <= k*(k+1)` for every positive integer `k`.)

Conjecture (Zhi-Wei Sun, OEIS comment): this sequence contains infinitely many primes.

Formalization notes:
* `prime(k)` is `Nat.nth Nat.Prime (k - 1)`.
* The statement: infinitely many primes `k` have `k*(k+1) - prime(k)` prime. (The weaker
  claim that the sequence itself is infinite follows.)
-/

namespace OMA.S_oeis_a235592

/-- Infinitely many primes `k` are such that `k (k+1) - prime(k)` is prime. -/
theorem main :
    {k : ℕ | k.Prime ∧ (k * (k + 1) - Nat.nth Nat.Prime (k - 1)).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a235592
