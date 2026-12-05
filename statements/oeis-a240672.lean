import Mathlib

/-!
# OEIS A240672: leading evil exponents in (2n)!

Source: https://oeis.org/A240672
Credit: @max-otc

Claim: the sequence a(n) is unbounded, where a(n) is the number of leading primes 2, 3, 5, ... (consecutive from 2) whose exponent in the prime factorization of (2n)! is an evil number (even number of 1s in binary).
Conventions: offset 1, n ≥ 1. a(n) is the least index i (0-based over primes) where the exponent of the i-th prime in (2n)! is odious. This index exists since the exponent of a prime in (n, 2n] is 1.
Not stated here: the remark that the conjecture does not follow from Chen's theorem.
-/

namespace OMA.S_oeis_a240672

/-- A natural number is evil if its binary expansion has an even number of 1s. -/
def IsEvil (e : ℕ) : Prop := Even ((Nat.digits 2 e).sum)

/-- `a n` is the number of first primes (starting from 2) whose exponent in `(2n)!` is evil. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {i : ℕ | ¬ IsEvil ((Nat.factorization (Nat.factorial (2 * n))) (Nat.nth Nat.Prime i))}

theorem main : ∀ B : ℕ, ∃ n : ℕ, 1 ≤ n ∧ B < a n := by
  sorry

end OMA.S_oeis_a240672
