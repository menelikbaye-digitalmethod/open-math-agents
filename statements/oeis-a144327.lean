import Mathlib

/-!
# A144327: Prime numbers p such that p - 1 is the fourth a-figurate number and nineteenth b-figurate number for some a and b

Source: https://oeis.org/A144327

An `s`-figurate (polygonal, `s`-gonal) number of index `n` (for `s ≥ 3`) is
`P(s, n) = n * ((s - 2) * n - (s - 4)) / 2 = n + (s - 2) * (n * (n - 1) / 2)`.
For `n = 4` this is `6 * a - 8` and for `n = 19` this is `171 * b - 323`, so a prime `p`
belongs to A144327 iff `p - 1` is simultaneously the 4th `a`-figurate number and the 19th
`b`-figurate number for some `a, b ≥ 3` (equivalently `p ≡ 191 (mod 342)`).

The OEIS entry comments:
*Sequence of primes sufficient to determine the conjecture of A144326. Presumed to include many
terms that cannot be Mersenne prime exponents, noting A096676: either infinitely many, or all.*

Since A144327 is infinite (by Dirichlet's theorem on primes in arithmetic progressions, as
`gcd 342 191 = 1`), the assertion that either infinitely many or all terms of A144327 fail to be
Mersenne prime exponents is equivalent to the assertion that infinitely many primes `p` in A144327
have `2 ^ p - 1` not prime.
-/

namespace OMA.S_oeis_a144327

/-- The `n`-th `s`-figurate (`s`-gonal) number, for `s ≥ 3`. -/
def figurate (s n : ℕ) : ℕ :=
  n + (s - 2) * (n * (n - 1) / 2)

/-- Membership in OEIS A144327: `p` is prime and `p - 1` is both the 4th `a`-figurate number
and the 19th `b`-figurate number for some `a, b ≥ 3`. -/
def IsA144327 (p : ℕ) : Prop :=
  p.Prime ∧ (∃ a : ℕ, 3 ≤ a ∧ p - 1 = figurate a 4) ∧ (∃ b : ℕ, 3 ≤ b ∧ p - 1 = figurate b 19)

/-- Conjecture of OEIS A144327: infinitely many terms of A144327 are not Mersenne prime
exponents (equivalently, either infinitely many or all terms fail to have `2 ^ p - 1` prime). -/
theorem main : {p : ℕ | IsA144327 p ∧ ¬ Nat.Prime (2 ^ p - 1)}.Infinite := by
  sorry

end OMA.S_oeis_a144327
