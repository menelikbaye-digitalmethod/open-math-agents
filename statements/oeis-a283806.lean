import Mathlib

/-!
# OEIS A283806: odd numbers uniquely decomposable as a prime plus a power of two

Source: https://oeis.org/A283806
Credit: Sudharsan Rajendiran

A283806 lists the odd numbers which are uniquely decomposable into the sum of a prime and a power
of two. The entry conjectures that none of these numbers is in A101036, the Riesel numbers that
have a covering set (odd `n` such that `n 2^k - 1` is composite for all `k > 0`, with a finite set
of primes covering all `k`).

Conventions: powers of two include `2^0 = 1` (as in the entry's program and example); since the
prime is determined by the exponent, unique decomposability of `n` means there is exactly one `j`
with `2^j < n` and `n - 2^j` prime. A Riesel number with a covering set is an odd `n` such that
`n 2^k - 1` is not prime for every `k ≥ 1`, and there is a finite set `S` of primes such that every
`n 2^k - 1` (`k ≥ 1`) is divisible by some member of `S`.
-/

namespace OMA.S_oeis_a283806

/-- Membership in A283806: `n` is odd and is the sum of a prime and a power of two in exactly one
way. -/
def InA283806 (n : ℕ) : Prop :=
  Odd n ∧ ∃! j : ℕ, 2 ^ j < n ∧ Nat.Prime (n - 2 ^ j)

/-- Membership in A101036: `n` is a Riesel number that has a covering set. -/
def InA101036 (n : ℕ) : Prop :=
  Odd n ∧ (∀ k : ℕ, 1 ≤ k → ¬ Nat.Prime (n * 2 ^ k - 1)) ∧
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧ ∀ k : ℕ, 1 ≤ k → ∃ p ∈ S, p ∣ n * 2 ^ k - 1

theorem main : ∀ n : ℕ, InA283806 n → ¬ InA101036 n := by
  sorry

end OMA.S_oeis_a283806
