import Mathlib

/-!
# A236193: Primes p with prime(p)^2 + (2*p)^2 and p^2 + (2*prime(p))^2 both prime.

Source: https://oeis.org/A236193
Credit: @chmillera-hub

The entry records that, by part (i) of the conjecture in A236192, this sequence should have
infinitely many terms.

Here `prime(p)` is the `p`-th prime with `prime(1) = 2`, which is `Nat.nth Nat.Prime (p - 1)`
because `Nat.nth` counts from zero. The first term is `3`, since `prime(3) = 5`,
`5 ^ 2 + 6 ^ 2 = 61` and `3 ^ 2 + 10 ^ 2 = 109` are both prime.
-/

namespace OMA.S_oeis_a236193

/-- There are infinitely many primes `p` such that `prime(p) ^ 2 + (2 * p) ^ 2` and
`p ^ 2 + (2 * prime(p)) ^ 2` are both prime, where `prime(p)` is the `p`-th prime. -/
theorem main : {p : ℕ | p.Prime ∧
    ((Nat.nth Nat.Prime (p - 1)) ^ 2 + (2 * p) ^ 2).Prime ∧
    (p ^ 2 + (2 * Nat.nth Nat.Prime (p - 1)) ^ 2).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a236193
