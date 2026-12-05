import Mathlib

/-!
# A236119: Primes p with prime(p) - p - 1 and prime(p) - p + 1 both prime.

Source: https://oeis.org/A236119
Credit: @chmillera-hub

The entry records that, by the conjecture in A236097, this sequence should have infinitely many
terms.

Here `prime(p)` is the `p`-th prime with `prime(1) = 2`, which is `Nat.nth Nat.Prime (p - 1)`
because `Nat.nth` counts from zero. The first term is `5`, since `prime(5) = 11` and
`11 - 5 - 1 = 5` and `11 - 5 + 1 = 7` are both prime.
-/

namespace OMA.S_oeis_a236119

/-- There are infinitely many primes `p` such that `prime(p) - p - 1` and `prime(p) - p + 1`
are both prime, where `prime(p)` is the `p`-th prime. -/
theorem main : {p : ℕ | p.Prime ∧ (Nat.nth Nat.Prime (p - 1) - p - 1).Prime ∧
    (Nat.nth Nat.Prime (p - 1) - p + 1).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a236119
