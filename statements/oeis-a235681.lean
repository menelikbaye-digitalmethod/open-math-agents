import Mathlib

/-!
# A235681: Primes p with prime(p) - p + 1 and p*(p+1) - prime(p) both prime.

Source: https://oeis.org/A235681
Credit: @chmillera-hub

The entry records that, by the conjecture in A235682, this sequence should have infinitely many
terms.

Here `prime(p)` is the `p`-th prime with `prime(1) = 2`, which is `Nat.nth Nat.Prime (p - 1)`
because `Nat.nth` counts from zero. The first term is `2`, since `prime(2) = 3` and
`3 - 2 + 1 = 2` and `2 * 3 - 3 = 3` are both prime.
-/

namespace OMA.S_oeis_a235681

/-- There are infinitely many primes `p` such that `prime(p) - p + 1` and
`p * (p + 1) - prime(p)` are both prime, where `prime(p)` is the `p`-th prime. -/
theorem main : {p : ℕ | p.Prime ∧ (Nat.nth Nat.Prime (p - 1) - p + 1).Prime ∧
    (p * (p + 1) - Nat.nth Nat.Prime (p - 1)).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a235681
