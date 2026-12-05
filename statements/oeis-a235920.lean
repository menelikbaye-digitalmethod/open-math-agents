import Mathlib

/-!
# A235920: Primes p with prime(p) - p + 1 and (p^2 - 1)/4 - prime(p) both prime.

Source: https://oeis.org/A235920
Credit: @chmillera-hub

The entry records that, by the conjecture in A235919, this sequence should have infinitely many
terms.

Here `prime(p)` is the `p`-th prime with `prime(1) = 2`, which is `Nat.nth Nat.Prime (p - 1)`
because `Nat.nth` counts from zero. For an odd prime `p` the number `p ^ 2 - 1` is divisible
by 4, and for `p = 2` the natural number expression below is `0`, which is not prime, so the
set agrees with the sequence. The first term is `17`, since `prime(17) = 59` and
`59 - 17 + 1 = 43` and `(289 - 1) / 4 - 59 = 13` are both prime.
-/

namespace OMA.S_oeis_a235920

/-- There are infinitely many primes `p` such that `prime(p) - p + 1` and
`(p ^ 2 - 1) / 4 - prime(p)` are both prime, where `prime(p)` is the `p`-th prime. -/
theorem main : {p : ℕ | p.Prime ∧ (Nat.nth Nat.Prime (p - 1) - p + 1).Prime ∧
    ((p ^ 2 - 1) / 4 - Nat.nth Nat.Prime (p - 1)).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a235920
