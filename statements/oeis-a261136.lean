import Mathlib

/-!
# A261136: Primes p such that prime(p)-p+1 = prime(q) for some prime q.

Source: https://oeis.org/A261136
Credit: @chmillera-hub

The entry records that the conjecture in A260753 implies that this sequence has infinitely many
terms. The statement below is that infinitude.

Here `prime(n)` is the `n`-th prime with `prime(1) = 2`, which is `Nat.nth Nat.Prime (n - 1)`
because `Nat.nth` counts from zero. The first term is `3`, since
`prime(3) - 3 + 1 = 5 - 3 + 1 = 3 = prime(2)` and `2` is prime.
-/

namespace OMA.S_oeis_a261136

/-- There are infinitely many primes `p` such that `prime(p) - p + 1 = prime(q)` for some
prime `q`, where `prime(n)` is the `n`-th prime. -/
theorem main : {p : ℕ | p.Prime ∧ ∃ q : ℕ, q.Prime ∧
    Nat.nth Nat.Prime (p - 1) - p + 1 = Nat.nth Nat.Prime (q - 1)}.Infinite := by
  sorry

end OMA.S_oeis_a261136
