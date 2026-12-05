import Mathlib

/-!
# A124589: Primes p such that q - p <= 4, where q is the next prime after p

Source: https://oeis.org/A124589

Conjectured to be infinite (follows from the twin prime or cousin prime conjecture).
-/

namespace OMA.S_oeis_a124589

theorem main :
    {k : ℕ | Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k ≤ 4}.Infinite := by
  sorry

end OMA.S_oeis_a124589
