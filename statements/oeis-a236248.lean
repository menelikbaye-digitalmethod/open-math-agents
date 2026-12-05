import Mathlib

/-!
# A236248: Numbers m with C(2*m, m) - prime(m) prime, where C(2*m, m) = (2*m)!/(m!)^2.

Source: https://oeis.org/A236248
Credit: @chmillera-hub

The entry records that, according to the conjecture in A236256, this sequence should have
infinitely many terms.

Here `C(2*m, m)` is the central binomial coefficient `Nat.centralBinom m` and `prime(m)` is the
`m`-th prime with `prime(1) = 2`, which is `Nat.nth Nat.Prime (m - 1)` because `Nat.nth` counts
from zero. The first terms are `2` (since `6 - 3 = 3`) and `5` (since `252 - 11 = 241`).
-/

namespace OMA.S_oeis_a236248

/-- There are infinitely many positive integers `m` such that `C(2 * m, m) - prime(m)` is
prime, where `prime(m)` is the `m`-th prime. -/
theorem main : {m : ℕ | 0 < m ∧
    (Nat.centralBinom m - Nat.nth Nat.Prime (m - 1)).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a236248
