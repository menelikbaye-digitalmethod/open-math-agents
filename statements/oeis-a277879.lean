import Mathlib

/-!
# OEIS A277879: Rassias's conjecture (smallest prime r with p = (q + r + 1)/r)

Source: https://oeis.org/A277879
Credit: Sudharsan Rajendiran

A277879(n), for n ≥ 2, is the smallest prime `r` such that `p = (q + r + 1)/r` for some prime
`q > r`, where `p = prime(n)`; the matching `q` is A277878(n). The entry records Rassias's
conjecture: such primes `q` and `r` exist for every `p = prime(n)` with `n ≥ 2`, i.e. for every odd
prime `p`, so that A277879(n) is well defined for all `n ≥ 2`.

Conventions: `prime(n)` is `Nat.nth Nat.Prime (n - 1)` (so `prime(1) = 2`), and the condition
`p = (q + r + 1)/r` is written without division as `p * r = q + r + 1`.
-/

namespace OMA.S_oeis_a277879

/-- `prime(n)` with the OEIS convention `prime(1) = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- The defining condition of A277878/A277879: `r` and `q` are primes, `q > r`, and
`p = (q + r + 1)/r`. -/
def Rep (p r q : ℕ) : Prop := r.Prime ∧ q.Prime ∧ r < q ∧ p * r = q + r + 1

/-- Rassias's conjecture: for every `n ≥ 2` there are primes `r < q` with
`prime(n) = (q + r + 1)/r`, so that A277879(n) and A277878(n) exist. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∃ r q : ℕ, Rep (prime n) r q := by
  sorry

end OMA.S_oeis_a277879
