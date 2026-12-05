import Mathlib

/-!
# A392498: sparse numbers

Source: https://oeis.org/A392498
Credit: @jarrettbranch

A392498 lists the numbers `k > 1` with smallest prime divisor `p` such that the sum of the divisors
`d` in the range `1 < d < k/p` is less than `k/p`: `4, 6, 8, 9, 10, 14, 15, ...` (the "sparse"
numbers). The entry records: *Conjecture: All perfect numbers are sparse. This conjecture is
consistent with all known data (A000396).*

Conventions:
* `p = Nat.minFac k`, so `k / p` is exact. The divisors are summed over `Nat.divisors k`.
* Perfect is Mathlib's `Nat.Perfect` (the proper divisors sum to `k`, and `k > 0`).
* The data contain no primes: for a prime `k`, `k / p = 1` and the condition would hold
  vacuously, but the sequence starts `4, 6, 8, 9, 10, 14, ...`. So the definition requires `k`
  composite. This matches the data, and it does not affect the conjecture, since perfect numbers
  are composite.
-/

namespace OMA.S_oeis_a392498

/-- `k` is sparse: `k > 1` is composite and, with `p` the smallest prime divisor of `k`, the divisors `d` of `k`
with `1 < d < k/p` sum to less than `k/p`. -/
def IsSparse (k : ℕ) : Prop :=
  1 < k ∧ ¬ k.Prime ∧ ∑ d ∈ (Nat.divisors k).filter (fun d => 1 < d ∧ d < k / k.minFac), d < k / k.minFac

/-- OEIS A392498 conjecture: every perfect number is sparse. -/
theorem main : ∀ k : ℕ, Nat.Perfect k → IsSparse k := by
  sorry

end OMA.S_oeis_a392498
