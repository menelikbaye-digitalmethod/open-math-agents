import Mathlib

/-!
# OEIS A180247: prime Brier numbers

Source: https://oeis.org/A180247
Credit: Sudharsan Rajendiran

A180247 lists the prime Brier numbers: primes `p` such that for all `k ≥ 1` the numbers
`p * 2^k + 1` and `p * 2^k - 1` are composite. Arkadiusz Wesolowski noted (January 2011) that there
are none below `10^10` and conjectured (February 2016) that every such number has more than 11
digits. We state this conjecture: every prime Brier number is at least `10^11`.

Conventions: composite is stated as not prime (for `p ≥ 2` and `k ≥ 1` both numbers exceed 1);
`p * 2^k - 1` is natural-number subtraction, which is exact here since `p * 2^k ≥ 1`.
-/

namespace OMA.S_oeis_a180247

/-- `p` is a prime Brier number. -/
def IsPrimeBrier (p : ℕ) : Prop :=
  p.Prime ∧ ∀ k : ℕ, 1 ≤ k → ¬ (p * 2 ^ k + 1).Prime ∧ ¬ (p * 2 ^ k - 1).Prime

theorem main : ∀ p : ℕ, IsPrimeBrier p → 10 ^ 11 ≤ p := by
  sorry

end OMA.S_oeis_a180247
