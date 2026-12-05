import Mathlib

/-!
# A214873: primes p with 2p+1 prime and p+1 highly composite

Source: https://oeis.org/A214873
Credit: @jarrettbranch

A214873 lists the primes `p` such that `2*p + 1` is also prime and `p + 1` is a highly composite
number (definition 1): `3, 5, 11, 23, 179, 239, 359, 719, 5039, ...`. The entry records:
*Conjecture: for n >= 5, GCD(A000032(a(n)), A000225(a(n))) = 2*a(n) + 1.*

Conventions:
* A highly composite number (definition 1, A002182) is a positive integer `m` with more divisors
  than every smaller positive integer: `d(k) < d(m)` for `1 ≤ k < m`.
* A000032 is the Lucas numbers `L(0) = 2, L(1) = 1, L(n+2) = L(n+1) + L(n)`, and A000225 is
  `2^n - 1`.
* The first four terms are `3, 5, 11, 23`, so "`n ≥ 5`" means the terms `p > 23`.
-/

namespace OMA.S_oeis_a214873

/-- The Lucas numbers (A000032). -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

/-- `m` is highly composite: it has more divisors than every smaller positive integer. -/
def IsHighlyComposite (m : ℕ) : Prop :=
  1 ≤ m ∧ ∀ k : ℕ, 1 ≤ k → k < m → (Nat.divisors k).card < (Nat.divisors m).card

/-- The terms of A214873. -/
def terms : Set ℕ := {p | p.Prime ∧ (2 * p + 1).Prime ∧ IsHighlyComposite (p + 1)}

/-- OEIS A214873 conjecture: for every term `p` beyond the fourth (`p > 23`),
`gcd(L(p), 2^p - 1) = 2p + 1`. -/
theorem main : ∀ p ∈ terms, 23 < p → Nat.gcd (lucas p) (2 ^ p - 1) = 2 * p + 1 := by
  sorry

end OMA.S_oeis_a214873
