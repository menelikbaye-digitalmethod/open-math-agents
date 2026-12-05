import Mathlib

/-!
# OEIS A336701: k with oddpart(1 + oddpart(sigma(k))) = oddpart(1 + k)

Source: https://oeis.org/A336701
Credit: Sudharsan Rajendiran

A336701 lists the numbers `k` for which `A000265(1 + A000265(sigma(k)))` is equal to
`A000265(1 + k)`, where A000265 is the odd part of a number and `sigma` is the sum of divisors.
Antti Karttunen conjectures (Aug 2020) that there are no even terms. We state: every `k ≥ 1` with
this property is odd.

Conventions: `oddPart n = n / 2 ^ (n.factorization 2)` (the largest odd divisor of `n` for `n ≥ 1`);
`sigma k = ∑ d ∈ Nat.divisors k, d`.
-/

namespace OMA.S_oeis_a336701

/-- A000265: the odd part of `n`. -/
def oddPart (n : ℕ) : ℕ := n / 2 ^ (n.factorization 2)

/-- The sum of divisors of `k`. -/
def sigma (k : ℕ) : ℕ := ∑ d ∈ Nat.divisors k, d

theorem main : ∀ k : ℕ, 0 < k → oddPart (1 + oddPart (sigma k)) = oddPart (1 + k) → Odd k := by
  sorry

end OMA.S_oeis_a336701
