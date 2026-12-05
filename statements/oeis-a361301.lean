import Mathlib

/-!
# OEIS A361301: Odd numbers as a prime plus a primitive practical number

Source: https://oeis.org/A361301
Credit: Sudharsan Rajendiran

A361301(n) (offset 1) is, for the odd number `2n + 1`, the least primitive practical number `r`
such that `2n + 1 = r + p` with `p` prime. The OEIS entry conjectures that every odd number,
beginning with 3, is the sum of a prime number and a primitive practical number (a tighter form of
a conjecture of Hal M. Switkay, see A005153). Equivalently, A361301(n) is well defined for every
`n >= 1`. We state this existence claim directly.

Conventions: a practical number is a positive integer `N` such that every `k` with `1 <= k <= N`
is a sum of distinct divisors of `N`. Following A267124, a primitive practical number is a
practical number `N` such that for every prime `p` with `p^2` dividing `N`, the quotient `N / p` is
not practical (for squarefree `N` this condition is vacuous). In particular `1` is primitive
practical, matching A361301(1) = 1 (3 = 1 + 2).
-/

namespace OMA.S_oeis_a361301

/-- `N` is a practical number: `N > 0` and every `k` with `1 <= k <= N` is a sum of distinct
divisors of `N`. -/
def IsPractical (N : ℕ) : Prop :=
  0 < N ∧ ∀ k : ℕ, 1 ≤ k → k ≤ N → ∃ s ⊆ N.divisors, ∑ d ∈ s, d = k

/-- `N` is a primitive practical number (A267124): `N` is practical and, for every prime `p`
whose square divides `N`, `N / p` is not practical. -/
def IsPrimitivePractical (N : ℕ) : Prop :=
  IsPractical N ∧ ∀ p : ℕ, p.Prime → p ^ 2 ∣ N → ¬ IsPractical (N / p)

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ r p : ℕ, IsPrimitivePractical r ∧ p.Prime ∧ 2 * n + 1 = r + p := by
  sorry

end OMA.S_oeis_a361301
