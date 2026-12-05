import Mathlib

/-!
# OEIS A263810: numbers k with k = tau(k) * phi(k-2) + 1

Source: https://oeis.org/A263810
Credit: Sudharsan Rajendiran

A263810 lists the numbers `k` such that `k = tau(k) * phi(k-2) + 1`: 3, 4, 5, 17, 257, 65537,
83623937. The entry conjectures that the primes from this sequence are in A254576, the primes `p`
such that `phi(p-2)` divides `p-1`. We state this conjecture.

Conventions: `tau(k)` is `(Nat.divisors k).card`, `phi` is
`Nat.totient`, and `k - 2` is natural-number subtraction (all relevant `k` satisfy `k ≥ 3`).
-/

namespace OMA.S_oeis_a263810

theorem main :
    ∀ p : ℕ, p.Prime → p = (Nat.divisors p).card * Nat.totient (p - 2) + 1 →
      Nat.totient (p - 2) ∣ p - 1 := by
  sorry

end OMA.S_oeis_a263810
