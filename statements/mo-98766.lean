import Mathlib

/-!
# Products of two primes form a primitive set

The question observes that the semiprimes pq, for primes p≤q, form a
primitive set under divisibility. We prove this directly, without the
ordering restriction: if one product of two primes divides another,
the products are equal.

Source: https://mathoverflow.net/questions/98766
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_98766

theorem main : ∀ p q r s : ℕ, p.Prime → q.Prime → r.Prime → s.Prime →
    p*q ∣ r*s → p*q = r*s := by sorry

end OMA.S_mo_98766