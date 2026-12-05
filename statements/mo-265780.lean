import Mathlib

/-!
# The one-term dot-product representation count

The question observes that r₁(n), the number of positive integer pairs
(a,b) with ab = n, is the divisor-counting function. For n > 0 the
factor-pair finset is Nat.divisorsAntidiagonal n, and the theorem verifies
that its cardinality is the cardinality of Nat.divisors n.

Source: https://mathoverflow.net/questions/265780
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_265780

theorem main : ∀ n : ℕ, 0 < n →
    n.divisorsAntidiagonal.card = n.divisors.card := by sorry

end OMA.S_mo_265780