import Mathlib

/-!
# A394227: Positive integers whose decimal digits are 2, 3, or 6, and that are divisible by the product of their digits.

Source: https://oeis.org/A394227
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A394227 (Giedrius Alkauskas, Mar 13 2026): Conjecture:
The sequence is infinite.

Conventions:
* The sequence has offset 1 (data 2, 3, 6, 36, 2232, 22223232, 63623232, 3222623232, 22662623232,
  223326222336, 32633262623232, 232233233262336, ...).
* The decimal digits are `Nat.digits 10 n`; their product is `(Nat.digits 10 n).prod`.
* `This sequence has infinitely many terms` is rendered as `Set.Infinite` of the set of all
  natural numbers with the defining property of the OEIS name (predicate `T`).
-/

namespace OMA.S_oeis_a394227

/-- n is a term of A394227. -/
def T (n : ℕ) : Prop :=
  0 < n ∧ (∀ d ∈ Nat.digits 10 n, d = 2 ∨ d = 3 ∨ d = 6) ∧ (Nat.digits 10 n).prod ∣ n

/-- The conjecture recorded in A394227. -/
theorem main : Set.Infinite {n : ℕ | T n} := by
  sorry

end OMA.S_oeis_a394227
