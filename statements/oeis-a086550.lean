import Mathlib

/-!
# A086550: Smallest k such that tau(k) - tau(k-1) = n, where tau(k) = number of divisors of k, or 0 if no such number exists.

Source: https://oeis.org/A086550
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A086550 (Amarnath Murthy, Aug 28 2003): Conjecture: No
term is zero.

Conventions:
* The sequence has offset 0 (data 3, 2, 6, 50, 12, 36, 24, 400, 48, 1850, 60, 144, ...).
* tau(k) is the number of divisors of k. No term is zero when for every n >= 0 (the offset) some k
  >= 2 with tau(k) - tau(k-1) = n exists; the equation is written tau(k) = tau(k-1) + n.
-/

namespace OMA.S_oeis_a086550

/-- The conjecture recorded in A086550. -/
theorem main : ∀ n : ℕ, ∃ k : ℕ, 2 ≤ k ∧ k.divisors.card = (k - 1).divisors.card + n := by
  sorry

end OMA.S_oeis_a086550
