import Mathlib

/-!
# A280801: Least k > 0 such that (2*n)^k is in A002202, or 0 if no such k exists.

Source: https://oeis.org/A280801
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A280801 (Altug Alkan, Jan 08 2017), Altug Alkan, Jan 11
2017: Conjecture: a(n) > 0 for all values of n.

Conventions:
* The sequence has offset 1 (data 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, ...).
* A002202 is the set of values of the Euler totient function `Nat.totient`. a(n) > 0 says that
  some k > 0 exists such that (2*n)^k is a totient value; the statement is for all n >= 1.
-/

namespace OMA.S_oeis_a280801

/-- The conjecture recorded in A280801. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k m : ℕ, 0 < k ∧ Nat.totient m = (2 * n) ^ k := by
  sorry

end OMA.S_oeis_a280801
