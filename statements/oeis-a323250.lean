import Mathlib

/-!
# A323250: Sequence lists numbers k > 1 such that k^3 == d(k) (mod sigma(k)), where d = A000005 and sigma = A000203.

Source: https://oeis.org/A323250
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A323250 (Paolo P. Lava, Jan 08 2019), Jinyuan Wang, Feb
03 2019: Conjecture: All terms are even.

Conventions:
* The sequence has offset 1 (data 2, 110, 152, 506, 830, 882, 8138, 13826, 15878, 19514, 37634,
  93242, ...).
* d(k) is the number of divisors and sigma(k) the sum of the divisors of k; the congruence is the
  Mathlib `Nat.ModEq`.
-/

namespace OMA.S_oeis_a323250

/-- The conjecture recorded in A323250. -/
theorem main : ∀ k : ℕ, 1 < k → k ^ 3 ≡ k.divisors.card [MOD ∑ d ∈ k.divisors, d] → Even k := by
  sorry

end OMA.S_oeis_a323250
