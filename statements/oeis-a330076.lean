import Mathlib

/-!
# A330076: Numbers k such that H(k) > d(k), where H(k) = Sum_{1 <= i < j <= d(k)} 1/(d_j - d_i) is sum over ordered pairs of divisors of k, and d(k) is the number of divisors of k.

Source: https://oeis.org/A330076
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A330076 (Amiram Eldar, Nov 30 2019): Erdős and Nicolas
conjectured that this sequence is finite with only 14 terms.

Conventions:
* The sequence has offset 1 (data 12, 24, 60, 120, 180, 240, 360, 420, 720, 840, 1260, 1680, ...).
* H(k) is the sum of 1/(b - a) over all pairs a < b of divisors of k, a rational number (helper
  `H`); d(k) is the number of divisors of k.
* Since 14 terms are known (the data of the entry), `finite with only 14 terms` is rendered as:
  the set of all terms is exactly the set of these 14 numbers.
-/

namespace OMA.S_oeis_a330076

/-- H(k): the sum of 1/(b - a) over all pairs a < b of divisors of k. -/
def H (k : ℕ) : ℚ :=
  ∑ p ∈ (k.divisors ×ˢ k.divisors).filter (fun p => p.1 < p.2), 1 / ((p.2 : ℚ) - (p.1 : ℚ))

/-- The conjecture recorded in A330076. -/
theorem main : {k : ℕ | 0 < k ∧ H k > ((k.divisors.card : ℕ) : ℚ)} =
    ({12, 24, 60, 120, 180, 240, 360, 420, 720, 840, 1260, 1680, 2520, 5040} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a330076
