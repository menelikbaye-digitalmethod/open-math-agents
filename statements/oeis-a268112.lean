import Mathlib

/-!
# A268112: Numbers k for which the numerator of the k-th harmonic number H_k is divisible by the third power of a prime less than k.

Source: https://oeis.org/A268112
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A268112 (Felix Fröhlich, Jan 26 2016), second comment
(Petros Hadjicostas): It is a widely believed conjecture that there is no pair of an integer k and
a prime p for which v_p(H_k) >= 4.

Conventions:
* The sequence has offset 1 (data 848, 9338, 10583, 3546471722268916272, ...).
* H_k = 1 + 1/2 + ... + 1/k is formed in `ℚ` (k >= 1). For a nonzero rational, v_p >= 4 says that
  p^4 divides the numerator of its reduced form (`Rat.num`); H_k > 0 for k >= 1.
-/

namespace OMA.S_oeis_a268112

/-- The k-th harmonic number. -/
def H (k : ℕ) : ℚ := ∑ i ∈ Finset.Icc 1 k, (1 : ℚ) / i

/-- The conjecture recorded in A268112. -/
theorem main : ∀ k p : ℕ, 1 ≤ k → p.Prime → ¬ ((p : ℤ) ^ 4 ∣ (H k).num) := by
  sorry

end OMA.S_oeis_a268112
