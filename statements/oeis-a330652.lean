import Mathlib

/-!
# A330652: Decimal expansion of (phi^phi - 1/phi)/2, where phi = (1 + sqrt(5))/2 = A001622.

Source: https://oeis.org/A330652
Entry by Vincenzo Librandi, Dec 29 2019; the conjecture comment is unsigned.

Conjecture (from the entry): "Conjecture: (phi^phi - 1/phi)/2 =
integral_{x=0..oo} exp(-x*(2 + phi)) * (cosh(x) + sqrt(5) * sinh(x))^phi dx."

Formalization notes.
* `Real.goldenRatio` is phi = (1 + sqrt 5)/2. Powers with real exponent phi are `Real.rpow`.
* On x >= 0 the base cosh x + sqrt 5 * sinh x is at least 1, so the real power is the usual one.
* The improper integral from 0 to infinity is the Lebesgue (Bochner) integral over `Set.Ioi 0`;
  the integrand is nonnegative and integrable there, so this is the usual value.
-/

namespace OMA.S_oeis_a330652

open Real

theorem main :
    (goldenRatio ^ goldenRatio - 1 / goldenRatio) / 2 =
      ∫ x in Set.Ioi (0 : ℝ),
        Real.exp (-x * (2 + goldenRatio)) * (Real.cosh x + Real.sqrt 5 * Real.sinh x) ^ goldenRatio := by
  sorry

end OMA.S_oeis_a330652
