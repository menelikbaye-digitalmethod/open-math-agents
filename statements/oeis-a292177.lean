import Mathlib

/-!
# Vanishing of A292177 at odd-prime indices

Source: https://oeis.org/A292177.

In the defining Laurent series, the terms independent of the perturbation
cancel, by the bilateral series identity in the source. Terms quadratic
or higher in the perturbation have degree growing with its shift K, so
only the linear terms contribute to any fixed coefficient in the limit.
For a positive summation index d the linear term is
d^2(d+1)/6 times x^(2d) times (1 - x^d)^(d-1).
For index -d it is (-1)^d d^2(d-1)/6 times x^(d(d-1))
times (1 - x^d)^(-d-1). Extracting the coefficient at n gives the two
summands over the positive divisors d of n below.
The published b-file differs by one at n = 978. Expanding the displayed
series directly at K = 978 gives 20814905148170, as does this formula.
-/

namespace OMA.S_oeis_a292177

def positiveCoefficient (d q : ℕ) : ℚ :=
  if 2 ≤ q then
    (-1 : ℚ) ^ (q - 2) * (d : ℚ)^2 * (d + 1 : ℕ) * ((d - 1).choose (q - 2) : ℕ)
  else 0

def negativeCoefficient (d q : ℕ) : ℚ :=
  if d - 1 ≤ q then
    (-1 : ℚ) ^ d * (d : ℚ)^2 * (d - 1 : ℕ) * ((q + 1).choose d : ℕ)
  else 0

def coefficient (n : ℕ) : ℚ :=
  (∑ d ∈ n.divisors, (positiveCoefficient d (n / d) + negativeCoefficient d (n / d))) / 6

theorem main : ∀ p : ℕ, p.Prime → Odd p → coefficient p = 0 := by
  sorry

end OMA.S_oeis_a292177
