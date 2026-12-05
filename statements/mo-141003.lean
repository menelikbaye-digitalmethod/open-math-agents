import Mathlib

/-!
# square-tiled surfaces and the Euler phi function

Source: https://mathoverflow.net/questions/141003
Credit: @bry789123-star

While quoting the Eskin-Masur-Schmoll counting formulas, the post uses the identity
`∑_{r ∣ d} μ(r) / r^2 = ∏_{p ∣ d} (1 - 1/p^2)` (for the positive integer `d`, the number of
squares; `p` runs over the primes dividing `d`, `μ` is the Möbius function). That identity
is stated here. The post's question (an alternative derivation of the counting formulas for
square-tiled surfaces) is not what is stated here.
-/

namespace OMA.S_mo_141003

theorem main : ∀ d : ℕ, 0 < d →
    ∑ r ∈ d.divisors, (ArithmeticFunction.moebius r : ℚ) / (r : ℚ) ^ 2 =
      ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℚ) ^ 2) := by
  sorry

end OMA.S_mo_141003
