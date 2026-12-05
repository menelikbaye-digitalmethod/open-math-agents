import Mathlib

/-!
# π(x) - Li(x) versus θ(x) - x

Source: https://mathoverflow.net/questions/338593
Credit: @MBMMurad

With π(x) the number of primes p ≤ x, θ(x) = ∑_{p ≤ x} log p and Li the logarithmic integral, the
question asks: is it true that π(x) - Li(x) = θ(x) - x + O(x^{1/2} log² x)? (Or is this equivalent to
the Riemann Hypothesis?) We state the first question, in the positive form. A comment notes that
RH implies it and argues heuristically that it should be equivalent to RH.

Conventions: Li(x) = ∫₂ˣ dt / log t; the other normalization of the logarithmic integral differs by
a constant, which the error term absorbs. θ is Mathlib's `Chebyshev.theta`, and π(x) is
`Nat.primeCounting ⌊x⌋₊`. The O-bound is for all sufficiently large real x.
-/

namespace OMA.S_mo_338593

/-- The logarithmic integral `Li x = ∫₂ˣ dt / log t`. -/
noncomputable def Li (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t

/-- π(x) - Li(x) - (θ(x) - x) = O(√x log² x). -/
theorem main : ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    |((Nat.primeCounting ⌊x⌋₊ : ℝ) - Li x) - (Chebyshev.theta x - x)| ≤
      C * Real.sqrt x * Real.log x ^ 2 := by
  sorry

end OMA.S_mo_338593
