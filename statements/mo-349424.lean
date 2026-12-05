import Mathlib

/-!
# Failure of a uniform converse to Gallagher's inequality

Source: https://mathoverflow.net/questions/349424
Credit: @marcusbuffett

No constant uniformly bounds the mean square of the normalized short
sums by the integral of the squared exponential sum over the short arc.
This already fails for finite-support sequences as the radius of the
arc tends to zero. The short interval in the question has length
`1 / (2 * δ)`.
-/

namespace OMA.S_mo_349424

open scoped BigOperators

noncomputable def arcMean (N : ℕ) (a : Fin N → ℂ) (δ : ℝ) : ℝ :=
  ∫ θ in -δ..δ, ‖∑ n : Fin N, a n *
    Complex.exp (Complex.I * ↑(2 * Real.pi * (n.val : ℝ) * θ))‖ ^ 2

noncomputable def shortMean (N : ℕ) (a : Fin N → ℂ) (δ : ℝ) : ℝ :=
  ∫ x : ℝ, ‖(δ : ℂ) * ∑ n : Fin N,
    if x ≤ (n.val : ℝ) ∧ (n.val : ℝ) ≤ x + (2 * δ)⁻¹ then a n else 0‖ ^ 2

theorem main :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (a : Fin N → ℂ) (δ : ℝ), 0 < δ →
      shortMean N a δ ≤ C * arcMean N a δ := by
  sorry

end OMA.S_mo_349424
