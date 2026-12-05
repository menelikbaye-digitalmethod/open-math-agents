import Mathlib

/-!
# The q = 1 specialization of the series
The question asks for a closed form for a series with coefficient
q^(n(n+1)/2) ∏ᵢ₌₁ⁿ(1+qⁱ). At q = 1, the coefficient is 2ⁿ, so for
|2u| < 1 the series is the geometric sum 1/(1-2u).

Source: https://mathoverflow.net/questions/173195
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_173195

theorem main : ∀ u : ℝ, ‖2*u‖ < 1 →
    HasSum (fun n : ℕ => (1:ℝ)^(n*(n+1)/2) *
      (∏ i ∈ Finset.range n, (1+(1:ℝ)^(i+1))) * u^n) (1-2*u)⁻¹ := by sorry

end OMA.S_mo_173195