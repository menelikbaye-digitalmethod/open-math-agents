import Mathlib

/-!
# A negative periodic eigenvalue for a constant potential

For the periodic Sturm–Liouville problem in the question, a constant positive
potential f(x)=c has the negative eigenvalue λ=-c, with nonzero eigenfunction
u(x)=1. We verify the differential equation and both periodic boundary
conditions. Simplicity is not asserted here.

Source: https://mathoverflow.net/questions/376076
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_376076

theorem main : ∀ c : ℝ, 0 < c → ∃ l : ℝ, l < 0 ∧ ∃ u du : ℝ → ℝ,
    u 0 = 1 ∧ (∀ x, HasDerivAt u (du x) x ∧ HasDerivAt du (-l * u x - c * u x) x) ∧
    u 0 = u (2 * Real.pi) ∧ du 0 = du (2 * Real.pi) := by sorry

end OMA.S_mo_376076