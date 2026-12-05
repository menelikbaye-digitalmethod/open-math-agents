import Mathlib

namespace OMA.S_mo_441973

/-- The fibre at zero of the Legendre family in MathOverflow 441973 has a singular
point at the origin in its real model: its defining equation vanishes there and both coordinate
partial derivatives vanish. Its quadratic tangent term is `x² + y²`. This does
not formalize étale cohomology or tangential basepoints.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main :
    (0 : ℝ)^2 - (0 : ℝ)^2 * (0 - 1) = 0 ∧
    HasDerivAt (fun x : ℝ => (0 : ℝ)^2 - x^2 * (x - 1)) 0 0 ∧
    HasDerivAt (fun y : ℝ => y^2 - (0 : ℝ)^2 * (0 - 1)) 0 0 ∧
    ∀ x y : ℝ, y^2 - x^2 * (x - 1) = x^2 + y^2 - x^3 := by
  sorry

end OMA.S_mo_441973