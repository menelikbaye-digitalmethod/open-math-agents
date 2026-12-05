import Mathlib

namespace OMA.S_mo_326146

/-- The ten degree-two monomials in four homogeneous coordinates. -/
def monomials (x : Fin 4 → ℂ) : Fin 10 → ℂ :=
  ![x 0 ^ 2, x 0 * x 1, x 0 * x 2, x 0 * x 3, x 1 ^ 2,
    x 1 * x 2, x 1 * x 3, x 2 ^ 2, x 2 * x 3, x 3 ^ 2]

/-- https://mathoverflow.net/questions/326146
Any fewer than ten points in four homogeneous coordinates lie on a nonzero
quadratic expression: there is a nonzero coefficient vector for the ten
quadratic monomials whose evaluation at every point is zero. This gives a
necessary cardinality condition, not the requested hyperplane bound.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (n : ℕ) (p : Fin n → Fin 4 → ℂ), n < 10 →
    ∃ c : Fin 10 → ℂ, c ≠ 0 ∧ ∀ i, ∑ j, c j * monomials (p i) j = 0 := by
  sorry

end OMA.S_mo_326146