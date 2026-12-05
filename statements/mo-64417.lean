import Mathlib

/-! Source: https://mathoverflow.net/questions/64417 -/

namespace OMA.S_mo_64417

open scoped InnerProductSpace

abbrev Space (n : ℕ) := EuclideanSpace ℂ (Fin n)

def numericalRange {n : ℕ} (A : Space n →L[ℂ] Space n) : Set ℂ :=
  {z | ∃ x : Space n, ‖x‖ = 1 ∧ ⟪x, A x⟫_ℂ = z}

-- The operator norm on Euclidean space is the largest singular value.

/-- The distance from an eigenvalue to the numerical-range boundary is bounded by the largest singular value minus the modulus of the eigenvalue. -/
theorem main : ∀ (n : ℕ) (A : Space n →L[ℂ] Space n) (eigenvalue : ℂ),
    (∃ x : Space n, x ≠ 0 ∧ A x = eigenvalue • x) →
    Metric.infDist eigenvalue (frontier (numericalRange A)) ≤ ‖A‖ - ‖eigenvalue‖ := by sorry

end OMA.S_mo_64417
