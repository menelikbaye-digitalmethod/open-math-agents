import Mathlib

/-! # Two-point boundary problem for Jacobi fields on the Grassmann manifold
https://mathoverflow.net/questions/494953

In moving adapted frames along a fixed Grassmann geodesic, the tangent space
of the Grassmannian is a finite-dimensional space of matrices.  The supplied
initial-value propagator models the Jacobi equation: its value at time `t` is
linear in the initial value and initial covariant derivative.  The hypothesis
`nonconj` is precisely absence of a nonzero Jacobi field vanishing at both
endpoints.  The conclusion gives the unique missing initial derivative and
its determinant/adjugate formula.
-/
namespace OMA.S_mo_494953
abbrev Coord (k q : ℕ) := Fin q × Fin k
abbrev Vec (k q : ℕ) := Coord k q → ℝ

theorem main : ∀ (k q : ℕ), [NeZero k] → [NeZero q] →
    ∀ (F : ℝ → (Vec k q × Vec k q) →ₗ[ℝ] Vec k q),
    (∀ u w, F 0 (u,w) = u) →
    (∀ w, F 1 (0,w) = 0 → w = 0) →
    ∀ u v : Vec k q,
    let B : Vec k q →ₗ[ℝ] Vec k q := (F 1).comp (LinearMap.inr ℝ _ _)
    let M := LinearMap.toMatrix' B
    let w := (M.det)⁻¹ • M.adjugate.mulVec (v - F 1 (u,0))
    M.det ≠ 0 ∧ F 0 (u,w) = u ∧ F 1 (u,w) = v ∧
      ∀ a b, F 0 (a,b) = u → F 1 (a,b) = v → a = u ∧ b = w := by sorry
end OMA.S_mo_494953
