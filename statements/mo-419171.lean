import Mathlib

/-! Source: https://mathoverflow.net/questions/419171 -/

namespace OMA.S_mo_419171

/-- Refined Slater duality with one strict convex inequality and a weak
affine inequality. A finite lower bound on the equality-constrained primal
problem has a Lagrangian certificate at the same value. This applies in
arbitrary real vector spaces, hence in infinite-dimensional Banach spaces. -/
theorem main :
    ∀ (X : Type) [AddCommGroup X] [Module ℝ X] (f g : X → ℝ)
      (a b : X →ₗ[ℝ] ℝ) (c d p : ℝ),
      ConvexOn ℝ Set.univ f → ConvexOn ℝ Set.univ g →
      (∃ x, g x < 0 ∧ a x + c ≤ 0 ∧ b x + d = 0) →
      (∀ x, g x ≤ 0 → a x + c ≤ 0 → b x + d = 0 → p ≤ f x) →
      ∃ l m v : ℝ, 0 ≤ l ∧ 0 ≤ m ∧
        ∀ x, p ≤ f x + l * g x + m * (a x + c) + v * (b x + d) := by sorry

end OMA.S_mo_419171
