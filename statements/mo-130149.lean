import Mathlib
/-! # Algebraic conditions of separability
https://mathoverflow.net/questions/130149

A sufficient condition is positive clearance in a seminorm, without a topology prescribed on the space. For a translate `a + P` of a positive cone in Lᵖ (p ≥ 1), monotonicity gives clearance `‖a‖` when `a ≥ 0` is nonzero.
-/
namespace OMA.S_mo_130149
theorem main : ∀ {X : Type*} [AddCommGroup X] [Module ℝ X] (Y : Set X),
    Convex ℝ Y → Y.Nonempty → ∀ (q : Seminorm ℝ X) (r : ℝ),
    0 < r → (∀ y ∈ Y, r ≤ q y) →
    ∃ f : X →ₗ[ℝ] ℝ, f ≠ 0 ∧ ∀ y ∈ Y, 0 ≤ f y := by sorry
end OMA.S_mo_130149
