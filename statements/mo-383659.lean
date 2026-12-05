import Mathlib

/-!
# Interior tangent balls at the reciprocal of maximum boundary curvature

Source: https://mathoverflow.net/questions/383659
Credit: @brennanmceachran
-/

namespace OMA.S_mo_383659

open scoped ContDiff

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A smooth local defining function, negative on the domain side.
Its nonzero differential points outward after metric duality. -/
def DefinesAt {d : ℕ} (D : Set (Space d)) (x : Space d) (f : Space d → ℝ) : Prop :=
  f x = 0 ∧ fderiv ℝ f x ≠ 0 ∧
    ∃ U : Set (Space d), IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ f U ∧
      ∀ y ∈ U, y ∈ D ↔ f y < 0

/-- Normal curvature in a unit tangent direction is the Hessian of a regular
defining function on that direction divided by the norm of its differential. -/
def NormalCurvatures {d : ℕ} (D : Set (Space d)) : Set ℝ :=
  {k | ∃ (x : Space d) (f : Space d → ℝ) (v : Space d),
    x ∈ frontier D ∧ DefinesAt D x f ∧ ‖v‖ = 1 ∧ fderiv ℝ f x v = 0 ∧
    k = (fderiv ℝ (fderiv ℝ f) x v) v / ‖fderiv ℝ f x‖}

/-- In dimension two the maximum is the maximum curvature of the boundary
curve. In higher dimensions it is the greatest principal curvature over
the boundary. The open ball lies in the domain and touches at the given point. -/
theorem main :
    ∀ (d : ℕ), 2 ≤ d → ∀ (D : Set (Space d)), IsOpen D → Convex ℝ D →
      (∀ x ∈ frontier D, ∃ f, DefinesAt D x f) →
      ∀ κ : ℝ, 0 < κ → IsGreatest (NormalCurvatures D) κ →
        ∀ x ∈ frontier D, ∃ c : Space d, dist x c = 1 / κ ∧ Metric.ball c (1 / κ) ⊆ D := by
  sorry

end OMA.S_mo_383659
