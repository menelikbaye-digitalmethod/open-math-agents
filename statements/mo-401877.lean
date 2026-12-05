import Mathlib

/-! # Classifying singularities of the Ricci flow
Source: https://mathoverflow.net/questions/401877

Scalar formulation for the homothetic Einstein solution: `R x t` is the Riemann tensor norm, which scales inversely with the metric factor. Boundedness of initial curvature (automatic on compact manifolds) is kept explicit.
-/
namespace OMA.S_mo_401877

def TypeIII {X : Type*} (R : X → ℝ → ℝ) : Prop :=
  ∃ K : ℝ, ∀ x t, 0 ≤ t → t * R x t ≤ K

def TypeIIb {X : Type*} (R : X → ℝ → ℝ) : Prop :=
  ∀ K : ℝ, ∃ x t, 0 ≤ t ∧ K < t * R x t

theorem main : ∀ {X : Type*} (R : X → ℝ → ℝ) (a : ℝ),
    (∀ x, 0 ≤ R x 0) →
    (∀ x t, 0 ≤ t → R x t = R x 0 / (1 - 2 * a * t)) →
    (a < 0 → (TypeIII R ↔ ∃ C, ∀ x, R x 0 ≤ C)) ∧
    (a = 0 → (TypeIIb R ↔ ∃ x, 0 < R x 0)) := by sorry

end OMA.S_mo_401877
