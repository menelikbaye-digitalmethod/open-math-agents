import Mathlib

/-! Source: https://mathoverflow.net/questions/235381 -/

namespace OMA.S_mo_235381

open MeasureTheory Set
open scoped BoundedContinuousFunction

/-- Normalized smooth test functions for the quadratic form of the Laplacian. -/
def tests (n : ℕ) : Set (EuclideanSpace ℝ (Fin n) → ℝ) :=
  {u | ContDiff ℝ ⊤ u ∧ HasCompactSupport u ∧ (∫ x, u x ^ 2) = 1}

/-- The Rayleigh infimum on the smooth compactly supported form core. -/
noncomputable def ground (n : ℕ) (V : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) : ℝ :=
  sInf ((fun u : EuclideanSpace ℝ (Fin n) → ℝ =>
    (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, V x * u x ^ 2) '' tests n)

/-- The variational ground-state energy of a Schrödinger operator is Lipschitz in its bounded potential under the uniform norm. -/
theorem main : ∀ (n : ℕ), (tests n).Nonempty →
    ∀ V W : EuclideanSpace ℝ (Fin n) →ᵇ ℝ, |ground n V - ground n W| ≤ ‖V - W‖ := by sorry

end OMA.S_mo_235381
