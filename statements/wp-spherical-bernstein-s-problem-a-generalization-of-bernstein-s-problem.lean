import Mathlib

namespace OMA.S_wp_spherical_bernstein_s_problem_a_generalization_of_bernstein_s_problem

open Metric Set
open scoped BigOperators ContDiff RealInnerProductSpace

noncomputable section

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def unitSphere (n : ℕ) : Set (Space n) :=
  sphere 0 1

/-- Ambient acceleration of the image of a round-sphere geodesic with
initial point x and velocity v. -/
def imageAcceleration {n : ℕ} (F : Space n → Space (n + 1))
    (x v : Space n) : Space (n + 1) :=
  fderiv ℝ (fun y : Space n => fderiv ℝ F y v) x v -
    (‖v‖ ^ 2) • fderiv ℝ F x x

/-- The pullback of the target metric supplies an orthonormal tangent basis.
Its acceleration trace has zero component in the normal inside the target sphere. -/
def HasZeroMeanCurvature {n : ℕ} (F : Space n → Space (n + 1)) : Prop :=
  ∀ x ∈ unitSphere n, ∃ b : Fin (n - 1) → Space n,
    (∀ i, ⟪x, b i⟫ = 0) ∧
    Orthonormal ℝ (fun i => fderiv ℝ F x (b i)) ∧
    (∀ v : Space n, ⟪x, v⟫ = 0 →
      ∃ a : Fin (n - 1) → ℝ, v = ∑ i, a i • b i) ∧
    ∀ w : Space (n + 1), ⟪F x, w⟫ = 0 →
      (∀ i, ⟪fderiv ℝ F x (b i), w⟫ = 0) →
      ∑ i, ⟪imageAcceleration F x (b i), w⟫ = 0

def IsEquator {n : ℕ} (S : Set (Space (n + 1))) : Prop :=
  ∃ w : Space (n + 1), w ≠ 0 ∧
    S = {y | y ∈ unitSphere (n + 1) ∧ ⟪y, w⟫ = 0}

/-- Tomter's negative answer to the spherical Bernstein problem in every
even ambient sphere dimension at least four. -/
theorem main : ∀ n : ℕ, 4 ≤ n → Even n →
    ∃ F : Space n → Space (n + 1), ContDiff ℝ ∞ F ∧
      MapsTo F (unitSphere n) (unitSphere (n + 1)) ∧ InjOn F (unitSphere n) ∧
      HasZeroMeanCurvature F ∧ ¬IsEquator (F '' unitSphere n) := by
  sorry

end

end OMA.S_wp_spherical_bernstein_s_problem_a_generalization_of_bernstein_s_problem
