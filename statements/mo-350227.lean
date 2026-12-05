import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# For a manifold of positive curvature, can we lower bound the distance between unit normals?
Source: https://mathoverflow.net/questions/350227 (CC BY-SA).
Credit: @davidNbreslauer

The question explicitly requests a nonnegative constant. The positive-constant
interpretation has a separate connected planar counterexample.
-/

namespace OMA.S_mo_350227
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A C² hypersurface without boundary is locally a regular zero level. -/
def RegularHypersurface (M : Set E) : Prop :=
  ∀ x ∈ M, ∃ (U : Set E) (f : E → ℝ), IsOpen U ∧ x ∈ U ∧
    ContDiffOn ℝ 2 f U ∧ fderiv ℝ f x ≠ 0 ∧ ∀ z ∈ U, (z ∈ M ↔ f z = 0)

/-- The curve formulation of the curvature bound in the source question. -/
def CurvatureAtLeast (M : Set E) (m : ℝ) : Prop :=
  ∀ (γ : ℝ → E) (I : Set ℝ), IsOpen I → ContDiffOn ℝ 2 γ I →
    Set.MapsTo γ I M → (∀ t ∈ I, ‖deriv γ t‖ = 1) →
    ∀ t ∈ I, m ≤ ‖deriv (deriv γ) t‖

/-- Normality is tested on velocities of differentiable curves in the hypersurface. -/
def UnitNormalAt (M : Set E) (x n : E) : Prop :=
  ‖n‖ = 1 ∧ ∀ (γ : ℝ → E) (I : Set ℝ) (t : ℝ), IsOpen I →
    t ∈ I → Set.MapsTo γ I M → γ t = x → DifferentiableAt ℝ γ t →
    inner ℝ n (deriv γ t) = 0

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (M : Set E) (m : ℝ),
      RegularHypersurface M → 0 ≤ m → CurvatureAtLeast M m →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ M, ∀ y ∈ M, ∀ nx ny,
        UnitNormalAt M x nx → UnitNormalAt M y ny →
        C * m * ‖x - y‖ ≤ ‖nx - ny‖
    := by sorry

end OMA.S_mo_350227
