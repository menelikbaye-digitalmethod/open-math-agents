import Mathlib

/-!
# Elliptic regularity in L¹
Source: https://mathoverflow.net/questions/106407

The unrestricted Neumann existence assertion is false: the Neumann Laplacian
requires the right-hand side to have integral zero.
-/
namespace OMA.S_mo_106407
open MeasureTheory Set
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def disk : Set Plane := Metric.ball 0 1

/-- Integrable representatives `u` and `g` of a Sobolev function and its
weak gradient. The interior tests identify each distributional derivative. -/
def SobolevPair (u : Plane → ℝ) (g : Plane → Plane) : Prop :=
  IntegrableOn u disk volume ∧ IntegrableOn g disk volume ∧
    ∀ (i : Fin 2) (φ : Plane → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ disk →
      (∫ x in disk, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) =
        -(∫ x in disk, (g x) i * φ x)

/-- The weak Neumann equation permits smooth tests not vanishing on the boundary. -/
def NeumannEq (g : Plane → Plane) (f : Plane → ℝ) : Prop :=
  ∀ (φ : Plane → ℝ), ContDiff ℝ 1 φ →
    (∫ x in disk, (fderiv ℝ φ x) (g x)) = ∫ x in disk, f x * φ x

theorem main : ∀ f : Plane → ℝ, IntegrableOn f disk volume →
    ∃ (u : Plane → ℝ) (g : Plane → Plane), SobolevPair u g ∧ NeumannEq g f := by sorry
end OMA.S_mo_106407
