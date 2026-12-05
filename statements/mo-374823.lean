import Mathlib

/-!
# Product rule for vector bundle sections

Source: https://mathoverflow.net/questions/374823
Credit: @harryxo

The question asks for the Leibniz rule for a real-valued smooth function `f` times a
local smooth section `s` of a vector bundle. The formula in the Added paragraph puts
both summands in the tangent space at `f y • s y`. The statement is that this
corrected identity holds.

Formalization notes:
* A section is a dependent function, viewed in the total space as
  `x ↦ TotalSpace.mk' F x (s x)`. Smoothness at `y` captures local sections
  because only the germ at `y` enters the derivative.
* The tangent vector `v` represents the velocity of the curve in the question.
  The derivative of `f` applied to `v` is the derivative of the scalar along that curve.
* The vertical lift of `s y` at `f y • s y` is the derivative of the fiber line
  `a ↦ a • s y` at `f y` applied to `1`. The other summand uses the
  tangent map of fiberwise multiplication by the constant `f y`.
  Addition is in the common tangent space at the scaled section value.
-/

open Bundle
open scoped ContDiff Manifold

namespace OMA.S_mo_374823

/-- Fiberwise scalar multiplication on the total space. -/
def scale {B F : Type*} {V : B → Type*} [∀ x, SMul ℝ (V x)]
    (a : ℝ) (p : TotalSpace F V) : TotalSpace F V :=
  ⟨p.proj, a • p.snd⟩

variable {B H E F : Type*}
  [TopologicalSpace H] [TopologicalSpace B] [ChartedSpace H B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (I : ModelWithCorners ℝ E H)
  (V : B → Type*) [∀ x, AddCommMonoid (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]

theorem main : ∀ [IsManifold I ∞ B] [ContMDiffVectorBundle ∞ F V I]
    (f : B → ℝ) (s : ∀ x, V x) (y : B)
    (hf : ContMDiffAt I 𝓘(ℝ) ∞ f y)
    (hs : ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F x (s x)) y)
    (v : TangentSpace I y),
    mfderiv I (I.prod 𝓘(ℝ, F)) (fun x ↦ scale (f x) (TotalSpace.mk' F x (s x))) y v =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (f y) (mfderiv I 𝓘(ℝ) f y v) •
        mfderiv 𝓘(ℝ) (I.prod 𝓘(ℝ, F)) (fun a ↦ scale a (TotalSpace.mk' F y (s y)))
          (f y) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (f y)).symm 1) +
      mfderiv (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) (scale (f y))
        (TotalSpace.mk' F y (s y))
        (mfderiv I (I.prod 𝓘(ℝ, F)) (fun x ↦ TotalSpace.mk' F x (s x)) y v) := by
  sorry

end OMA.S_mo_374823
