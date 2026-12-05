import Mathlib

/-!
# Uniqueness for the nonlinear Fredholm equation

Source: https://mathoverflow.net/questions/207370

The source asks whether solutions of the displayed integral equation are unique under
the stated first derivative sign conditions, without assumptions on the mixed
partial derivative or convexity of the outer function.

Formalization notes

* The common real domain for the arguments of the kernel and the solution is an
  arbitrary interval `I`, represented by a convex subset of the real line.
  The integration limits in the source are unspecified.
* Derivatives are taken within `I`. This gives ordinary derivatives on its
  interior and the appropriate one-sided derivatives at included endpoints.
* Square integrability uses Lebesgue measure on `I × I`. For a solution the
  integrand is required to be integrable at each evaluation point.
* Uniqueness compares the values of the solutions on their domain `I`.
-/

namespace OMA.S_mo_207370

open MeasureTheory Set

def IsSolution (I : Set ℝ) (k : ℝ → ℝ → ℝ) (G F : ℝ → ℝ) : Prop :=
  DifferentiableOn ℝ F I ∧
  (∀ x ∈ I, 0 ≤ derivWithin F I x) ∧
  (∀ x ∈ I, IntegrableOn (fun y => k x y * derivWithin F I y) I) ∧
  ∀ x ∈ I, F x = G (∫ y in I, k x y * derivWithin F I y)

theorem main : ∀ (I : Set ℝ), Convex ℝ I → ∀ (k : ℝ → ℝ → ℝ) (G : ℝ → ℝ),
    (∀ x ∈ I, ∀ y ∈ I, 0 < k x y) →
    MemLp (fun p : ℝ × ℝ => k p.1 p.2) 2
      ((volume.restrict I).prod (volume.restrict I)) →
    (∀ y ∈ I, DifferentiableOn ℝ (fun x => k x y) I ∧
      ∀ x ∈ I, derivWithin (fun z => k z y) I x < 0) →
    (∀ x ∈ I, DifferentiableOn ℝ (k x) I ∧ ∀ y ∈ I, derivWithin (k x) I y < 0) →
    Differentiable ℝ G → Monotone G → MapsTo G univ (Icc 0 1) →
    ∀ (F₁ F₂ : ℝ → ℝ), IsSolution I k G F₁ → IsSolution I k G F₂ → EqOn F₁ F₂ I := by
  sorry

end OMA.S_mo_207370
