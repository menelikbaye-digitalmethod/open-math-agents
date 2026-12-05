import Mathlib

open MeasureTheory
open scoped BigOperators

namespace OMA.S_mo_387310

/-- The positive fractional Laplacian integral with the singularity at
the evaluation point deleted. The same normalization is used on each side. -/
noncomputable def fractionalLaplacian
    {d : ℕ} (s c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y in {x}ᶜ, (f x - f y) * (c / ‖x - y‖ ^ ((d : ℝ) + 2 * s))

/-- Nonlocal Bochner identity with the gradient term displayed explicitly.
When the fractional Laplacian commutes with differentiation, that term
vanishes for s-harmonic functions. -/
theorem main : ∀ {d : ℕ} (s c : ℝ), 0 < s ∧ s < 1 → 0 < c →
    ∀
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)),
    let g (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :=
      fderiv ℝ u y (EuclideanSpace.single i 1)
    let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict {x}ᶜ
    let K (y : EuclideanSpace ℝ (Fin d)) := c / ‖x - y‖ ^ ((d : ℝ) + 2 * s)
    (∀ i, Integrable (fun y => (g x i - g y i) * K y) μ) →
    (∀ i, Integrable (fun y => (g x i - g y i)^2 * K y) μ) →
    -fractionalLaplacian s c (fun y => ∑ i, (g y i)^2) x / 2 =
      -(∑ i, g x i * fractionalLaplacian s c (fun y => g y i) x) +
      (∫ y, (∑ i, (g x i - g y i)^2) * K y ∂μ) / 2 := by
  sorry

end OMA.S_mo_387310
