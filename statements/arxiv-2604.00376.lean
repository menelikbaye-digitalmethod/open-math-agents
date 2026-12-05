import Mathlib

/-!
# The integral condition for radial quadrature surfaces can hold without a radial solution

Source: https://arxiv.org/html/2604.00376v3#S4.Thmtheorem1
Credit: @harryxo

Theorem 4.1 considers the three-dimensional unit ball, with unit source density
inside and zero source density outside. For boundary data `a / ρ ^ 10` with
`0 < a < 1 / 3`, the source integral exceeds the integral of the boundary data
on the unit sphere, but no concentric ball of radius `ρ > 1` solves the problem.
A disproof would give an admissible `a` for which this integral comparison
fails or for which a radial solution exists at a radius greater than one.

Formalization notes
* The source integral is the Lebesgue volume of the unit ball. The integral of
  the constant datum on the unit sphere is its area `4 * Real.pi` times `a`.
* The radial profile is a function of the radius. Its flux is `r ^ 2` times
  its radial derivative, with the left derivative used at the outer boundary.
  The radial Poisson equation specifies the derivative of the flux on each
  side of radius one. Flux continuity imposes matching at radius one, and the
  zero flux at the origin excludes an additional point source there.
* The boundary conditions impose zero profile value and the prescribed
  magnitude of the radial derivative at the outer radius.
-/

namespace OMA.S_arxiv_2604_00376

/-- The radial Poisson equation and its two outer boundary conditions. -/
def IsRadialSolution (a radius : ℝ) (profile : ℝ → ℝ) : Prop :=
  ∃ flux : ℝ → ℝ,
    ContinuousOn profile (Set.Icc 0 radius) ∧
    ContinuousOn flux (Set.Icc 0 radius) ∧ flux 0 = 0 ∧
    (∀ r ∈ Set.Ioc 0 radius,
      HasDerivWithinAt profile (flux r / r ^ 2) (Set.Icc 0 radius) r) ∧
    (∀ r ∈ Set.Ioo 0 1, HasDerivAt flux (-(r ^ 2)) r) ∧
    (∀ r ∈ Set.Ioo 1 radius, HasDerivAt flux 0 r) ∧
    profile radius = 0 ∧ |flux radius / radius ^ 2| = a / radius ^ 10

theorem main :
    ∀ a : ℝ, 0 < a → a < 1 / 3 →
      4 * Real.pi * a <
        (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal ∧
      ∀ radius : ℝ, 1 < radius → ¬ ∃ profile, IsRadialSolution a radius profile := by
  sorry

end OMA.S_arxiv_2604_00376
