import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Comparison principle for Elliptic PDE with exponential nonlinearity

Source: https://mathoverflow.net/questions/442265/comparison-principle-for-elliptic-pde-with-exponential-nonlinearity
(posed by "A random mathematician", 7 March 2023; CC BY-SA 4.0).
Credit: @dzako

Question: Suppose `φ` is a radial (and radially decreasing) solution of
  `Δφ + exp(φ) = 0` on `r ∈ (0, R)` (with `R > 0`),
and `ψ` is a decreasing radial function satisfying
  `∫_{∂B(0, r)} |∇ψ| ds ≤ ∫_{B(0, r)} exp(ψ) dx` for all `r ∈ (0, R)`.
Suppose `ψ(R) = φ(R)`. Is it true that `φ(r) ≥ ψ(r)` for all `r ∈ (0, R)`, or
  `∫_{B(0, R)} exp(φ) dx ≥ ∫_{B(0, R)} exp(ψ) dx`?

Conventions:
* We work in Euclidean space `ℝ^n` (`EuclideanSpace ℝ (Fin n)`) for `n ≥ 2`.
* Radial functions are written `φ(x) = φ_rad ‖x‖`, `ψ(x) = ψ_rad ‖x‖`, with `φ` of class `C^2` on
  `B(0, R)` and continuous on `closedBall 0 R`, and `ψ` of class `C^1` on `B(0, R)` and continuous
  on `closedBall 0 R`.
* `Δφ(x)` is the Euclidean Laplacian `∑ i, ∂_i^2 φ(x)` via `fderiv`, and `|∇ψ(x)|` is the Euclidean
  norm `‖fderiv ℝ ψ x‖`.
* The surface integral `∫_{∂B(0, r)} f ds` is defined via Mathlib's spherical measure
  `volume.toSphere` scaled by `r ^ (n - 1)`.
* `main` states the affirmative answer to the disjunction ("either `φ ≥ ψ` on `(0, R)`, or
  `∫_{B(0, R)} exp(φ) dx ≥ ∫_{B(0, R)} exp(ψ) dx`").
-/

namespace OMA.S_mo_442265

open MeasureTheory

/-- The Euclidean Laplacian `Δu(x) = ∑ i, ∂_i^2 u(x)` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def laplacian {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n,
    fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single i (1 : ℝ))) x
      (EuclideanSpace.single i (1 : ℝ))

/-- The surface integral `∫_{∂B(0, r)} f ds` over the sphere of radius `r > 0` in `ℝ^n`,
expressed via Mathlib's unit-sphere surface measure `volume.toSphere`. -/
noncomputable def sphereIntegral {n : ℕ} (r : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  r ^ (n - 1) *
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      f (r • (u : EuclideanSpace ℝ (Fin n))) ∂(volume.toSphere)

/-- Comparison principle for radial decreasing solutions of `Δφ + e^φ = 0` against radial
decreasing functions satisfying `∫_{∂B(0, r)} |∇ψ| ds ≤ ∫_{B(0, r)} e^ψ dx` with `ψ(R) = φ(R)`. -/
theorem main :
    ∀ (n : ℕ), 2 ≤ n →
    ∀ (R : ℝ), 0 < R →
    ∀ (φ_rad ψ_rad : ℝ → ℝ),
      let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => φ_rad ‖x‖
      let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ψ_rad ‖x‖
      ContDiffOn ℝ 2 φ (Metric.ball 0 R) →
      ContinuousOn φ (Metric.closedBall 0 R) →
      AntitoneOn φ_rad (Set.Icc 0 R) →
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, laplacian φ x + Real.exp (φ x) = 0) →
      ContDiffOn ℝ 1 ψ (Metric.ball 0 R) →
      ContinuousOn ψ (Metric.closedBall 0 R) →
      AntitoneOn ψ_rad (Set.Icc 0 R) →
      (∀ r ∈ Set.Ioo 0 R,
        sphereIntegral r (fun x => ‖fderiv ℝ ψ x‖) ≤
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, Real.exp (ψ x)) →
      ψ_rad R = φ_rad R →
      (∀ r ∈ Set.Ioo 0 R, ψ_rad r ≤ φ_rad r) ∨
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, Real.exp (ψ x) ≤
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, Real.exp (φ x)) := by
  sorry

end OMA.S_mo_442265
