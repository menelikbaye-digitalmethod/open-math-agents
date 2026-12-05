import Mathlib

/-!
# Local positivity of Heun solutions at the origin

Source: https://mathoverflow.net/questions/331531
Credit: @harryxo

The question asks about the real part of the regular Heun solution with value one at
the origin, and about the nonsmooth solution, when the exponents at zero are zero
and one minus gamma with gamma greater than one.

Formalization notes:
* The differential equation is the canonical Heun equation in DLMF 31.2.1,
  with epsilon determined by the Fuchs relation. It is imposed on a punctured
  neighborhood away from the other finite singularities.
* The regular branch is analytic at zero and normalized there. Positive real
  part on a disk gives a zero-free neighborhood as well.
* For the nonsmooth branch the statement asks whether the same local positivity
  is guaranteed across the allowed parameters. A sign-changing simple pole
  is a counterexample, with its leading coefficient normalized to one.
-/

namespace OMA.S_mo_331531

open Filter Topology

/-- The canonical Heun equation holds near the origin off its singular points. -/
def SolvesHeunNearZero (a q α β δ : ℂ) (γ : ℝ) (y : ℂ → ℂ) : Prop :=
  a ≠ 0 ∧ a ≠ 1 ∧ 1 < γ ∧
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ < r → z ≠ 0 → z ≠ 1 → z ≠ a →
      DifferentiableAt ℂ y z ∧ DifferentiableAt ℂ (deriv y) z ∧
      deriv (deriv y) z +
        ((γ : ℂ) / z + δ / (z - 1) +
          (α + β + 1 - (γ : ℂ) - δ) / (z - a)) * deriv y z +
        (α * β * z - q) / (z * (z - 1) * (z - a)) * y z = 0

theorem main :
    (∀ (a q α β δ : ℂ) (γ : ℝ) (y : ℂ → ℂ),
      SolvesHeunNearZero a q α β δ γ y → AnalyticAt ℂ y 0 → y 0 = 1 →
      ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ < r → 0 < (y z).re) ∧
    (∃ (a q α β δ : ℂ) (y : ℂ → ℂ),
      SolvesHeunNearZero a q α β δ 2 y ∧
      Tendsto (fun z : ℂ => z * y z) (𝓝[≠] 0) (𝓝 1) ∧
      ∀ r : ℝ, 0 < r →
        (∃ z : ℂ, 0 < ‖z‖ ∧ ‖z‖ < r ∧ 0 < (y z).re) ∧
        (∃ z : ℂ, 0 < ‖z‖ ∧ ‖z‖ < r ∧ (y z).re < 0)) := by
  sorry

end OMA.S_mo_331531
