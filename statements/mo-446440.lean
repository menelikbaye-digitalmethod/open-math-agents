import Mathlib

/-! Finding weak form of nonlinear differential equation for FEM simulation.
Source: https://mathoverflow.net/questions/446440 -/
namespace OMA.S_mo_446440
open Real

theorem main : ∀ (a b ep el k1 k3 E : ℝ) (u : ℝ → ℝ), a < b →
    ContDiff ℝ 2 u →
    (∀ x ∈ Set.Ioo a b, (ep - el) * E^2 * sin (u x) * cos (u x) +
      (k3 - k1) * sin (u x) * cos (u x) * (deriv u x)^2 +
      (k1 * (cos (u x))^2 + k3 * (sin (u x))^2) * deriv (deriv u) x = 0) →
    ∀ v : ℝ → ℝ, ContDiff ℝ 1 v →
    (∫ x in a..b, (k1 * (cos (u x))^2 + k3 * (sin (u x))^2) * deriv u x * deriv v x +
      ((k3-k1) * sin (u x) * cos (u x) * (deriv u x)^2 -
      (ep-el) * E^2 * sin (u x) * cos (u x)) * v x) =
      (k1 * (cos (u b))^2 + k3 * (sin (u b))^2) * deriv u b * v b -
      (k1 * (cos (u a))^2 + k3 * (sin (u a))^2) * deriv u a * v a := by sorry

end OMA.S_mo_446440
