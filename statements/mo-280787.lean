import Mathlib

/-!
# Torque term coming from added mass effects

Source: https://mathoverflow.net/questions/280787

Hold the inertial translational velocity fixed, with components `u,v` in the
current principal added-mass axes. `E θ` is the translational added kinetic
energy after rotating the body axes through `θ`. Its orientation derivative
is the added-energy contribution to the angular Euler–Lagrange equation.
-/
namespace OMA.S_mo_280787

theorem main :
    ∀ (m₁ m₂ u v : ℝ),
      let E : ℝ → ℝ := fun θ =>
        (m₁ * (u * Real.cos θ + v * Real.sin θ)^2 +
          m₂ * (-u * Real.sin θ + v * Real.cos θ)^2) / 2
      HasDerivAt E ((m₁ - m₂) * u * v) 0 ∧
        ((m₁ - m₂) * u * v ≠ 0 ↔ m₁ ≠ m₂ ∧ u ≠ 0 ∧ v ≠ 0) := by
  sorry

end OMA.S_mo_280787
