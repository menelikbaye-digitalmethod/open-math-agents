import Mathlib

/-! # First order ODE from Michaelis–Menten kinetics
https://mathoverflow.net/questions/209609

On a nonsingular interval the reciprocal substitution converts the equation exactly
into an Abel equation of the first kind.
-/
namespace OMA.S_mo_209609

theorem main : ∀ (A₀ A₁ A₂ B l r : ℝ) (x : ℝ → ℝ), l < r →
    (∀ y ∈ Set.Ioo l r, x y ≠ 0) →
    ((∀ y ∈ Set.Ioo l r, HasDerivAt x (A₀ + A₁ * x y + A₂ * y + B * y / x y) y) ↔
      (let u := fun y => (x y)⁻¹
       ∀ y ∈ Set.Ioo l r, HasDerivAt u
         (-(A₁ * u y) - (A₀ + A₂ * y) * (u y)^2 - B * y * (u y)^3) y)) := by sorry

end OMA.S_mo_209609
