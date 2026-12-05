import Mathlib

/-! # Higher obstructions to holomorphic tubular neighborhoods
Source: https://mathoverflow.net/questions/404110

On the two affine charts of the Riemann sphere, use base coordinates `z` and
`1/z`. The normal coordinate transition is `t' = z⁻³ t`. A glued neighborhood
with transition `t' = z⁻³ t / (1 - t/z)` has split first-order tangent data.
To compare it with the normal bundle, allow the comparison to change the base
coordinate: its first-order base coefficients are `a,b`, and its second-order
normal coefficients are `f,g`. The normal derivative is normalized to the
identity by a normal bundle automorphism. The equations below are the
coefficient equations through order one in the base and order two in the fiber
for a comparison from the normal bundle to the glued neighborhood. Their
unsolvability is a second-order obstruction, already on this two-chart atlas.
-/
namespace OMA.S_mo_404110

theorem main : ¬ ∃ a b f g : ℂ → ℂ,
    Differentiable ℂ a ∧ Differentiable ℂ b ∧
    Differentiable ℂ f ∧ Differentiable ℂ g ∧
    ∀ z : ℂ, z ≠ 0 →
      (b z⁻¹ * (z ^ 3)⁻¹ = -(z ^ 2)⁻¹ * a z) ∧
      ((z ^ 6)⁻¹ * g z⁻¹ = (z ^ 3)⁻¹ * f z -
        3 * (z ^ 4)⁻¹ * a z + (z ^ 4)⁻¹) := by
  sorry

end OMA.S_mo_404110
