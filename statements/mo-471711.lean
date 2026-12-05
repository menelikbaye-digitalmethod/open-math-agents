import Mathlib

/-!
# Formulas for the line joining two points in the projective plane over a division algebra

Source: https://mathoverflow.net/questions/471711
Credit: @zarnab222-dev

Over a division ring K, a point (x:y:z) lies on the line [u:v:w] when x u + y v + z w = 0. The
source says that for two points (x1:y1:z1), (x2:y2:z2) the connecting line comes out as
u = -(y2^-1 x2 - y1^-1 x1)^-1 (y2^-1 z2 - y1^-1 z1),
v = -(x2^-1 y2 - x1^-1 y1)^-1 (x2^-1 z2 - x1^-1 z1), w = 1,
in the general case (its formula (dagger)). Stated here: whenever x1, y1, x2, y2 are nonzero and
the two inverted differences are nonzero (so that every inverse in the formula is a genuine
one), both points satisfy x u + y v + z w = 0 with these u, v and w = 1.
-/

namespace OMA.S_mo_471711

theorem main : ∀ (K : Type) [DivisionRing K] (x₁ y₁ z₁ x₂ y₂ z₂ : K),
    x₁ ≠ 0 → y₁ ≠ 0 → x₂ ≠ 0 → y₂ ≠ 0 →
    y₂⁻¹ * x₂ - y₁⁻¹ * x₁ ≠ 0 → x₂⁻¹ * y₂ - x₁⁻¹ * y₁ ≠ 0 →
    let u := -((y₂⁻¹ * x₂ - y₁⁻¹ * x₁)⁻¹ * (y₂⁻¹ * z₂ - y₁⁻¹ * z₁))
    let v := -((x₂⁻¹ * y₂ - x₁⁻¹ * y₁)⁻¹ * (x₂⁻¹ * z₂ - x₁⁻¹ * z₁))
    let w : K := 1
    x₁ * u + y₁ * v + z₁ * w = 0 ∧ x₂ * u + y₂ * v + z₂ * w = 0 := by
  sorry

end OMA.S_mo_471711
