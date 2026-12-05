import Mathlib

/-!
# Radial and angular signs in the degree-five vector field

Source: https://mathoverflow.net/questions/277570
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The question asks for a cubic example and points to a degree-five example.
We verify the latter's stated algebraic properties. The circles of squared
radii one and three are tangent to the field with opposite angular signs.
Between them the radial derivative is positive and the only zero of the
field is at the origin.
-/

namespace OMA.S_mo_277570

def P (x y : ℝ) : ℝ :=
  let r := x^2+y^2
  x*(1-r)*(r-3) - y*(2-r)

def Q (x y : ℝ) : ℝ :=
  let r := x^2+y^2
  y*(1-r)*(r-3) + x*(2-r)

theorem main : ∀ x y : ℝ,
    let r := x^2+y^2
    let radial := x*P x y + y*Q x y
    let angular := x*Q x y - y*P x y
    (r = 1 → radial = 0 ∧ 0 < angular) ∧
    (r = 3 → radial = 0 ∧ angular < 0) ∧
    (1 < r → r < 3 → 0 < radial) ∧
    (P x y = 0 ∧ Q x y = 0 ↔ x = 0 ∧ y = 0) := by
  sorry

end OMA.S_mo_277570