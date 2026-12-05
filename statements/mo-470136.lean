import Mathlib

/-!
# Complex-exponent triangle inequality for a random inscribed triangle

Source: https://mathoverflow.net/questions/470136
Credit: Sudharsan Rajendiran

Let `x ≤ y ≤ z` be the side lengths of a triangle whose three vertices are independent uniform
points on a circle. For real `a ≥ 1` it is known (linked question) that
`P(x^a + y^a ≥ z^a) = 1/a²`. For a complex exponent `a + b i` with `a ≥ 1`, `b ≥ 0` the asker asks for
`P(|x^(a+bi) + y^(a+bi)| ≥ |z^(a+bi)|)` and reports that experimental data show this probability is
strictly less than `1/a²` whenever `b > 0`. We state this observed strict inequality
(the further remark about the limit as `b → ∞` is not stated).

Conventions: the vertices are `e^{iθ₀}, e^{iθ₁}, e^{iθ₂}` with `θ` uniform on `[0, 2π)³` (Lebesgue
measure normalised by `(2π)³`); the side between vertices `i, j` has length `2 |sin((θᵢ - θⱼ)/2)|`
(the radius does not matter, since both sides of the inequality scale by `r^a`). `z` is the largest
side and `x, y` are the other two (ties have probability zero, and the condition is symmetric in
`x, y`). Powers are complex powers `(t : ℂ) ^ (a + b i)` of the positive reals `t`.
-/

namespace OMA.S_mo_470136

open Real

/-- Length of the chord between the points at angles `s` and `t` on the unit circle. -/
noncomputable def chord (s t : ℝ) : ℝ := 2 * |Real.sin ((s - t) / 2)|

/-- `|x^c + y^c| ≥ |z^c|` for the complex exponent `c`. -/
def Holds (c : ℂ) (x y z : ℝ) : Prop :=
  ‖(z : ℂ) ^ c‖ ≤ ‖(x : ℂ) ^ c + (y : ℂ) ^ c‖

/-- The event for the triangle with vertex angles `θ`, with `z` the largest side. -/
def Event (c : ℂ) (θ : Fin 3 → ℝ) : Prop :=
  let A := chord (θ 0) (θ 1)
  let B := chord (θ 0) (θ 2)
  let C := chord (θ 1) (θ 2)
  if A ≤ C ∧ B ≤ C then Holds c A B C
  else if A ≤ B then Holds c A C B
  else Holds c B C A

/-- `P(|x^(a+bi) + y^(a+bi)| ≥ |z^(a+bi)|)` for three independent uniform points on a circle. -/
noncomputable def prob (a b : ℝ) : ℝ :=
  (MeasureTheory.volume {θ : Fin 3 → ℝ |
      (∀ i, θ i ∈ Set.Ico 0 (2 * π)) ∧ Event ((a : ℂ) + (b : ℂ) * Complex.I) θ}).toReal /
    (2 * π) ^ 3

theorem main : ∀ a b : ℝ, 1 ≤ a → 0 < b → prob a b < 1 / a ^ 2 := by
  sorry

end OMA.S_mo_470136
