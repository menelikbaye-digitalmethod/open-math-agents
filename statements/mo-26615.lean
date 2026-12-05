import Mathlib

/-!
# A degenerate critical point: min, max or saddle?

Source: https://mathoverflow.net/questions/26615
Credit: @anthoctz

The question asks how to decide whether a degenerate critical point is a minimum, a maximum
or a saddle, and asks in particular about the origin for
  f(x, y) = x^10 + x^2 y^2 + y^10 - 10000 x y^8.

Answer for this example: the origin is a strict local minimum of f; there is a δ > 0 such
that f(x, y) > f(0, 0) whenever 0 < x^2 + y^2 < δ.
-/

namespace OMA.S_mo_26615

/-- The function of the question. -/
def f (x y : ℝ) : ℝ := x ^ 10 + x ^ 2 * y ^ 2 + y ^ 10 - 10000 * x * y ^ 8

theorem main : ∃ δ : ℝ, 0 < δ ∧
    ∀ x y : ℝ, 0 < x ^ 2 + y ^ 2 → x ^ 2 + y ^ 2 < δ → f 0 0 < f x y := by
  sorry

end OMA.S_mo_26615
