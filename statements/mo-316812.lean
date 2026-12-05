import Mathlib

/-!
# Only trivial solutions of X⁴ + bY⁴ = Z²

The question takes an odd-degree number field `K` and `b ≠ 0` such that `X⁴ + bY⁴ = Z²` has only
trivial solutions in `K`, and asks when the twist `X⁴ + d²bY⁴ = Z²` keeps that property.
Formalized here: the base case `K = ℚ`, `b = 1`, over the integers: `X⁴ + Y⁴ = Z²` has no
solution with `X` and `Y` both nonzero.

Source: https://mathoverflow.net/questions/316812
-/

namespace OMA.S_mo_316812

theorem main : ∀ x y z : ℤ, x ≠ 0 → y ≠ 0 → x ^ 4 + y ^ 4 ≠ z ^ 2 := by
  sorry

end OMA.S_mo_316812
