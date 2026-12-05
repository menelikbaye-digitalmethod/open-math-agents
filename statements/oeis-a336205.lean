import Mathlib

/-!
# OEIS A336205: every even integer as x^2(x-1) + y^2(y-1) + z^2(z-1)

Source: https://oeis.org/A336205
Credit: Sudharsan Rajendiran

A336205 lists the numbers `k` that can be expressed as `x^3 + y^3 + z^3` with
`x^2 + y^2 + z^2 ≤ k`, where `x, y, z` are integers; equivalently
`x^3 + y^3 + z^3 = x^2 + y^2 + z^2 + t` with `t ≥ 0`, i.e. `x^2(x-1) + y^2(y-1) + z^2(z-1) ≥ 0`.
Altug Alkan conjectured (Jul 19 2020) that every even integer can be represented as
`x^2(x-1) + y^2(y-1) + z^2(z-1)` where `x, y, z` are integers. We state this conjecture.

Conventions: even integers range over all of `ℤ` (including negative ones), and `x, y, z ∈ ℤ`.
(Every value `x^2(x-1)` is even, so only even integers can be represented.)
-/

namespace OMA.S_oeis_a336205

theorem main :
    ∀ n : ℤ, Even n →
      ∃ x y z : ℤ, x ^ 2 * (x - 1) + y ^ 2 * (y - 1) + z ^ 2 * (z - 1) = n := by
  sorry

end OMA.S_oeis_a336205
