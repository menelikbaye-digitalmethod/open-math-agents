import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Complex.Basic

/-!
# Is there an algorithm to compute a Belyi map for the Riemann surface?

Source: https://mathoverflow.net/questions/334657
Credit: @yhay81

The question asks for a Belyi map of small degree on the curve `y^2 = x^5 - x - 1`. The asker
builds `β = h ∘ g ∘ f` with `f` the projection to `x` (ramified over the five roots of
`x^5 - x - 1`), `g(z) = z^5 - z` and `h(z) = z^4`, and states that `β` is ramified only over
`{0, 256/3125, 1, ∞}`.

The polynomial part of that claim is stated here for `P = h ∘ g = (X^5 - X)^4 ∈ ℂ[X]`: the
critical values of `P` (its values at the zeros of `P'`) are exactly `0` and `256/3125`, and `P`
takes the value `1` at every root of `x^5 - x - 1` (the branch points of `f`). So the finite
branch values of `β` lie in `{0, 256/3125, 1}`.

Not stated here: the ramification of `β` on the curve itself (at infinity and above the branch
points), the Shabat-polynomial step, and the question's request for an algorithm.
-/

namespace OMA.S_mo_334657

open Polynomial

/-- `P = h ∘ g = (X^5 - X)^4`. -/
noncomputable def P : ℂ[X] := (X ^ 5 - X) ^ 4

/-- The critical values of `P` are exactly `0` and `256/3125`, and `P = 1` at the roots of
`x^5 - x - 1`. -/
theorem main :
    {v : ℂ | ∃ c : ℂ, (derivative P).eval c = 0 ∧ P.eval c = v} = {0, 256 / 3125} ∧
      ∀ x : ℂ, x ^ 5 - x - 1 = 0 → P.eval x = 1 := by
  sorry

end OMA.S_mo_334657
