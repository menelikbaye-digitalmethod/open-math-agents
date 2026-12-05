import Mathlib

/-!
# What is the smallest Skewes's number?

Source: https://en.wikipedia.org/wiki/Skewes's_number
Credit: @mwhuss

Skewes's number is the smallest natural number `x` for which the prime-counting
function `π(x)` exceeds the logarithmic integral function `li(x)`.

Mathlib (v4.33.1) has no `Real.logarithmicIntegral`, so `li` is defined inline
as the offset logarithmic integral `li(x) = ∫ t in (2)..(x), 1 / log t`
(the convention used in the standard statement of Skewes's problem).

`main` asserts the defining property of the extremal object: the strict
inequality is attained at `skewesNumber`, and every smaller natural satisfies
the negated inequality.
-/

namespace OMA.S_wp_what_is_the_smallest_skewes_s_number

open intervalIntegral

/-- The offset logarithmic integral `li(x) = ∫ t in (2)..(x), 1 / log t`. -/
noncomputable def li (x : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..x, 1 / Real.log t

/-- The smallest natural number `x` with `π(x) > li(x)`. -/
noncomputable def skewesNumber : ℕ :=
  sInf (setOf (fun x : ℕ => (Nat.primeCounting x : ℝ) > li (x : ℝ)))

theorem main :
    (∀ y < skewesNumber, (Nat.primeCounting y : ℝ) ≤ li (y : ℝ)) ∧
      (Nat.primeCounting skewesNumber : ℝ) > li (skewesNumber : ℝ) := by
  sorry

end OMA.S_wp_what_is_the_smallest_skewes_s_number
