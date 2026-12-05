import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Interval
import Mathlib.Data.Real.Archimedean

/-!
# When is `⌊C^n⌋ mod b` efficiently computable?

Source: https://mathoverflow.net/questions/354390
Credit: @yhay81

The question asks for which real `C > 1` the numbers `⌊C^n⌋ mod b` can be computed in time
polynomial in `log n`. A comment proposes the test constant `α`, the unique positive root of
`x^3 - 2x^2 + x - 1`, and a later comment claims a relation of degree 6 that uses only four
terms: with `a(n) = ⌊α^n⌋` and `b(n) = a(n+3) - 2a(n+2) + a(n+1) - a(n)`, one has
`∏_{i=-2}^{3} (b(n) - i) = 0` for sufficiently large `n`.

That claim is stated here, in the stronger form for every `n ≥ 0` (it holds from the start).

Not stated here: the questions themselves (which `C` and `b` make `⌊C^n⌋ mod b` efficiently
computable, the constant `1 + √6`, other islands of tractability).
-/

namespace OMA.S_mo_354390

/-- For the positive root `α` of `x^3 - 2x^2 + x - 1` and `a(n) = ⌊α^n⌋`, the integer
`b(n) = a(n+3) - 2a(n+2) + a(n+1) - a(n)` is a root of `∏_{i=-2}^{3} (x - i)` for every `n`. -/
theorem main :
    ∀ α : ℝ, 0 < α → α ^ 3 - 2 * α ^ 2 + α - 1 = 0 → ∀ n : ℕ,
      ∏ i ∈ Finset.Icc (-2 : ℤ) 3,
        ((⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋) - i) = 0 := by
  sorry

end OMA.S_mo_354390
