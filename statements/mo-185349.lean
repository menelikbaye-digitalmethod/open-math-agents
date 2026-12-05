import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic

/-!
# Question on effective Mordell conjecture

Source: https://mathoverflow.net/questions/185349
Credit: @yhay81

The question asks, for a homogeneous `F(x, y, z)` over `ℚ` defining a curve `C` of genus at least
`2`, whether there is an effective version of the Mordell conjecture of the form
`|F(x, y, z)| ≫_{F} g(H(x, y, z))` for `(x, y, z) ∈ ℤ^3`, with `H` the naive height and
`g(x) → ∞`. A comment on the question (by Felipe Voloch) answers that this statement is false:
take `F = x^4 + y^4 - z^4` and `x = z`, `y = 1`. The question was then edited to add the
hypothesis that `C` has no rational points, which this `F` does not satisfy.

The statement refuted by the comment, the version without that hypothesis, is stated here for
the comment's `F = x^4 + y^4 - z^4` (the Fermat quartic, a smooth plane curve of genus `3`; the
genus is not formalized). To make it as weak as possible it is only asked at the integer points
where `F` does not vanish: there are `c > 0` and `g : ℕ → ℝ` with `g → ∞` such that
`c · g(H(x, y, z)) ≤ |F(x, y, z)|` whenever `F(x, y, z) ≠ 0`, with
`H(x, y, z) = max(|x|, |y|, |z|)`. The claim is that this is false.

Not stated here: the edited question (curves without rational points), lower bounds from
Baker's theory or the abc conjecture, and Rémond's bounds mentioned in the answer.
-/

namespace OMA.S_mo_185349

/-- The naive height of an integer point. -/
def H (x y z : ℤ) : ℕ := max x.natAbs (max y.natAbs z.natAbs)

/-- The proposed lower bound for `F = x^4 + y^4 - z^4`. -/
theorem main :
    ∃ c : ℝ, 0 < c ∧ ∃ g : ℕ → ℝ, Filter.Tendsto g Filter.atTop Filter.atTop ∧
      ∀ x y z : ℤ, x ^ 4 + y ^ 4 - z ^ 4 ≠ 0 →
        c * g (H x y z) ≤ |((x ^ 4 + y ^ 4 - z ^ 4 : ℤ) : ℝ)| := by
  sorry

end OMA.S_mo_185349
