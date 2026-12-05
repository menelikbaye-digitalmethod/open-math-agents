import Mathlib

/-!
# Integral roots of the Lloyd polynomial for binary two-error-correcting codes
For a `t`-error correcting code of length `n` over `F_q` the Lloyd polynomial is
`L_t(n,x) = sum_{j=0}^t (-1)^j C(x-1,j) C(n-x,t-j) (q-1)^(t-j)`.
The question remarks that for `q = 2`, `t = 2` the polynomial has integral roots if and
only if `n = l^2 + 1` for some integer `l`.

This file formalizes only that special case (`q = 2`, `t = 2`), with `lloyd` defined
directly from the sum above (binomials `C(y, j)` for integer `y` are `Ring.choose`, i.e.
the polynomial binomial coefficients). The general question (conditions for integral
roots for arbitrary `t`, `q`) is not claimed. Note the question's displayed expanded form
has a sign slip in the linear term; the claim is about the polynomial defined by the sum.

Source: https://mathoverflow.net/questions/134715

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_134715

/-- The Lloyd polynomial `L_t(n,x)` evaluated at an integer `x`. -/
def lloyd (t n q : ℕ) (x : ℤ) : ℤ :=
  ∑ j ∈ Finset.range (t + 1),
    (-1) ^ j * Ring.choose (x - 1) j * Ring.choose ((n : ℤ) - x) (t - j) * ((q : ℤ) - 1) ^ (t - j)

theorem main : ∀ n : ℕ, (∃ x : ℤ, lloyd 2 n 2 x = 0) ↔ ∃ l : ℕ, n = l ^ 2 + 1 := by sorry

end OMA.S_mo_134715
