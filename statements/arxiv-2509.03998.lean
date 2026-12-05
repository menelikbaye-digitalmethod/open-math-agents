import Mathlib

/-!
# The nodal curve 2y² = x²(2x + 1) has no integral point other than (0, 0)

Source: https://arxiv.org/abs/2509.03998 (Zhizhong Huang, Florian Wilsch, *Integral Diophantine
approximation on varieties*, Remark 2.6)

> The condition that the existing integral point is regular is necessary and comparable to the
> necessity of a smooth rational point on a geometrically rational curve to make it rational. For
> instance, consider the log rational curve
>     C : 2y^2 = x^2(2x+1)
> in 𝔸^2_ℤ ⊆ ℙ^2_ℤ. It admits the integral point (0,0), but no other integral points. Indeed, for an
> integral solution with y ≠ 0, the 2-adic valuation of the left-hand side of [the equation of C] is odd, but the
> one on the right cannot be.

What is stated: the arithmetic claim of Remark 2.6: the integer solutions (x, y) ∈ ℤ² of
2y² = x²(2x + 1) are exactly (0, 0). The geometric framing (log rational curves, regularity of the
point) is not formalized; only the description of the integral points of C ∖ D, which for this curve
in 𝔸²_ℤ ⊆ ℙ²_ℤ (boundary the line at infinity) are the pairs of integers on the affine equation.

Conventions: integral points of the affine curve over ℤ are pairs `x y : ℤ` satisfying the equation
`2 * y ^ 2 = x ^ 2 * (2 * x + 1)`.
-/

namespace OMA.S_arxiv_2509_03998

theorem main :
    ∀ x y : ℤ, 2 * y ^ 2 = x ^ 2 * (2 * x + 1) ↔ (x = 0 ∧ y = 0) := by
  sorry

end OMA.S_arxiv_2509_03998
