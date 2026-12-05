import Mathlib

/-!
# A381670: The function A(x) = x+(1/2)*x^2-(1/16)*x^4... = Sum_{k >= 0} x^k*A381669(k)/a(k) satisfies the functional equation: x*(A(x)+1) = A(A(x)).

Source: https://oeis.org/A381670
Credit: @sobrien032

Definition (Thomas Scheuerle, 2025; OEIS revision 20): Write `cₙ` for the coefficient of
degree `n` in the formal power series over the rationals with `c₀ = 0`, `c₁ = 1`
and `A(A(x)) = x*(A(x)+1)`. A381669 gives the reduced numerators and A381670 gives
the positive reduced denominators, including denominator 1 for a zero coefficient.
In the offset field `0,3`, `0` is the first index and `3` is the position of the
first term exceeding 1, counted from 1.

The definition below uses the entry's PARI coefficient construction. For `n ≥ 2`,
let `P` be the polynomial formed by the coefficients of degrees strictly below
`n`. The degree-`n` coefficient of `A(A(x))` is the degree-`n` coefficient of
`P(P(x))` plus `2*cₙ`. One copy of `cₙ` comes from the outer linear term and
the other from the outer degree-`n` term. With zero constant term, a power of
`A(x)` above degree `n` contributes zero, and powers from `2` through `n - 1`
use only inner coefficients of degrees below `n`. Since the coefficient of
`x*(A(x)+1)` is `cₙ₋₁` at this degree, the equation determines `cₙ` uniquely
from earlier coefficients. The constant and linear equations hold by the
initial values.

"Conjecture: All terms are powers of two."

The range is every natural index, and the exponent may be zero.
-/

namespace OMA.S_oeis_a381670

/-- The coefficient of degree `n` in the series from the OEIS entry. -/
noncomputable def coefficient (n : ℕ) : ℚ :=
  if h : n < 2 then (n : ℚ)
  else
    let p : Polynomial ℚ :=
      ∑ i : Fin n, Polynomial.monomial i.val (coefficient i.val)
    (coefficient (n - 1) - (p.comp p).coeff n) / 2
termination_by n
decreasing_by
  · exact i.isLt
  · omega

/-- A381670(n), the positive reduced denominator of the coefficient of degree `n`. -/
noncomputable def a (n : ℕ) : ℕ := (coefficient n).den

theorem main : ∀ n : ℕ, ∃ k : ℕ, a n = 2 ^ k := by
  sorry

end OMA.S_oeis_a381670
