import Mathlib

/-!
# OEIS A290268: number of terms in the expanded n-th derivative of x^(x^2)

Source: https://oeis.org/A290268
Credit: Sudharsan Rajendiran

A290268(n) is the number of terms in the fully expanded n-th derivative of `x^(x^2)`
(offset 0, a(0) = 1). The entry (Vladimir Reshetnikov, Oct 2017) conjectures the g.f.
`(1 + x + 2x^2 + 2x^3 + 2x^4 + 2x^5 + 2x^6 + x^7 + 2x^8 + x^9)/((1 - x)(1 - x^2)(1 - x^8))`
and the closed form
`a(n) = (8n^2 + 15n + 14 + (n + 2)(-1)^n + (2 - 4 sqrt(2) sin(pi n/4)) sin(pi n/2))/16`.
We state both, the g.f. as an identity of formal power series over `ℚ` with the denominator
multiplied across, the closed form over `ℝ`.

Conventions: the n-th derivative has the form `x^(x^2) * P_n`, where `P_n` is a finite
`ℤ`-linear combination of monomials `x^i * log(x)^j` (`i : ℤ`, `j : ℕ`); in the Mathematica
expansion of the entry (`Length` of `Expand`), each such monomial with nonzero coefficient is one
term `x^(x^2 + i) log(x)^j`. Since `(x^(x^2))' = x^(x^2) (2 x log x + x)` and
`(x^i log(x)^j)' = i x^(i-1) log(x)^j + j x^(i-1) log(x)^(j-1)`, the coefficient `c n i j` of
`x^i log(x)^j` in `P_n` satisfies the recursion below. One checks by induction that the support
lies in `-n ≤ i ≤ n`, `0 ≤ j ≤ n`, so `a n` counts the nonzero coefficients in that box.
This reproduces the listed data.
-/

namespace OMA.S_oeis_a290268

/-- `c n i j`: coefficient of `x^i * log(x)^j` in `P_n`, where the n-th derivative of `x^(x^2)`
is `x^(x^2) * P_n`. -/
def c : ℕ → ℤ → ℕ → ℤ
  | 0, i, j => if i = 0 ∧ j = 0 then 1 else 0
  | n + 1, i, j =>
      c n (i - 1) j + (i + 1) * c n (i + 1) j + ((j : ℤ) + 1) * c n (i + 1) (j + 1) +
        (if j = 0 then 0 else 2 * c n (i - 1) (j - 1))

/-- A290268(n): the number of terms in the fully expanded n-th derivative of `x^(x^2)`, i.e. the
number of monomials `x^i log(x)^j` with nonzero coefficient in `P_n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.range (n + 1)).filter (fun p => c n p.1 p.2 ≠ 0)).card

open PowerSeries in
theorem main :
    (PowerSeries.mk fun n => (a n : ℚ)) * ((1 - X) * (1 - X ^ 2) * (1 - X ^ 8)) =
      1 + X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + 2 * X ^ 8 + X ^ 9 ∧
    ∀ n : ℕ, (a n : ℝ) =
      (8 * (n : ℝ) ^ 2 + 15 * n + 14 + ((n : ℝ) + 2) * (-1) ^ n +
        (2 - 4 * Real.sqrt 2 * Real.sin (Real.pi * n / 4)) * Real.sin (Real.pi * n / 2)) / 16 := by
  sorry

end OMA.S_oeis_a290268
