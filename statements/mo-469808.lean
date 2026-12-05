import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Upper and lower bounds on the number of solutions to `π/4 = ∑_{k=1}^{n} c_k arctan (1/x_k)`

Source: https://mathoverflow.net/questions/469808.
Credit: @yhay81

The question concerns Machin-like formulas `π/4 = ∑_{k=1}^{n} c_k arctan (1/x_k)` with nonzero
integers `c_k` and positive integers `x_k`, and asks for upper and lower bounds on the number of
such formulas for each `n`. As background it states Machin's formula
`π/4 = 4 arctan(1/5) - arctan(1/239)` (the case `n = 2`), says that Størmer found three more
solutions with `n = 2`, and gives the `n = 3` example `π/4 = arctan(1/2) + arctan(1/5) + arctan(1/8)`.

Stated here are these explicit formulas: Machin's formula, the three further two-term formulas
(Euler's `arctan(1/2) + arctan(1/3)`, Hermann's `2 arctan(1/2) - arctan(1/7)` and Hutton's
`2 arctan(1/3) + arctan(1/7)`, which together with Machin's are the four two-term solutions),
and the three-term example.

Not stated here: Størmer's theorem that there are no other two-term solutions, and the bounds on
the number of solutions for general `n`, which the question asks for.
-/

namespace OMA.S_mo_469808

open Real

/-- Five Machin-like formulas for `π/4`. -/
theorem main :
    4 * arctan (1 / 5) - arctan (1 / 239) = π / 4 ∧
    arctan (1 / 2) + arctan (1 / 3) = π / 4 ∧
    2 * arctan (1 / 2) - arctan (1 / 7) = π / 4 ∧
    2 * arctan (1 / 3) + arctan (1 / 7) = π / 4 ∧
    arctan (1 / 2) + arctan (1 / 5) + arctan (1 / 8) = π / 4 := by
  sorry

end OMA.S_mo_469808
