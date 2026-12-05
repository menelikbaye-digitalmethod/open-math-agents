import Mathlib

/-!
# OEIS A274377: E.g.f. satisfies A(x)^A(x) = exp(2*x) * A(-x)^A(-x)

Source: https://oeis.org/A274377
Credit: Sudharsan Rajendiran

A274377 (offset 0) is the sequence `a(n) = n! [x^n] A(x)`, where the e.g.f. `A(x)` satisfies
`A(x)^A(x) = exp(2x) * A(-x)^A(-x)`, with `a(0) = 1` and `a(2n) = 0` for `n > 0` (the entry's
generating method sets the even-indexed terms after `a(0)` to zero; the functional equation then
determines the odd-indexed terms). Data: `1, 1, 0, 1, 0, 16, 0, 736, 0, 67096, ...`.
The entry (Paul D. Hanna) conjectures that `a(2n+1) = 6 (mod 10)` for `n > 1`.

Conventions: `A` is a formal power series over `ℚ`, taken as a hypothesis together with its defining
conditions: constant coefficient `1`, `[x^(2n)] A = 0` for `n ≥ 1`, and the functional equation.
Here `log A` is the substitution of `A - 1` (zero constant term) into the series of `log(1+x)`,
`A^A` is `exp(A log A)`, `A(-x)^A(-x)` is `rescale (-1)` of `A^A`, and `exp(2x)` is
`rescale 2 (exp)`. Uniqueness: writing `E = A log A`, the equation says `E(x) - E(-x) = 2x`,
whose coefficient of `x^(2n+1)` is `2 a(2n+1)/(2n+1)!` plus terms in earlier coefficients, so the
odd-indexed terms are determined (with `a(1) = 1`). The series of A274377 satisfies these
conditions (checked numerically for the 36 listed terms, together with the conjecture there).
The conjecture is stated as: `(2n+1)! [x^(2n+1)] A` is an integer `z` with `z % 10 = 6`.
-/

namespace OMA.S_oeis_a274377

/-- The power series of `log(1 + x)` over `ℚ`. -/
noncomputable def logOnePlus : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (-1 : ℚ) ^ (n + 1) / n

/-- `A^A = exp(A log A)` for a power series `A` with constant coefficient `1`. -/
noncomputable def selfPow (A : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.subst (A * PowerSeries.subst (A - 1) logOnePlus) (PowerSeries.exp ℚ)

/-- The defining conditions of the e.g.f. of A274377. -/
def IsEGF (A : PowerSeries ℚ) : Prop :=
  PowerSeries.constantCoeff A = 1 ∧
    (∀ n : ℕ, 1 ≤ n → PowerSeries.coeff (2 * n) A = 0) ∧
    selfPow A = PowerSeries.rescale (2 : ℚ) (PowerSeries.exp ℚ) *
      PowerSeries.rescale (-1 : ℚ) (selfPow A)

theorem main : ∀ A : PowerSeries ℚ, IsEGF A →
    ∀ n : ℕ, 1 < n → ∃ z : ℤ,
      ((2 * n + 1).factorial : ℚ) * PowerSeries.coeff (2 * n + 1) A = z ∧ z % 10 = 6 := by
  sorry

end OMA.S_oeis_a274377
