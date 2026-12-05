import Mathlib

/-!
# OEIS A346370: Kurkov's conjecture a(n) = A008733(n-1) + A093907(n) for n > 0

Source: https://oeis.org/A346370, https://oeis.org/A008733 and https://oeis.org/A093907
(OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code (model claude-fable-5-2), submitted by @yhay81.

Entry A346370 (Mikhail Kurkov), offset 1: Upper bound for the number of solutions of the TRINTUM
cube puzzle n X 1 X 1 (cuboid formed by 4n + 2 parts) different by the set of parts, which are
distinguished by the amount of surface area they contribute to the assembled cuboid.
Data: 3, 8, 10, 19, 22, 34, 38, 54, 59, 78, 84, 107, ...
Formula of the entry: a(n) = (n + 2)*(floor(n/2) + 1) + floor(floor(n/2)^2/4).
The conjecture, as the entry gives it: Conjecture: a(n) = A008733(n-1) + A093907(n) for n > 0
(noticed by Sequence Machine). - Mikhail Kurkov, Oct 14 2021 [verification needed]

Entry A008733, offset 0: Molien series for 3-dimensional group [2+, n] = 2*(n/2).
Data: 1, 0, 2, 1, 4, 2, 6, 4, 9, 6, 12, 9, 16, ...
G.f. (R. J. Mathar): (1-x+x^2)/((1-x)^3*(1+x)^2*(1+x^2)).
Entry A093907, offset 1: Number of elements in the n-th period of the periodic table as predicted
by the Aufbau principle. Data: 2, 8, 8, 18, 18, 32, 32, 50, ...
Formula: a(n) = 2*floor((n+2)/2)^2.

Formalization notes:
* `a n` is the formula of the entry, which is what its data follows (3, 8, 10, 19, 22, 34, ...).
  A comment of the entry also describes a(n) as the number of nonnegative integer solutions of
  19x + 21y + 27z + 35w = 96n + 54, x + y + z + w = 4n + 2; that count agrees with the data only
  for n = 1, 2 (it is 11, 21, 25 for n = 3, 4, 5, against the terms 10, 19, 22), so the formula,
  not the count, is taken as the definition of the sequence.
* `A008733 n` is the coefficient of x^n in the power series over the rationals
  (1 - x + x^2)/((1 - x)^3 (1 + x)^2 (1 + x^2)), the Molien series of the entry; the denominator
  has constant term 1, so its inverse in `PowerSeries ℚ` is the reciprocal series.
* `A093907 n` is 2*floor((n+2)/2)^2, the formula of that entry (its definition, by the periodic
  table, is not a mathematical one); it gives 2, 8, 8, 18, 18, 32, 32, 50.
* `main` is the conjecture for every n >= 1, as an equation of rationals; n - 1 is an exact
  natural subtraction there.
* The other conjecture of the entry (that the upper bound can be reduced to n+2) is a claim about
  the physical puzzle and is not part of this statement.
-/

namespace OMA.S_oeis_a346370

/-- A346370(n) = (n + 2)*(floor(n/2) + 1) + floor(floor(n/2)^2/4). -/
def a (n : ℕ) : ℕ := (n + 2) * (n / 2 + 1) + (n / 2) ^ 2 / 4

/-- A008733(n): the coefficient of x^n in (1 - x + x^2)/((1 - x)^3 (1 + x)^2 (1 + x^2)). -/
noncomputable def A008733 (n : ℕ) : ℚ :=
  PowerSeries.coeff n
    ((1 - PowerSeries.X + PowerSeries.X ^ 2) *
      ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X ^ 2))⁻¹ :
      PowerSeries ℚ)

/-- A093907(n) = 2*floor((n+2)/2)^2. -/
def A093907 (n : ℕ) : ℕ := 2 * ((n + 2) / 2) ^ 2

/-- The conjecture: a(n) = A008733(n-1) + A093907(n) for n > 0. -/
theorem main : ∀ n : ℕ, 1 ≤ n → (a n : ℚ) = A008733 (n - 1) + (A093907 n : ℚ) := by
  sorry

end OMA.S_oeis_a346370
