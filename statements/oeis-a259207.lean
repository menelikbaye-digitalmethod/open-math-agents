import Mathlib

/-!
# A259207: 5x + 1 sequence beginning at 5

Source: https://oeis.org/A259207
Credit: @dogaozden

Formula block (Colin Barker, Oct 04 2019):
G.f.: (5 + 26*x + 13*x^2 + 66*x^3 + 33*x^4 + 166*x^5 + 83*x^6 + 416*x^7 + 208*x^8 + 104*x^9
+ 47*x^10) / ((1 - x)*(1 + x)*(1 - x + x^2 - x^3 + x^4)*(1 + x + x^2 + x^3 + x^4)).
a(n) = a(n-10) for n>10.

Formalization notes:
* The sequence is defined by the NAME/first formula: `a(0) = 5`, `a(n) = 5 a(n-1) + 1` if
  `a(n-1)` is odd and `a(n-1)/2` otherwise (offset 0).
* The g.f. claim is stated as an identity of formal power series over `ℚ`:
  `(∑ a(n) x^n) * D = N` with `D` the product of the four displayed denominator factors.
* Both formulas of Barker's block are stated, conjoined.
-/

namespace OMA.S_oeis_a259207

/-- One step of the 5x + 1 map. -/
def step (x : ℕ) : ℕ := if x % 2 = 1 then 5 * x + 1 else x / 2

/-- A259207: the trajectory of 5 under the 5x + 1 map. -/
def a (n : ℕ) : ℕ := step^[n] 5

open PowerSeries in
theorem main :
    (∀ n : ℕ, 10 < n → a n = a (n - 10)) ∧
    (PowerSeries.mk fun n => (a n : ℚ)) *
        ((1 - X) * (1 + X) * (1 - X + X ^ 2 - X ^ 3 + X ^ 4) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4)) =
      5 + 26 * X + 13 * X ^ 2 + 66 * X ^ 3 + 33 * X ^ 4 + 166 * X ^ 5 + 83 * X ^ 6 +
        416 * X ^ 7 + 208 * X ^ 8 + 104 * X ^ 9 + 47 * X ^ 10 := by
  sorry

end OMA.S_oeis_a259207
