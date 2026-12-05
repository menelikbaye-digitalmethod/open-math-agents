import Mathlib

/-!
# How many strict local minima can a quintic polynomial in two real variables have?

Source: https://mathoverflow.net/questions/447167
Credit: @zarnab222-dev

The source opens with: A quadratic or cubic polynomial (in two variables) can have at most one
strict local minimum (ruled out, it says, by evaluating the polynomial along the line connecting
the two hypothetical minima). That assertion is stated here: a real polynomial in x, y of total
degree at most 3, written with its ten coefficients c_0, ..., c_9, has at most one strict local
minimum. A strict local minimum of f at p means: for some eps > 0, f p < f q for every q /= p
at distance less than eps from p (the product metric on R x R gives the usual neighbourhoods).
-/

namespace OMA.S_mo_447167

/-- The polynomial c_0 + c_1 x + c_2 y + c_3 x^2 + c_4 x y + c_5 y^2 + c_6 x^3 + c_7 x^2 y
+ c_8 x y^2 + c_9 y^3. -/
def cubic (c : Fin 10 → ℝ) (p : ℝ × ℝ) : ℝ :=
  c 0 + c 1 * p.1 + c 2 * p.2 + c 3 * p.1 ^ 2 + c 4 * p.1 * p.2 + c 5 * p.2 ^ 2
    + c 6 * p.1 ^ 3 + c 7 * p.1 ^ 2 * p.2 + c 8 * p.1 * p.2 ^ 2 + c 9 * p.2 ^ 3

/-- f has a strict local minimum at p. -/
def StrictLocMin (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  ∃ ε > 0, ∀ q : ℝ × ℝ, q ≠ p → dist q p < ε → f p < f q

theorem main : ∀ (c : Fin 10 → ℝ) (p q : ℝ × ℝ),
    StrictLocMin (cubic c) p → StrictLocMin (cubic c) q → p = q := by
  sorry

end OMA.S_mo_447167
