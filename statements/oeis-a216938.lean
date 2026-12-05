import Mathlib

/-!
# OEIS A216938: Barker's generating function and recurrence for the side-2 hexagonal 0..n arrays

Source: https://oeis.org/A216938 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Entry: A216938 (R. H. Hardin, Sep 20 2012), offset 1: Number of side-2 hexagonal 0..n arrays with
values nondecreasing E, SW and SE. Data: 10, 53, 200, 606, 1572, 3630, 7656, 15015, 27742, 48763, ...
The conjecture, as the entry gives it:
  Conjectures from Colin Barker, Jul 23 2018: G.f.: x*(5 - 6*x + 4*x^2 - x^3)*(2 - 3*x + 6*x^2 - 4*x^3 + x^4) / (1 - x)^8. a(n) = 8*a(n-1) - 28*a(n-2) + 56*a(n-3) - 70*a(n-4) + 56*a(n-5) - 28*a(n-6) + 8*a(n-7) - a(n-8) for n>8.

Formalization notes:
* A side-2 hexagonal array has 7 cells in rows of 2, 3 and 2 cells, drawn as in the entry's
  examples, each row shifted half a cell against the next:

        x0  x1
      x2  x3  x4
        x5  x6

  An array is a function x : Fin 7 → Fin (n + 1): the cell values, in 0..n, numbered row by row
  as in the picture. `a n` counts the arrays whose values `(x i : ℕ)` satisfy `good`. The instance
  only makes `good` decidable, so that `a n` is a computable count.
* `good x` says that the value does not decrease on any step from a cell to its neighbour to the
  east (the next cell of the same row), to the south-west (the cell below and to the left) or to
  the south-east (the cell below and to the right), whenever that neighbour is a cell of the
  hexagon. These are 4 + 4 + 4 = 12 steps, listed direction by direction. The entry's examples
  for n = 3, such as 0 2 / 2 2 2 / 3 3 and 0 1 / 0 2 2 / 3 3, are arrays of this kind.
* The g.f. is A(x) = Sum_{n >= 1} a(n) x^n (offset 1; the coefficient of x^0 is 0), stated as
  A(x) (1 - x)^8 = x (5 - 6 x + 4 x^2 - x^3) (2 - 3 x + 6 x^2 - 4 x^3 + x^4) in Z[[x]], which is
  equivalent to the entry's quotient because 1 - x is a unit. The recurrence is stated in the
  integers, for n > 8 as the entry gives it.
* `main` is the conjunction of Barker's two conjectures.
* Controls proved in the proof file: a(1..30), all the entry's listed terms.
-/

namespace OMA.S_oeis_a216938

open PowerSeries

/-- The values of the hexagon `x0 x1 / x2 x3 x4 / x5 x6` are nondecreasing on every step east,
south-west and south-east. -/
def good (x : Fin 7 → ℕ) : Prop :=
  -- east: x0 → x1, x2 → x3, x3 → x4, x5 → x6
  (x 0 ≤ x 1 ∧ x 2 ≤ x 3 ∧ x 3 ≤ x 4 ∧ x 5 ≤ x 6) ∧
  -- south-west: x0 → x2, x1 → x3, x3 → x5, x4 → x6
  (x 0 ≤ x 2 ∧ x 1 ≤ x 3 ∧ x 3 ≤ x 5 ∧ x 4 ≤ x 6) ∧
  -- south-east: x0 → x3, x1 → x4, x2 → x5, x3 → x6
  (x 0 ≤ x 3 ∧ x 1 ≤ x 4 ∧ x 2 ≤ x 5 ∧ x 3 ≤ x 6)

instance : DecidablePred good := fun x => by unfold good; infer_instance

/-- A216938(n): the number of side-2 hexagonal 0..n arrays x(0..6) with property `good`. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun x : Fin 7 → Fin (n + 1) => good (fun i => (x i : ℕ)))).card

/-- Barker's conjectures: the g.f. and the recurrence. -/
theorem main :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * (1 - X) ^ 8 =
      X * (5 - 6 * X + 4 * X ^ 2 - X ^ 3) * (2 - 3 * X + 6 * X ^ 2 - 4 * X ^ 3 + X ^ 4) ∧
    (∀ n : ℕ, 8 < n →
      (a n : ℤ) = 8 * a (n - 1) - 28 * a (n - 2) + 56 * a (n - 3) - 70 * a (n - 4) + 56 * a (n - 5)
        - 28 * a (n - 6) + 8 * a (n - 7) - a (n - 8)) := by
  sorry

end OMA.S_oeis_a216938
