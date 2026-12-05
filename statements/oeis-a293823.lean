import Mathlib

/-!
# OEIS A293823: hexagons of perimeter n modulo rotation

Source: https://oeis.org/A293823
Credit: James East

OEIS name: Number of integer-sided hexagons having perimeter n, modulo rotations but not
reflections.

The entry comments that a polygon is nondegenerate exactly when its longest side is shorter than
the sum of the remaining sides (equivalently, shorter than `n/2`).

Conjecture (Colin Barker, Nov 01 2017), quoted from the entry:
G.f.: x^6*(1 + x + 5*x^3 + 10*x^4 + 7*x^5 + 3*x^6 + 6*x^7 + 4*x^8 + 2*x^9) / ((1 - x)^6*(1 + x)^5*(1 - x + x^2)*(1 + x + x^2)^2) (conjectured).

We state it as an identity of formal power series over `ℚ` (after clearing the denominator), with
`a(n)` defined for every `n ≥ 0` (it is `0` for `n < 6`, matching the factor `x^6`).

Conventions: a hexagon is a side sequence `v : Fin 6 → ℕ` in cyclic order with positive sides,
sum `n` and `2 * v i < n` for all `i`; two are equal modulo rotation iff one is a cyclic shift of the
other.
-/

namespace OMA.S_oeis_a293823

/-- Integer-sided hexagons with perimeter `n`: side sequences `v 0, …, v 5` (in cyclic order) of
positive integers with sum `n` and every side shorter than `n / 2` (equivalently, shorter than the
sum of the other five sides). -/
def Q (n : ℕ) : Finset (Fin 6 → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (n + 1)).filter
    (fun v => (∀ i, 0 < v i ∧ 2 * v i < n) ∧ ∑ i, v i = n)

open Classical in
/-- A293823(n): the number of such hexagons modulo rotations (`w ~ v` iff `w i = v (i + k)` for
some `k`, indices mod 6), but not reflections. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Q n).image (fun v => (Q n).filter (fun w => ∃ k : Fin 6, w = fun i => v (i + k)))).card

open PowerSeries in
theorem main :
    (PowerSeries.mk fun n => (a n : ℚ)) *
        ((1 - X) ^ 6 * (1 + X) ^ 5 * (1 - X + X ^ 2) * (1 + X + X ^ 2) ^ 2) =
      X ^ 6 * (1 + X + 5 * X ^ 3 + 10 * X ^ 4 + 7 * X ^ 5 + 3 * X ^ 6 + 6 * X ^ 7 + 4 * X ^ 8 +
        2 * X ^ 9) := by
  sorry

end OMA.S_oeis_a293823
