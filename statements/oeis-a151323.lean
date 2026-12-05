import Mathlib

/-!
# OEIS A151323: quadrant walks with steps (-1,-1), (-1,0), (0,-1), (0,1), (1,0), (1,1)

Source: https://oeis.org/A151323
Credit: Sudharsan Rajendiran

A151323(n) is the number of walks within `N^2` (the first quadrant of `Z^2`) starting at `(0,0)`
and consisting of `n` steps taken from `{(-1,-1), (-1,0), (0,-1), (0,1), (1,0), (1,1)}`
(offset 0). The entry records two conjectures:

* Mark van Hoeij (Nov 20 2009): the g.f. appears to be `(((1+2x)/(1-6x))^(1/4) - 1)/(2x)`;
* R. J. Mathar (Oct 26 2012): `(n+1) a(n) - 2(2n+1) a(n-1) - 12(n-1) a(n-2) = 0`.

We state both as a conjunction, the recurrence for all `n ≥ 2`. The algebraic g.f. is stated in
the root-free form `(1 + 2x A(x))^4 (1 - 6x) = 1 + 2x` over `ℚ`, which is equivalent to it: the
power series `1 + 2x A(x)` has constant term 1, and the fourth root of `(1+2x)/(1-6x)` with
constant term 1 is unique.

Conventions: a walk of length `n` is a step sequence `s : Fin n → ℤ × ℤ` with every step in the
step set; it stays in `N^2` iff every partial sum `∑_{i < k} s i` (for `k ≤ n`, including the
start `k = 0` and the end `k = n`) has both coordinates nonnegative.
-/

namespace OMA.S_oeis_a151323

/-- The step set. -/
def steps : Finset (ℤ × ℤ) := {(-1, -1), (-1, 0), (0, -1), (0, 1), (1, 0), (1, 1)}

/-- A151323(n): the number of `n`-step walks from `(0,0)` with steps in `steps` that stay in the
first quadrant. -/
def a (n : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin n => steps).filter (fun s =>
    ∀ k ≤ n, 0 ≤ (∑ i : Fin n with i.val < k, s i).1 ∧
      0 ≤ (∑ i : Fin n with i.val < k, s i).2)).card

open PowerSeries in
theorem main :
    (1 + 2 * X * PowerSeries.mk (fun n => (a n : ℚ))) ^ 4 * (1 - 6 * X) = 1 + 2 * X ∧
    (∀ n : ℕ, 2 ≤ n →
      ((n : ℤ) + 1) * a n - 2 * (2 * n + 1) * a (n - 1) - 12 * ((n : ℤ) - 1) * a (n - 2) = 0) := by
  sorry

end OMA.S_oeis_a151323
