import Mathlib

/-!
# A136289: pennies added at generation n

Source: https://oeis.org/A136289

%N: Start with three pennies touching each other on a tabletop. In each generation, add
pennies subject to the rule that a penny can be placed only when (at least) two pennies are
already in position to determine its position; sequence gives number of pennies added at
generation n. Offset 0, data 3, 3, 6, 9, 9, 12, 15, 15, 18, 21, 21, 24, ...

The four conjectured formulas of the entry, stated together:
* Conjecture: a(n) = a(n-3) + 6, implying g.f. 3*(1+x^2)/((1-x)^2*(1+x+x^2)).
  (R. J. Mathar, Apr 15 2008)
* Conjecture: a(n) = 2n + 1 + ((n+2) mod 3). (Wesley Ivan Hurt, Jul 07 2013)
* Conjecture: a(n) = 3*floor(2*n/3) + 3. (Jon E. Schoenfield, Jul 30 2015)
* Conjecture: a(n) = 2*(n+1+sin(2*(n+1)*Pi/3)/sqrt(3)). (Wesley Ivan Hurt, Sep 27 2017)
The entry records an argument of Charlie Neder (Jun 22 2018) that the formulas are correct.

Formalization notes.
* Take the penny diameter as unit. Pennies sit at points of the triangular lattice, written in
  axial coordinates: `(x, y)` is `x * u + y * w` with `u`, `w` unit vectors at 60 degrees.
  The three starting pennies are `(0,0)`, `(1,0)`, `(0,1)`. Two pennies touch exactly when
  their points are lattice neighbours (`nbrs`).
* A new penny is determined by two placed pennies when it touches both. Inductively all
  pennies are lattice points: two lattice points at distance at most 2 (the only distances
  that leave room for a penny touching both) are at distance 1, sqrt 3 or 2, and in each case
  the points at distance 1 from both are lattice points adjacent to both. Distinct lattice
  points never overlap. So generation `n+1` consists of the free lattice points with at least
  two lattice neighbours among the pennies placed in generations `0..n` (`placed n`).
* `a 0` counts the three starting pennies, `a (n+1)` the pennies added in generation `n+1`.
  The recurrence is stated for `n >= 3` (the range where `a (n-3)` is a term). The g.f. is
  stated as the power series identity `A(x) * (1-x)^2 * (1+x+x^2) = 3 * (1+x^2)` over `ℤ`.
-/

namespace OMA.S_oeis_a136289

open PowerSeries

/-- The six lattice points whose pennies touch a penny at `c`. -/
def nbrs (c : ℤ × ℤ) : List (ℤ × ℤ) :=
  [(c.1 + 1, c.2), (c.1 - 1, c.2), (c.1, c.2 + 1), (c.1, c.2 - 1),
    (c.1 + 1, c.2 - 1), (c.1 - 1, c.2 + 1)]

/-- All pennies placed in generations `0, ..., n`. -/
def placed : ℕ → Finset (ℤ × ℤ)
  | 0 => {(0, 0), (1, 0), (0, 1)}
  | n + 1 => placed n ∪ ((placed n).biUnion (fun c => (nbrs c).toFinset)).filter
      (fun d => d ∉ placed n ∧ 2 ≤ (nbrs d).countP (fun e => decide (e ∈ placed n)))

/-- A136289: the number of pennies added at generation `n`. -/
def a : ℕ → ℕ
  | 0 => (placed 0).card
  | n + 1 => (placed (n + 1) \ placed n).card

theorem main :
    (∀ n : ℕ, 3 ≤ n → a n = a (n - 3) + 6) ∧
    (PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) ^ 2 * (1 + X + X ^ 2)) =
      3 * (1 + X ^ 2)) ∧
    (∀ n : ℕ, a n = 2 * n + 1 + (n + 2) % 3) ∧
    (∀ n : ℕ, (a n : ℤ) = 3 * ⌊(2 * n : ℝ) / 3⌋ + 3) ∧
    (∀ n : ℕ, (a n : ℝ) =
      2 * ((n : ℝ) + 1 + Real.sin (2 * ((n : ℝ) + 1) * Real.pi / 3) / Real.sqrt 3)) := by
  sorry

end OMA.S_oeis_a136289
