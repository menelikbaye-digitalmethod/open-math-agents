import Mathlib

/-!
# Discrete gradient ascent cycles
Source: https://mathoverflow.net/questions/47849

A function `f(x, y)` is given on the square `[0, n]^2` and a walk moves on the integer
lattice points. From the current point it looks at the `f`-values of the three adjacent
lattice points other than the one it arrived from; if one is uniquely highest it steps there,
and on a tie it takes the clockwise-most option (here: right turn, then straight, then left
turn, relative to the arrival direction). Assumptions on `f`:
(a) `f` has a unique maximum, at a point `m` in the interior of the search range;
(b) the gradient of `f` vanishes only at the maximum;
(c) the level curves of `f` are strictly convex.

Question 1 asks whether the two conclusions are correct: if the ascent walk falls into a
cycle, then (1) the cycle is a `1 x 1` cycle around the boundary of one square cell of the
lattice, and (2) the maximum lies in the same row (horizontal strip `j <= y <= j + 1`) or the
same column (vertical strip `i <= x <= i + 1`) as that cell. That is the statement `main`:
for every walk obeying the step rule (staying in the square) which returns to a state
(previous point, current point) after `p > 0` steps, the set of points visited from then on is
exactly the four corners of one cell, and `m` lies in its row or column.

Formalization choices: `f` is taken as a function on the whole plane `ℝ × ℝ` and (a), (b), (c)
are imposed on the whole plane ((b) as: `f` is differentiable and its derivative is nonzero
away from `m`; (c) as: every superlevel set `{q | c <= f q}` is strictly convex). This only
strengthens the hypotheses, so `main` is implied by the claim on `[0, n]^2`. Lattice
neighbours outside the square are not considered. Question 2 (higher dimensions) is left out.

Sanity check: for `f = -((x - a)^2 + (y - b)^2)` with generic `a, b`, simulation shows every
cycle is the cell containing `(a, b)`, consistent with the claim; for tilted ellipses
simulation finds longer cycles, so the expected answer is no.
-/

namespace OMA.S_mo_47849

/-- The four lattice directions. -/
def dirs : List (ℤ × ℤ) := [(1, 0), (0, 1), (-1, 0), (0, -1)]

/-- A lattice point as a point of the plane. -/
def toR (p : ℤ × ℤ) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

/-- The lattice point lies in the search range `[0, n]^2`. -/
def inBox (n : ℕ) (p : ℤ × ℤ) : Prop := 0 ≤ p.1 ∧ p.1 ≤ n ∧ 0 ≤ p.2 ∧ p.2 ≤ n

/-- Tie-break rank of candidate `c` when arriving at `cur` from `prev`:
right turn (clockwise-most) 2, straight on 1, left turn 0. -/
def cwRank (prev cur c : ℤ × ℤ) : ℕ :=
  if c - cur = ((cur - prev).2, -(cur - prev).1) then 2
  else if c - cur = cur - prev then 1 else 0

/-- One step of the ascent walk, on states `(previous point, current point)`: the new point is
an in-range neighbour of the current point, not the previous point, and beats every other such
candidate in `f`-value, ties being broken by the clockwise rank. -/
def IsStep (n : ℕ) (f : ℝ × ℝ → ℝ) (s t : (ℤ × ℤ) × (ℤ × ℤ)) : Prop :=
  t.1 = s.2 ∧ t.2 - s.2 ∈ dirs ∧ t.2 ≠ s.1 ∧ inBox n t.2 ∧
    ∀ d ∈ dirs, s.2 + d ≠ s.1 → s.2 + d ≠ t.2 → inBox n (s.2 + d) →
      f (toR (s.2 + d)) < f (toR t.2) ∨
        (f (toR (s.2 + d)) = f (toR t.2) ∧ cwRank s.1 s.2 (s.2 + d) < cwRank s.1 s.2 t.2)

theorem main : ∀ (n : ℕ) (f : ℝ × ℝ → ℝ) (m : ℝ × ℝ),
    (0 < m.1 ∧ m.1 < n ∧ 0 < m.2 ∧ m.2 < n) →
    (∀ q, q ≠ m → f q < f m) →
    Differentiable ℝ f →
    (∀ q, q ≠ m → fderiv ℝ f q ≠ 0) →
    (∀ c : ℝ, StrictConvex ℝ {q : ℝ × ℝ | c ≤ f q}) →
    ∀ w : ℕ → (ℤ × ℤ) × (ℤ × ℤ),
      (w 0).2 - (w 0).1 ∈ dirs →
      (∀ k, IsStep n f (w k) (w (k + 1))) →
      ∀ k₀ p : ℕ, 0 < p → w (k₀ + p) = w k₀ →
        ∃ i j : ℤ,
          {x | ∃ k, k₀ ≤ k ∧ x = (w k).2} = {(i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)} ∧
          (((j : ℝ) ≤ m.2 ∧ m.2 ≤ j + 1) ∨ ((i : ℝ) ≤ m.1 ∧ m.1 ≤ i + 1)) := by
  sorry

end OMA.S_mo_47849
