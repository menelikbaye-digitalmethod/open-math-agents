import Mathlib

/-!
# A Riemannian metric on the plane such that the intersection of every two discs is a disc, again

Source: https://mathoverflow.net/questions/285611
Credit: @pankajarm

What is stated: the linear version of the question (is there a Hilbert space or a Banach space in
which the intersection of every two open discs is either empty or an open disc) is answered by a
characterisation: a real normed space `E` has this property if and only if its dimension is at most
one. So the answer is yes, but only for the line (and the zero space); no Hilbert or Banach space
of dimension two or more has the property. In the Lean statement the left side says: for all centres
`x y` and all positive radii `r s`, the set `ball x r ∩ ball y s` is empty or equals `ball z t` for
some centre `z` and positive radius `t`; the right side says `Module.rank ℝ E ≤ 1`.
Reading choices: a disc is an open metric ball of positive radius for the norm distance; spaces are
real normed spaces (completeness is not needed, so the statement covers all Banach and Hilbert
spaces over the reals, and every real normed space of dimension at most one is complete anyway).
The zero space is counted as having the property (its only disc is the whole space).
Asks left out: the first part of the question, about Riemannian metrics on the plane or on a
two dimensional manifold, is not covered.
How it is settled: proved in the proof file. In dimension at most one discs are intervals. In
dimension two or more one finds unit vectors `a q` with `‖a + q‖ < 2` and `‖a - q‖ < 2` (using a
norming functional when a first choice fails), and then `ball 0 1 ∩ ball a 1` is nonempty and is
not a disc.
-/

namespace OMA.S_mo_285611

theorem main : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E],
    (∀ (x y : E) (r s : ℝ), 0 < r → 0 < s →
      (Metric.ball x r ∩ Metric.ball y s = ∅ ∨
        ∃ (z : E) (t : ℝ), 0 < t ∧ Metric.ball x r ∩ Metric.ball y s = Metric.ball z t)) ↔
    Module.rank ℝ E ≤ 1 := by sorry

end OMA.S_mo_285611
