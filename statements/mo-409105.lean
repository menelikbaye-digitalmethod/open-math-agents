import Mathlib

/-!
# Which convex subsets of a normed space are intersections of balls?

Source: https://mathoverflow.net/questions/409105
Credit: @yhay81

For a subset `A` of a normed space `V`, the question defines `O(A)` as the intersection of all
closed balls containing `A`, and asks which sets lie in the range of `O`. An answer shows that
in a Hilbert space every closed bounded convex set `A` satisfies `A = O(A)`. A comment on that
answer says this fails for non-Euclidean norms: in `ℝ²` with the norm
`‖(x, y)‖ = max (|x|, |y|)`, the closed convex set `A = {(x, y) | |x| + |y| ≤ 1}` (the unit
ball of the `L¹` norm) has `O(A)` equal to the unit ball of the max norm.

Stated here: that claim of the comment. The plane is `Fin 2 → ℝ`, whose norm in Mathlib is
the max norm `‖v‖ = max (|v 0|, |v 1|)`, and `O(A)` is written as the set of points lying in
every closed ball `closedBall x r` that contains `A` (for the bounded set `A` this is the
question's `⋂ₓ closedBall x (r_A x)`, since `r_A x` is the least admissible radius at `x`).

Not stated here: the Hilbert space result of the answer, the question's guesses about segments
in other planar norms, and the general characterization the question asks for.
-/

namespace OMA.S_mo_409105

/-- In `ℝ²` with the max norm, the intersection of all closed balls containing the unit ball
of the `L¹` norm is the unit ball of the max norm. -/
theorem main :
    {y : Fin 2 → ℝ | ∀ (x : Fin 2 → ℝ) (r : ℝ),
        {a : Fin 2 → ℝ | |a 0| + |a 1| ≤ 1} ⊆ Metric.closedBall x r →
          y ∈ Metric.closedBall x r} =
      Metric.closedBall (0 : Fin 2 → ℝ) 1 := by
  sorry

end OMA.S_mo_409105
