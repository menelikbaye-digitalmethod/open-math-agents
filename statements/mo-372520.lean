import Mathlib

/-!
# Non constant delay differential equations

Source: https://mathoverflow.net/questions/372520
Problem by dionysos (MathOverflow; CC BY-SA 4.0).

Given a continuous `φ : [0, 1] → [0, 1]`, the post considers the equation (E) `y'(t) = y(φ(t))`.
It notes that the solutions form a finite dimensional space (by Ascoli), that this space is one
dimensional when `|φ(t)| ≤ t` (by the Picard method), and asks whether more can be said about the
dimension of the space of solutions.

We state the complete answer: for every continuous `φ : [0, 1] → [0, 1]` the space of solutions
is exactly one dimensional.

Conventions: a solution is a function `y : [0, 1] → ℝ` which at every `t` of `[0, 1]` has derivative
`y (φ t)` within `[0, 1]` (a one-sided derivative at the two endpoints); `Set.IccExtend` only serves
to view `y` as a function on `ℝ`, and the derivative within `[0, 1]` does not depend on the
extension. Such a `y` is automatically continuously differentiable. The solutions form a linear
subspace of `[0, 1] → ℝ`, so its dimension is the `finrank` of the span of the solution set.
-/

namespace OMA.S_mo_372520

/-- `y : [0, 1] → ℝ` solves `y'(t) = y(φ(t))` on `[0, 1]`: at every `t` of `[0, 1]` the function `y`
has derivative `y (φ t)` within `[0, 1]` (so the derivative is one-sided at the endpoints). -/
def IsSol (φ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) (y : Set.Icc (0 : ℝ) 1 → ℝ) : Prop :=
  ∀ t : Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt (Set.IccExtend zero_le_one y) (y (φ t)) (Set.Icc 0 1) t

theorem main :
    ∀ φ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1, Continuous φ →
      Module.finrank ℝ (Submodule.span ℝ {y : Set.Icc (0 : ℝ) 1 → ℝ | IsSol φ y}) = 1 := by
  sorry

end OMA.S_mo_372520
