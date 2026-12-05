import Mathlib

/-!
# Components of the set of points at intermediate distance from a compact set

Source: https://mathoverflow.net/questions/416423 (CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

The question: suppose `K` is a compact subset of `R^m` (`m > 1`), and `0 < r < R` are fixed
numbers. Let `A` be the set of points having a distance `< R` and `> r` from `K`. If `K` and its
complement are connected, is it possible that `A` has an infinite number of components? (A
follow-up asks which extra conditions on `K` would exclude this; it is not formalized. The
question has no answer on the source page.)

`main` states the affirmative answer: such `m`, `K`, `r`, `R` exist. A disproof would show that `A`
always has finitely many components under these hypotheses.

Formalization notes.
* `R^m` is Euclidean space `EuclideanSpace ℝ (Fin m)`, and the distance from a point to `K` is
  `Metric.infDist`.
* `K` is compact and connected (in particular nonempty), and its complement is connected.
* The components of `A` are the connected components of `A` with the subspace topology; there
  are infinitely many when the type `ConnectedComponents A` is infinite.
-/

namespace OMA.S_mo_416423

/-- There are `m > 1`, a compact connected `K ⊆ ℝᵐ` with connected complement, and `0 < r < R`,
such that `{x | r < dist(x, K) < R}` has infinitely many connected components. -/
theorem main : ∃ (m : ℕ) (K : Set (EuclideanSpace ℝ (Fin m))) (r R : ℝ),
    1 < m ∧ IsCompact K ∧ IsConnected K ∧ IsConnected Kᶜ ∧ 0 < r ∧ r < R ∧
    Infinite (ConnectedComponents
      {x : EuclideanSpace ℝ (Fin m) | r < Metric.infDist x K ∧ Metric.infDist x K < R}) := by
  sorry

end OMA.S_mo_416423
