import Mathlib

/-!
# Effect of Covering Radius on Shortest Vector

Source: https://mathoverflow.net/questions/98322 (CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

The question: for even integral lattices in dimension at least 4, does a covering radius strictly
less than `sqrt 2` imply that there is a vector of norm 2, also called a root? (The asker notes
that this is false in dimensions 2 and 3, and false in dimension 4 and above for covering radius
exactly `sqrt 2`; he reports knowing the answer to be yes from a complete finite list and asks
for a lemma that shows it directly. The question has no answer on the source page.)

`main` states the affirmative answer.

Formalization notes.
* A lattice is a discrete subgroup of Euclidean space `R^n` that spans it (Mathlib's `IsZLattice`).
* Norm is used in the sense of lattice theory, the value `<v, v>` of the quadratic form; the
  question's own examples (Gram matrices with diagonal entries 4 for lattices without roots)
  confirm this. Even means that `<v, v>` is an even integer for every lattice vector, which
  implies that the lattice is integral. A root is a lattice vector with `<v, v> = 2`.
* The covering radius is the supremum over points `x` of the distance from `x` to the lattice, an
  ordinary Euclidean distance. That it is strictly less than `sqrt 2` is expressed by a radius
  `r < sqrt 2` such that every point is within distance `r` of a lattice vector.
-/

namespace OMA.S_mo_98322

/-- An even lattice of dimension at least 4 with covering radius less than `√2` contains a vector
`v` with inner product `<v, v> = 2`. -/
theorem main : ∀ (n : ℕ), 4 ≤ n →
    ∀ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L],
      (∀ v ∈ L, ∃ k : ℤ, @inner ℝ _ _ v v = 2 * (k : ℝ)) →
      (∃ r : ℝ, r < Real.sqrt 2 ∧ ∀ x : EuclideanSpace ℝ (Fin n), ∃ v ∈ L, dist x v ≤ r) →
      ∃ v ∈ L, @inner ℝ _ _ v v = 2 := by
  sorry

end OMA.S_mo_98322
