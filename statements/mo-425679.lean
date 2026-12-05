import Mathlib

/-!
# Discontinuity of the projection in Shapiro's deleted-product argument

Source: https://mathoverflow.net/questions/425679

Gregory Arone asks whether Shapiro's map β in the proof of Lemma 2.1 is
discontinuous at the displayed pair of points of the standard 2-simplex.
The map keeps the barycentric coordinates of p that strictly exceed the
corresponding coordinates of q and normalizes the retained coordinates.

Formalization notes:
* Points of the standard 2-simplex are nonnegative triples that sum to one.
  The deleted triangle product consists of ordered pairs of distinct such points.
* The map takes values in the ambient space of triples, with the same continuity
  criterion as for the simplex with its subspace topology.
* The denominator in β is positive on the deleted product. Distinct triples of
  equal sum have a coordinate where p exceeds q, and that coordinate of p is positive.
* The base pair is the pair in the question with perturbation parameter zero.
  The theorem states that β is discontinuous there in the deleted product topology.
-/

namespace OMA.S_mo_425679

def deletedTriangle : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  {pq | pq.1 ∈ stdSimplex ℝ (Fin 3) ∧ pq.2 ∈ stdSimplex ℝ (Fin 3) ∧ pq.1 ≠ pq.2}

noncomputable def beta (pq : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : Fin 3 → ℝ :=
  let kept : Fin 3 → ℝ := fun i => if pq.2 i < pq.1 i then pq.1 i else 0
  fun i => kept i / ∑ j, kept j

noncomputable def p (ε : ℝ) : Fin 3 → ℝ := ![5 / 12, 1 / 3 + ε, 1 / 4 - ε]

noncomputable def q : Fin 3 → ℝ := ![1 / 4, 1 / 3, 5 / 12]

theorem main : ¬ ContinuousWithinAt beta deletedTriangle (p 0, q) := by
  sorry

end OMA.S_mo_425679
