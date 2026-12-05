import Mathlib

/-!
# A variant of the Borsuk problem based on least width

Source: https://mathoverflow.net/questions/384904
-- Credit: @max-otc

Question: can every planar convex region with least width 1 be partitioned into 4 convex
pieces such that every piece has least width at least 1/2?

The least width of a convex region is the least distance between any pair of parallel lines
that touch the region. The theorem states the affirmative answer to the question.

Conventions:
* The plane is `EuclideanSpace ℝ (Fin 2)`.
* For a unit vector `u`, the distance between the two parallel supporting lines of `K` with
  normal `u` is `sup_{x ∈ K} ⟪u, x⟫ - inf_{x ∈ K} ⟪u, x⟫`. The least width is the infimum
  of this quantity over all unit vectors `u`.
* A convex region is a compact convex set. Having least width 1 forces it to have nonempty
  interior.
* A partition into 4 convex pieces is a family of 4 compact convex sets whose union is the
  region and whose interiors are pairwise disjoint (adjacent pieces may share boundary
  points). Having least width at least 1/2 forces each piece to have nonempty interior.

The follow-up questions in the source's remarks (higher dimensions, a general fraction `f`,
and the diameter version) are not part of this statement.
-/

namespace OMA.S_mo_384904

/-- The width of `K` in the direction `u`: for a unit vector `u`, the distance between the two
parallel supporting lines of `K` that are orthogonal to `u`. -/
noncomputable def directionalWidth (K : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sSup ((fun x => inner ℝ u x) '' K) - sInf ((fun x => inner ℝ u x) '' K)

/-- The least width of `K`: the infimum of its directional widths over all unit vectors. -/
noncomputable def leastWidth (K : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  sInf (directionalWidth K '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)

/-- Every planar convex region with least width 1 can be partitioned into 4 convex pieces,
each of least width at least 1/2. -/
theorem main :
    ∀ K : Set (EuclideanSpace ℝ (Fin 2)),
      IsCompact K → Convex ℝ K → leastWidth K = 1 →
        ∃ P : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)),
          (∀ i, IsCompact (P i) ∧ Convex ℝ (P i)) ∧
          (⋃ i, P i) = K ∧
          Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))) ∧
          (∀ i, (1 / 2 : ℝ) ≤ leastWidth (P i)) := by
  sorry

end OMA.S_mo_384904
