import Mathlib

/-!
# Existence of partitions of the unit sphere into hypercube vertex sets

Source: https://mathoverflow.net/questions/52062
Credit: @harryxo

For which positive integers $n$ can the unit sphere in Euclidean $n$-space be partitioned
into isometric images of the vertex set with coordinates $±1/√n$?

Formalization notes:
* The cube is the finite set of vertices in the question, and the sphere has the ambient
  Euclidean metric.
* A family is represented by a set of sets with pairwise disjoint distinct members and
  union equal to the unit sphere. Each member is the image under an ambient isometric
  equivalence, as requested.
* The statement gives existence for every positive dimension. The question also expresses
  interest in computable constructions. Existence is the mathematical claim stated here.
-/

namespace OMA.S_mo_52062

noncomputable def cube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i = (Real.sqrt n)⁻¹ ∨ x i = -(Real.sqrt n)⁻¹}

theorem main : ∀ n : ℕ, 0 < n →
    ∃ parts : Set (Set (EuclideanSpace ℝ (Fin n))),
      Set.PairwiseDisjoint parts id ∧
      ⋃₀ parts = Metric.sphere 0 1 ∧
      ∀ s ∈ parts, ∃ f : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n),
        s = f '' cube n := by
  sorry

end OMA.S_mo_52062
