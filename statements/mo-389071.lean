import Mathlib

/-!
# Polyhedron - sphere intersection

Source: https://mathoverflow.net/questions/389071
Credit: @yhay81

Let `P ⊆ ℝ³` be a convex polyhedron and `v` a vertex of `P`. The question asks for a short
proof that a sphere centered at `v` with small enough radius meets `P` in a convex spherical
polygon. A comment suggests the definition of a convex spherical polygon as a finite intersection
of closed hemispheres, under which the claim follows from the fact that a convex polyhedron is a
finite intersection of closed half-spaces.

Stated here with that definition. The polyhedron is `P = {x | ⟪a i, x⟫ ≤ b i for all i}` for
finitely many half-spaces indexed by `Fin m`. For every point `v` of `P` (in particular every
vertex) there is `ε > 0` such that for every radius `0 < r < ε` the intersection of `P` with the
sphere of center `v` and radius `r` equals the intersection of that sphere with the half-spaces
`{x | ⟪a i, x - v⟫ ≤ 0}`, one for each constraint `i` that is tight at `v`. Each of these
half-spaces is bounded by a plane through the center `v`, so it meets the sphere in a closed
hemisphere (or in the whole sphere when `a i = 0`).
-/

namespace OMA.S_mo_389071

/-- Near a point `v` of a convex polyhedron, the polyhedron meets every small sphere centered at
`v` in the intersection of that sphere with the half-spaces through `v` given by the constraints
tight at `v`. -/
theorem main :
    ∀ (m : ℕ) (a : Fin m → EuclideanSpace ℝ (Fin 3)) (b : Fin m → ℝ)
      (v : EuclideanSpace ℝ (Fin 3)), (∀ i, inner ℝ (a i) v ≤ b i) →
      ∃ ε > 0, ∀ r : ℝ, 0 < r → r < ε →
        {x | ∀ i, inner ℝ (a i) x ≤ b i} ∩ Metric.sphere v r =
          Metric.sphere v r ∩
            ⋂ i ∈ {i | inner ℝ (a i) v = b i}, {x | inner ℝ (a i) (x - v) ≤ 0} := by
  sorry

end OMA.S_mo_389071
