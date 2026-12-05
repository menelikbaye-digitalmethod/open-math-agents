import Mathlib

/-!
# Cliques of mutually farthest points on convex surfaces

Source: https://mathoverflow.net/questions/511494 (Nandakumar R, 2026-05-21; CC BY-SA).
Credit: @Toolbloxindex

For each natural number at least four, the claim asks for a three-dimensional convex body with a
set of that many boundary points, where each of the other points in the set is farthest from
each given point in the intrinsic distance on the boundary. The question is “Given a $k$>=4, can we always find a $C$ which has maximal geodesic $k$-clique?”

Conventions: The ambient space is `EuclideanSpace ℝ (Fin 3)`. A convex body is a compact
real-convex set with nonempty interior, and its surface is the subtype given by `frontier`.
Intrinsic distance is the infimum of Euclidean lengths of continuous `Path`s in that
subtype, with length given by `eVariationOn` on the whole unit interval and values in
`ENNReal`. A `Finset` of cardinality `k : ℕ` represents the clique. For each distinct pair
in the clique, the distance from the first point to any boundary point is at most the
distance to the second point. This allows ties with additional farthest points.

Not stated here: The sphere and tentative bipyramid examples, the suggested diameter
condition, the guesses about four points and higher dimensions, the nonconvex variant,
the cited result for a single source point, and the proposed constructions and
upper-bound argument in the comments.
-/

namespace OMA.S_mo_511494

/-- Intrinsic boundary distance, computed by taking the infimum of the Euclidean lengths
of continuous boundary paths between the two points. -/
noncomputable def surfaceEDist {C : Set (EuclideanSpace ℝ (Fin 3))}
    (p q : frontier C) : ENNReal :=
  sInf (Set.range fun γ : Path p q => eVariationOn (fun t : unitInterval => γ t) Set.univ)

theorem main : ∀ k : ℕ, (4 ≤ k →
    ∃ C : Set (EuclideanSpace ℝ (Fin 3)),
      IsCompact C ∧ Convex ℝ C ∧ (interior C).Nonempty ∧
      ∃ clique : Finset (frontier C), clique.card = k ∧
        ∀ p : frontier C, (p ∈ clique →
          ∀ q : frontier C, ((q ∈ clique ∧ q ≠ p) →
            ∀ r : frontier C, surfaceEDist p r ≤ surfaceEDist p q))) := by
  sorry

end OMA.S_mo_511494
