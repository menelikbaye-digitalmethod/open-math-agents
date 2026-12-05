import Mathlib

/-!
# A399918: The Nieuwland number of the regular tetrahedron

Source: https://oeis.org/A399918
Definition and conjecture: https://arxiv.org/html/2609.10788v1#S1, equation (2)
Credit: @zepedroc
-/

namespace OMA.S_oeis_a399918

open scoped Matrix

/-- Four vertices of a regular tetrahedron centered at the origin. Every edge has
length `√8`. The Nieuwland number is invariant under uniform rescaling. -/
def tetrahedronVertex : Fin 4 → Fin 3 → ℝ :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

/-- Positive scales at which the translated inner shadow of the scaled tetrahedron
is contained in the open interior of the outer shadow of the original tetrahedron.
Each projection matrix has two orthonormal rows. Both projections and the planar
translation can be chosen independently for each scale. -/
def feasibleScales : Set ℝ :=
  {r | 0 < r ∧
    ∃ (inner outer : Matrix (Fin 2) (Fin 3) ℝ) (offset : Fin 2 → ℝ),
      inner * inner.transpose = 1 ∧
      outer * outer.transpose = 1 ∧
      convexHull ℝ (Set.range fun i => inner *ᵥ (r • tetrahedronVertex i) + offset) ⊆
        interior (convexHull ℝ (Set.range fun i => outer *ᵥ tetrahedronVertex i))}

/-- A399918 states that the listed constant is the Nieuwland number of the tetrahedron.
In equation (2) of the cited paper this is `ν(Tetrahedron) = √6 / (1 + √2)`.
The Nieuwland number is the supremum of the feasible positive scales. The use of
`IsLUB` expresses the supremum without requiring the limiting scale to be feasible. -/
theorem main : IsLUB feasibleScales (Real.sqrt 6 / (1 + Real.sqrt 2)) := by
  sorry

end OMA.S_oeis_a399918
