import Mathlib

/-!
# Half-angle formulas for a quadrilateral
For a convex quadrilateral with sides `a, b, c, d`, semiperimeter `s` and opposite angles
`alpha` and `gamma`, the question states the generalized half-angle formulas
`a d sin^2(alpha/2) + b c cos^2(gamma/2) = (s-a)(s-d)` and
`b c sin^2(gamma/2) + a d cos^2(alpha/2) = (s-b)(s-c)`.
This file formalizes exactly these two planar identities for four points `A, B, C, D` of the
Euclidean plane taken as the quadrilateral `ABCD` (sides `a = AB`, `b = BC`, `c = CD`, `d = DA`,
`alpha` the angle at `A`, `gamma` the angle at `C`), without assuming convexity (a slightly more
general statement). The spherical generalization asked for in the question is not formalized.

Source: https://mathoverflow.net/questions/391404

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_391404

open EuclideanGeometry

theorem main : ∀ A B C D : EuclideanSpace ℝ (Fin 2),
    (dist A B * dist D A * Real.sin (∠ D A B / 2) ^ 2 + dist B C * dist C D * Real.cos (∠ B C D / 2) ^ 2
      = ((dist A B + dist B C + dist C D + dist D A) / 2 - dist A B) *
        ((dist A B + dist B C + dist C D + dist D A) / 2 - dist D A)) ∧
    (dist B C * dist C D * Real.sin (∠ B C D / 2) ^ 2 + dist A B * dist D A * Real.cos (∠ D A B / 2) ^ 2
      = ((dist A B + dist B C + dist C D + dist D A) / 2 - dist B C) *
        ((dist A B + dist B C + dist C D + dist D A) / 2 - dist C D)) := by sorry

end OMA.S_mo_391404
