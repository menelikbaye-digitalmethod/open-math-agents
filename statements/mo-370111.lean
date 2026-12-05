import Mathlib

/-!
# Perimeter points in triangle

Source: https://mathoverflow.net/questions/370111
Credit: @lightsmite

MathOverflow question (August 2020, edited 2025): "Let `ABC` denotes a triangle and `p(ABC)` denotes
its perimeter. We say two points `O₁` and `O₂` inside this triangle are perimeter points if there are
points `a`, `b` and `c` on the sides `BC`, `AC` and `AB` respectively, such that we have
`p(BO₁a) + p(aO₂C) = p(ABC)`, `p(CO₁b) + p(bO₂A) = p(ABC)`, `p(AO₁c) + p(cO₂B) = p(ABC)`.
My question is: Is it true that each triangle has perimeter points?"
(The later relaxation to the single condition `(*)` is not formalized.)

`main` states that the answer is yes.

Formalization notes:
* The plane is `EuclideanSpace ℝ (Fin 2)`; a triangle is three affinely independent points
  (a non-degenerate triangle), and `p(XYZ) = |XY| + |YZ| + |ZX|`, also for degenerate `XYZ`.
* "Inside this triangle" is the topological interior of the convex hull of `{A, B, C}`.
* "Two points" is read as two distinct points `O₁ ≠ O₂`. Without this requirement the question is
  much weaker: numerically a single interior point `O = O₁ = O₂` satisfies all three conditions in
  every triangle tested, while the source treats `O₁`, `O₂` as two points.
* "On the sides" means on the closed segments `BC`, `AC`, `AB` (endpoints allowed).
* Reading check: for each condition, `t ↦ p(BO₁a(t)) + p(a(t)O₂C)` with `a(t) = (1-t)B + tC` is
  continuous, so a point `a` exists iff `p(ABC)` lies between its minimum and maximum on `[0, 1]`.
  A numerical search with this criterion found distinct interior `O₁`, `O₂` satisfying all three
  conditions for the equilateral triangle, `(0,0),(3,0),(1,2)`, the right isosceles triangle and
  thin obtuse triangles such as `(0,0),(10,0),(9.9,0.3)` and `(0,0),(10,0),(5,0.1)`.
-/

namespace OMA.S_mo_370111

/-- The perimeter `p(XYZ) = |XY| + |YZ| + |ZX|` of the (possibly degenerate) triangle `XYZ`. -/
noncomputable def perim (X Y Z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dist X Y + dist Y Z + dist Z X

/-- Every non-degenerate triangle `ABC` has perimeter points: two distinct points `O₁`, `O₂` inside
it and points `a ∈ BC`, `b ∈ AC`, `c ∈ AB` with the three perimeter identities. -/
theorem main :
    ∀ A B C : EuclideanSpace ℝ (Fin 2), AffineIndependent ℝ ![A, B, C] →
      ∃ O₁ O₂ : EuclideanSpace ℝ (Fin 2),
        O₁ ∈ interior (convexHull ℝ {A, B, C}) ∧ O₂ ∈ interior (convexHull ℝ {A, B, C}) ∧
        O₁ ≠ O₂ ∧
        ∃ a ∈ segment ℝ B C, ∃ b ∈ segment ℝ A C, ∃ c ∈ segment ℝ A B,
          perim B O₁ a + perim a O₂ C = perim A B C ∧
          perim C O₁ b + perim b O₂ A = perim A B C ∧
          perim A O₁ c + perim c O₂ B = perim A B C := by
  sorry

end OMA.S_mo_370111
