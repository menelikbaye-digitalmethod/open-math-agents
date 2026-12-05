import Mathlib

/-!
Source: https://mathoverflow.net/questions/381781

A zonogon is a centrally symmetric convex polygon. We read the first question: is there a convex
region of the plane (a convex subset of `ℝ × ℝ` with nonempty interior) which is not a zonogon but
is the union of finitely many zonogons whose interiors are pairwise disjoint? A convex polygon is
the convex hull of a finite set with nonempty interior, and a set `P` is centrally symmetric when
some point `c` has `2 • c - x ∈ P` for every `x ∈ P`. The variant with non-convex pieces, asked
second, is not covered here.
-/

namespace OMA.S_mo_381781

/-- A convex polygon: the convex hull of finitely many points, with nonempty interior. -/
def IsConvexPolygon (P : Set (ℝ × ℝ)) : Prop :=
  ∃ S : Finset (ℝ × ℝ), P = convexHull ℝ (S : Set (ℝ × ℝ)) ∧ (interior P).Nonempty

/-- `P` is invariant under the point reflection `x ↦ 2 • c - x` for some center `c`. -/
def IsCentrallySymmetric (P : Set (ℝ × ℝ)) : Prop :=
  ∃ c : ℝ × ℝ, ∀ x ∈ P, (2 : ℝ) • c - x ∈ P

/-- A zonogon: a centrally symmetric convex polygon. -/
def IsZonogon (P : Set (ℝ × ℝ)) : Prop :=
  IsConvexPolygon P ∧ IsCentrallySymmetric P

theorem main : ∃ P : Set (ℝ × ℝ), Convex ℝ P ∧ (interior P).Nonempty ∧ ¬ IsZonogon P ∧
    ∃ (n : ℕ) (Q : Fin n → Set (ℝ × ℝ)), (∀ i, IsZonogon (Q i)) ∧ (⋃ i, Q i) = P ∧
      Pairwise fun i j => Disjoint (interior (Q i)) (interior (Q j)) := by sorry

end OMA.S_mo_381781
