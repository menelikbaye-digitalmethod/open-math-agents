import Mathlib

/-!
# Dissecting a square into congruent convex polygons

Source: https://arxiv.org/abs/2001.03289
Credit: @max-otc

Conjecture: if the unit square is dissected into n congruent convex polygons with n odd and n ≥ 3, then the tile is a rectangle.
Conventions: the plane is `EuclideanSpace ℝ (Fin 2)`. Tiles are images of one convex polygon P under isometries (reflections allowed). A dissection means the union of the tiles is the square and the interiors of distinct tiles are disjoint. A convex polygon is the convex hull of a finite set with nonempty interior. A rectangle is an isometric image of [0,w]×[0,h] with w,h > 0.
-/

namespace OMA.S_arxiv_2001_03289

/-- The plane with its Euclidean metric. -/
abbrev E := EuclideanSpace ℝ (Fin 2)

/-- The closed axis-parallel box [0,w]×[0,h]. -/
def box (w h : ℝ) : Set E :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ w ∧ 0 ≤ x 1 ∧ x 1 ≤ h}

/-- A convex polygon: convex hull of a finite set, with nonempty interior. -/
def IsConvexPolygon (P : Set E) : Prop :=
  (∃ S : Finset E, P = convexHull ℝ (S : Set E)) ∧ (interior P).Nonempty

/-- A rectangle: the image of a box with positive sides under an isometry. -/
def IsRectangle (P : Set E) : Prop :=
  ∃ (g : E ≃ᵢ E) (w h : ℝ), 0 < w ∧ 0 < h ∧ P = g '' box w h

theorem main : ∀ n : ℕ, Odd n → 3 ≤ n → ∀ P : Set E, IsConvexPolygon P →
    (∃ f : Fin n → (E ≃ᵢ E),
      (⋃ i, (f i) '' P) = box 1 1 ∧
      ∀ i j, i ≠ j → Disjoint (interior ((f i) '' P)) (interior ((f j) '' P))) →
    IsRectangle P := by
  sorry

end OMA.S_arxiv_2001_03289
