import Mathlib

/-!
# Two convex polygons tiling the plane, each used infinitely often: how many sides?

Source: https://mathoverflow.net/questions/382345
-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

Question (RavenclawPrefect, MathOverflow 382345, 2021). If two convex polygons together tile the
plane, how many sides can one of them have? The asker lists conditions on the tiling, from weakest
to strongest: (1) there is at least one copy of each tile; (2) at least `k` copies of each tile;
(3) infinitely many copies of each tile; (4) every tile borders a tile of the other type; (5) the
tiling is `2`-isohedral. The largest possible number of sides under these conditions is a weakly
decreasing sequence `∞, ∞, ?, ?, 18`: a regular `N`-gon surrounded by wedges of congruent isosceles
triangles meets (1) and (2) for every `N`, and a `2`-isohedral tiling by regular `18`-gons and kites
is largest for (5). The asker knows only that the two missing values are at least `18`.

Formalized here: whether the third value is finite. `main` states that there is `N` such that
whenever two convex polygons tile the plane with infinitely many copies of each, both have at most
`N` sides. A disproof is, for every `N`, a pair of convex polygons, one with more than `N` sides,
that tile the plane with infinitely many copies of each.

Conventions:
* The plane is `EuclideanSpace ℝ (Fin 2)`. A convex polygon with `n` sides is the convex hull of
  `n ≥ 3` distinct points none of which lies in the convex hull of the others; these points are its
  vertices, and the polygon is compact with nonempty interior.
* Copies are images under isometries of the plane (`≃ᵢ`), so reflected copies are allowed. A tiling
  has countably many tiles, indexed by `ℕ`, each labelled as a copy of the first or of the second
  polygon; the tiles cover the plane and have pairwise disjoint interiors. Since the tiles have
  nonempty interiors, distinct indices give distinct tiles.
* By the symmetry of the two labels, bounding the number of sides of the first polygon bounds both.
-/

namespace OMA.S_mo_382345

/-- `P` is a convex polygon with `n` sides: the convex hull of `n ≥ 3` distinct points, none of
which lies in the convex hull of the others. -/
def IsConvexPolygon (n : ℕ) (P : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  3 ≤ n ∧ ∃ v : Fin n → EuclideanSpace ℝ (Fin 2), Function.Injective v ∧
    (∀ i, v i ∉ convexHull ℝ (v '' {j | j ≠ i})) ∧ P = convexHull ℝ (Set.range v)

/-- Copies of `P` and `Q` tile the plane with infinitely many copies of each: tile `i` is the image
of `P` (when `b i` holds) or of `Q` (otherwise) under the isometry `f i`; the tiles cover the plane
and have pairwise disjoint interiors. -/
def TilesInfinitelyOften (P Q : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ (b : ℕ → Bool) (f : ℕ → EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)),
    (⋃ i, f i '' cond (b i) P Q) = Set.univ ∧
    (∀ i j, i ≠ j →
      Disjoint (interior (f i '' cond (b i) P Q)) (interior (f j '' cond (b j) P Q))) ∧
    {i | b i = true}.Infinite ∧ {i | b i = false}.Infinite

/-- There is a bound `N` on the number of sides of a convex polygon that tiles the plane together
with a second convex polygon, with infinitely many copies of each. -/
theorem main :
    ∃ N : ℕ, ∀ (n m : ℕ) (P Q : Set (EuclideanSpace ℝ (Fin 2))),
      IsConvexPolygon n P → IsConvexPolygon m Q → TilesInfinitelyOften P Q → n ≤ N := by
  sorry

end OMA.S_mo_382345
