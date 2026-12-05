import Mathlib

/-!
# Decomposing a complete geometric graph on 8 vertices into 5 planar star forests

Source: https://mathoverflow.net/questions/461726

The post asks: I would like to see if it is possible to decompose a complete geometric graph on
8 vertices into 5 planar star-forests. (The rest of the post asks for programming help to search
for such a decomposition; it states no further claim.)

Conventions and reading choices.

* A complete geometric graph on 8 vertices is given by 8 points `p 0, ..., p 7` of the plane
  `ℝ × ℝ` in general position (no three of them collinear, `GeneralPosition`, as usual for
  geometric graphs), together with the 28 straight segments joining all pairs of these points.
* A decomposition into 5 parts is a family `G 0, ..., G 4` of simple graphs on `Fin 8` such that
  every pair `i ≠ j` is an edge of exactly one `G k`. A part may be empty, so this also covers
  decompositions into fewer than 5 star forests; this makes no difference here, because already
  as an abstract graph `K_8` is not a union of 4 star forests (its star arboricity is 5).
* A graph is a star forest (`IsStarForest`) if each of its connected components is a star, that
  is, has a vertex (its centre) lying on every edge of the component. An isolated vertex is a
  trivial star.
* A part is planar, that is plane or non-crossing (`IsPlane`), if its edges, drawn as the straight
  segments between the points `p i`, do not cross: two edges of the part without a common endpoint
  have disjoint segments. Two edges with a common endpoint meet only in that endpoint, because no
  three points are collinear. Edges of different parts are allowed to cross.
* The question does not fix the point set, so `is it possible` is read as an existence claim: there
  are 8 points in general position whose complete geometric graph can be decomposed into 5 planar
  star forests. This affirmative claim is what is stated below.
  Remark, not formalised here: the reading for every set of 8 points in general position would be
  false. For 8 points in convex position no decomposition into 5 (or even 6) plane star forests
  exists, 7 are needed (Pach, Saghafian and Schnider prove that n - 1 are needed for n points in
  convex position; an exhaustive search over the 28 edges confirms the case n = 8).
-/

namespace OMA.S_mo_461726

/-- The 8 points are in general position: no three distinct indices give collinear points.
(This also forces the 8 points to be pairwise distinct.) -/
def GeneralPosition (p : Fin 8 → ℝ × ℝ) : Prop :=
  ∀ i j k : Fin 8, i ≠ j → i ≠ k → j ≠ k → ¬ Collinear ℝ ({p i, p j, p k} : Set (ℝ × ℝ))

/-- A graph is a star forest if every connected component is a star: some vertex `c` of the
component lies on every edge of the component. -/
def IsStarForest (H : SimpleGraph (Fin 8)) : Prop :=
  ∀ C : H.ConnectedComponent, ∃ c ∈ C.supp, ∀ u ∈ C.supp, ∀ w ∈ C.supp, H.Adj u w → u = c ∨ w = c

/-- The graph `H`, drawn with straight segments on the points `p`, is plane (non-crossing):
two edges of `H` that have no common endpoint have disjoint segments. -/
def IsPlane (p : Fin 8 → ℝ × ℝ) (H : SimpleGraph (Fin 8)) : Prop :=
  ∀ a b c d : Fin 8, H.Adj a b → H.Adj c d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    Disjoint (segment ℝ (p a) (p b)) (segment ℝ (p c) (p d))

/-- There are 8 points in general position such that the complete geometric graph on them is
decomposed into 5 parts `G 0, ..., G 4` (each pair `i ≠ j` is an edge of exactly one part), each
part being a plane star forest. -/
theorem main :
    ∃ p : Fin 8 → ℝ × ℝ, GeneralPosition p ∧
      ∃ G : Fin 5 → SimpleGraph (Fin 8),
        (∀ i j : Fin 8, i ≠ j → ∃! k, (G k).Adj i j) ∧
        ∀ k, IsStarForest (G k) ∧ IsPlane p (G k) := by
  sorry

end OMA.S_mo_461726
