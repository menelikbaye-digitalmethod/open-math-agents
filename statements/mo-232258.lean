import Mathlib

/-!
# Harborth's conjecture for polyhedra: convex polyhedra with integer edge lengths

Source: https://mathoverflow.net/questions/232258
Credit: @rynkatze (formalization written with Claude Code, model claude-opus-5-5)

The question (Seonhwa Kim) proposes a variant of Harborth's conjecture for Steinitz's theorem:
every polyhedral graph can be realized as a Euclidean convex polyhedron in which all edge lengths are
integers. A comment records that this is an open question according to Ziegler's Lectures on
Polytopes (and that the answer is yes for simplicial polytopes).

What is formalized. A polyhedral graph is a 3-connected planar graph; by Steinitz's theorem these
are exactly the edge graphs (1-skeleta) of 3-dimensional convex polytopes. Mathlib has no notion of
planarity, so we use Steinitz's characterization: the statement says that the edge graph of every
3-dimensional convex polytope is also the edge graph of a 3-dimensional convex polytope all of whose
edges have integer length. This is equivalent to the question.

Conventions.
* A 3-dimensional convex polytope is the convex hull of a finite set `S` of points of `ℝ³` whose
  affine span is the whole space. Its vertices are the extreme points of the hull (a subset of `S`),
  and two distinct vertices `u, v` are adjacent when the segment `[u, v]` is an exposed face of the
  hull, i.e. an edge of the polytope.
* The two edge graphs are compared up to graph isomorphism.
* The length of an edge `[u, v]` is the Euclidean distance `dist u v`; it is required to be an
  integer, as in the question (rational lengths would be equivalent, by scaling).
-/

namespace OMA.S_mo_232258

open Set

/-- The edge graph (1-skeleton) of the polytope `convexHull ℝ S`: its vertices are the extreme
points of the hull, and two distinct vertices are adjacent when the segment between them is an
exposed face of the hull. -/
def edgeGraph (S : Set (EuclideanSpace ℝ (Fin 3))) :
    SimpleGraph (Set.extremePoints ℝ (convexHull ℝ S)) where
  Adj u v := u ≠ v ∧ IsExposed ℝ (convexHull ℝ S) (segment ℝ (u : EuclideanSpace ℝ (Fin 3)) v)
  symm := ⟨fun u v (h : u ≠ v ∧ IsExposed ℝ (convexHull ℝ S)
      (segment ℝ (u : EuclideanSpace ℝ (Fin 3)) v)) => ⟨h.1.symm, by rw [segment_symm]; exact h.2⟩⟩
  loopless := ⟨fun u (h : u ≠ u ∧ _) => h.1 rfl⟩

/-- `S` spans a 3-dimensional convex polytope: it is finite and its affine span is all of `ℝ³`. -/
def IsPolytope3 (S : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  S.Finite ∧ affineSpan ℝ S = ⊤

/-- Every 3-dimensional convex polytope has a combinatorially equivalent one (same edge graph up to
isomorphism) in which every edge has integer length. -/
theorem main : ∀ S : Set (EuclideanSpace ℝ (Fin 3)), IsPolytope3 S →
    ∃ T : Set (EuclideanSpace ℝ (Fin 3)), IsPolytope3 T ∧ Nonempty (edgeGraph S ≃g edgeGraph T) ∧
      ∀ u v, (edgeGraph T).Adj u v → ∃ k : ℤ, dist (u : EuclideanSpace ℝ (Fin 3)) v = k := by
  sorry

end OMA.S_mo_232258
