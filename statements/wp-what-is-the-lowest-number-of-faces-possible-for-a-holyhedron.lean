import Mathlib

/-!
# What is the lowest number of faces possible for a holyhedron?

Source: https://en.wikipedia.org/wiki/holyhedron
Credit: @geoffreybyers

The page's hatnote records the open question: "What is the lowest number of
faces possible for a holyhedron?" and defines a holyhedron as "a type of
3-dimensional geometric body: a polyhedron each of whose faces contains at
least one polygon-shaped hole, and whose holes' boundaries share no point
with each other or the face's boundary." (The term was coined by David W.
Wilson in 1997. John H. Conway's original question, quoted on the page, asks
for a polyhedron in Euclidean three-space with finitely many plane faces,
each a closed connected subset of the relevant plane whose relative interior
in that plane is multiply connected.)

The source gives no conjectured value: the History section only records
constructions, with 78 585 627 (Vinson 1999), 492 (Hatch 2003) and 476
(Jaff 2026) faces. So, per the usual convention for value questions whose
source states no answer, `main` states that the lowest number is well
defined: there is a unique `k` that is a lower bound for the face count of
every holyhedron and is attained by some holyhedron. A proof of `main`
identifies that number.

Conventions, faithful to the page's definition:
* Space is `Fin 3 -> ℝ` (Euclidean three-space).
* A face is a closed, connected subset of an affine plane which contains at
  least one polygonal hole; the holes of a face have pairwise disjoint
  boundaries, and every hole boundary is disjoint from the face's boundary
  (all in the plane). A hole is a bounded connected component of the
  complement of the face in the plane whose boundary is a simple closed
  polygonal chain (at least three sides) - the standard reading of
  "polygon-shaped"; the boundedness clause excludes the unbounded exterior
  component, whose boundary can be polygonal as well.
* A holyhedron is a finite set of such faces which is the boundary of a
  compact, closed, connected solid with nonempty interior (the "3-dimensional
  geometric body" of the definition).
-/

namespace OMA.S_wp_what_is_the_lowest_number_of_faces_possible_for_a_holyhedron

/-- Euclidean three-space. -/
abbrev E : Type := Fin 3 -> ℝ

/-- Closure of `s` in the affine subspace `p` (affine subspaces are closed,
so this is just the ambient closure intersected with `p`). -/
def closureIn (p : AffineSubspace ℝ E) (s : Set E) : Set E :=
  closure s ∩ p

/-- Interior of `s` in the affine subspace `p` (subspace topology). -/
def interiorIn (p : AffineSubspace ℝ E) (s : Set E) : Set E :=
  { x : E | x ∈ p ∧ ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ U ∩ p ⊆ s }

/-- Boundary of `s` inside the affine subspace `p`. -/
def frontierIn (p : AffineSubspace ℝ E) (s : Set E) : Set E :=
  closureIn p s \ interiorIn p s

/-- `s` is closed in the affine subspace `p`. -/
def IsClosedIn (p : AffineSubspace ℝ E) (s : Set E) : Prop :=
  s ⊆ p ∧ s = closureIn p s

/-- `s` is connected in the affine subspace `p`. Connectedness is absolute,
so this is just ambient connectedness of `s` viewed inside `p`. -/
def IsConnectedIn (p : AffineSubspace ℝ E) (s : Set E) : Prop :=
  IsConnected (s ∩ p)

/-- `c` is a (maximal) connected component of `t`. -/
def IsComponentOf (t : Set E) (c : Set E) : Prop :=
  IsConnected c ∧ c ⊆ t ∧
    ∀ d : Set E, IsConnected d -> d ⊆ t -> c ⊆ d -> d = c

/-- The closed polygonal chain through the first `n` vertices of `v`
(cyclically: vertex `i` is joined to vertex `(i + 1) % n`). -/
def polygonalChain (n : ℕ) (v : ℕ -> E) : Set E :=
  ⋃ i ∈ Finset.range n, segment ℝ (v i) (v ((i + 1) % n))

/-- `v 0, ..., v (n - 1)` form a simple closed polygonal chain: at least
three vertices, pairwise distinct, and non-consecutive edges disjoint. -/
def isSimpleClosedChain (n : ℕ) (v : ℕ -> E) : Prop :=
  3 ≤ n ∧
    (∀ i j, i ∈ Finset.range n -> j ∈ Finset.range n -> i ≠ j -> v i ≠ v j) ∧
    ∀ i j, i ∈ Finset.range n -> j ∈ Finset.range n -> i ≠ j ->
      (i + 1) % n ≠ j -> j + 1 % n ≠ i ->
      Disjoint (segment ℝ (v i) (v ((i + 1) % n))) (segment ℝ (v j) (v ((j + 1) % n)))

/-- `c` is a polygonal hole of the face `s` in the plane `p`: `c` is a
bounded connected component of `p \ s` (in the plane) whose boundary in the
plane is a simple closed polygonal chain. -/
def IsPolygonalHole (p : AffineSubspace ℝ E) (s : Set E) (c : Set E) : Prop :=
  IsComponentOf (p \ s) c ∧
  (∃ (M : ℝ), c ⊆ Metric.closedBall (0 : E) M) ∧
  ∃ (n : ℕ) (v : ℕ -> E),
    (∀ i, i ∈ Finset.range n -> v i ∈ p) ∧
    isSimpleClosedChain n v ∧
    frontierIn p c = polygonalChain n v

/-- A face of a holyhedron: a closed, connected subset of an affine plane
which contains at least one polygonal hole, whose holes' boundaries are
pairwise disjoint and disjoint from the face's boundary. -/
structure Face where
  plane : AffineSubspace ℝ E
  set : Set E
  inPlane : set ⊆ plane
  closed : IsClosedIn plane set
  connected : IsConnectedIn plane set
  hasHole : ∃ c, IsPolygonalHole plane set c
  holesDisjoint :
    ∀ c c', IsPolygonalHole plane set c -> IsPolygonalHole plane set c' -> c ≠ c' ->
      frontierIn plane c ∩ frontierIn plane c' = ∅
  holesFromBorder :
    ∀ c, IsPolygonalHole plane set c ->
      frontierIn plane c ∩ frontierIn plane set = ∅

/-- A holyhedron: a finite set of faces (each as in `Face`) which is the
boundary of a compact, closed, connected solid with nonempty interior. -/
structure Holyhedron where
  faces : Finset Face
  body : ∃ (K : Set E),
    IsClosed K ∧ IsCompact K ∧ (interior K).Nonempty ∧ IsConnected K ∧
      frontier K = ⋃ f ∈ faces, f.set

/-- The lowest number of faces possible for a holyhedron: the infimum of
the face counts of holyhedra (a natural number: the infimum of a set of
naturals). -/
noncomputable def lowestFaces : ℕ :=
  sInf { k : ℕ | ∃ P : Holyhedron, P.faces.card = k }

/-- The open problem: the lowest number of faces possible for a holyhedron
is well defined - there is a unique `k` that is a lower bound for the face
count of every holyhedron and is attained by some holyhedron. -/
theorem main :
    ∃! (k : ℕ),
      (∀ P : Holyhedron, k ≤ P.faces.card) ∧ (∃ P : Holyhedron, P.faces.card = k) := by
  sorry

end OMA.S_wp_what_is_the_lowest_number_of_faces_possible_for_a_holyhedron
