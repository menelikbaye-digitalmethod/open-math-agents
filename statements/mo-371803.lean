import Mathlib

/-!
# Rubber-band graph embedding under gravity

Source: https://mathoverflow.net/questions/371803
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

Let `G` be a simple 3-connected plane graph with the vertices of its outer face pinned to the
`xy`-plane. Each edge is an ideal rubber band, and each internal node carries a weight
proportional to its degree, pulled down by gravity, so that the network sags into the halfspace
`z ≤ 0`: a Tutte embedding with degree weights pulling in the `-z` direction. The source asks
(Q1) whether this degree-weighted representation has been studied, which is a request for
references and not part of `main`, and (Q2) whether every node of `G` is on the convex hull of
the network in equilibrium. `main` states the affirmative answer to Q2.

Conventions.
* The graph is a simple graph `G` on `Fin n`. It is 3-connected: it has at least 4 vertices, and
  deleting any set of at most 2 vertices leaves a connected graph.
* The plane graph is given by a straight-line drawing `q` in `ℝ²`: distinct vertices are drawn
  at distinct points, no vertex lies on an edge other than at its endpoints, and two distinct edges
  meet only at a common endpoint. By Fáry's theorem every plane graph has such a drawing with the
  same faces.
* The outer face is drawn as a convex polygon around the drawing: the boundary of the convex hull
  of the drawn vertices is covered by drawn edges. Then the outer face is the outside of that
  hull, and its vertices are exactly the vertices drawn on the boundary of the hull; these are the
  pinned vertices, and every other vertex is internal. By Tutte's theorem every 3-connected plane
  graph has such a drawing of its outer face. This is the setting of a Tutte embedding, which the
  source names: the outer face is pinned as a convex polygon (with a non-convex pinning the
  rubber-band drawing need not even be planar). Restricting to convex pinnings only weakens the
  claim `main`, so a counterexample in this setting is a counterexample in any wider reading.
* Pinned vertices sit at their drawn positions in the `xy`-plane of `ℝ³`, `(q v, 0)`. The positions
  of the other nodes are arbitrary.
* An ideal rubber band pulls each endpoint towards the other with force equal to the vector between
  them (zero rest length, unit stiffness). The weight of an internal node `v` is `c · deg v` for a
  constant `c > 0`, pulling in the `-z` direction. Equilibrium: for every internal node `v`,
  `∑_{w ∼ v} (p w - p v) = (0, 0, c · deg v)`.
* "On the convex hull of the network" is read as lying on the boundary of the convex hull of the
  positions of all nodes, `p v ∈ frontier (convexHull ℝ (range p))`. This is the weakest reading:
  it is implied by being a vertex of the hull.
-/

namespace OMA.S_mo_371803

open Set

/-- The point `(x, y, 0)` of `ℝ³` above the point `x` of `ℝ²`. -/
noncomputable def lift (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 0, x 1, 0]

/-- The unit vector `(0, 0, 1)`. -/
noncomputable def up : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1

/-- `G` is 3-connected. -/
def IsThreeConnected {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  4 ≤ n ∧ ∀ S : Finset (Fin n), S.card ≤ 2 → (G.induce ((S : Set (Fin n))ᶜ)).Connected

/-- `q` is a straight-line drawing of `G` without crossings. -/
def IsPlaneDrawing {n : ℕ} (G : SimpleGraph (Fin n)) (q : Fin n → EuclideanSpace ℝ (Fin 2)) :
    Prop :=
  Function.Injective q ∧
  (∀ a b w, G.Adj a b → q w ∈ segment ℝ (q a) (q b) → w = a ∨ w = b) ∧
  ∀ a b c d, G.Adj a b → G.Adj c d → s(a, b) ≠ s(c, d) →
    ∀ x ∈ segment ℝ (q a) (q b), x ∈ segment ℝ (q c) (q d) →
      ∃ v, (v = a ∨ v = b) ∧ (v = c ∨ v = d) ∧ x = q v

/-- The boundary of the convex hull of the drawing is covered by drawn edges, so the outer face
is drawn as a convex polygon around the drawing. -/
def OuterFaceConvex {n : ℕ} (G : SimpleGraph (Fin n)) (q : Fin n → EuclideanSpace ℝ (Fin 2)) :
    Prop :=
  frontier (convexHull ℝ (range q)) ⊆ ⋃ (a : Fin n) (b : Fin n) (_ : G.Adj a b), segment ℝ (q a) (q b)

/-- The vertex `v` is on the outer face: it is drawn on the boundary of the convex hull. -/
def IsOuter {n : ℕ} (q : Fin n → EuclideanSpace ℝ (Fin 2)) (v : Fin n) : Prop :=
  q v ∈ frontier (convexHull ℝ (range q))

/-- Q2: in equilibrium, every node lies on the boundary of the convex hull of the network. -/
theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (q : Fin n → EuclideanSpace ℝ (Fin 2)) (c : ℝ) (p : Fin n → EuclideanSpace ℝ (Fin 3)),
      IsThreeConnected G → IsPlaneDrawing G q → OuterFaceConvex G q → 0 < c →
      (∀ v, IsOuter q v → p v = lift (q v)) →
      (∀ v, ¬ IsOuter q v → ∑ w ∈ G.neighborFinset v, (p w - p v) = (c * G.degree v) • up) →
      ∀ v, p v ∈ frontier (convexHull ℝ (range p)) := by
  sorry

end OMA.S_mo_371803
