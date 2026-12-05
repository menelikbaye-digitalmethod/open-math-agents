import Mathlib

/-!
# Vertex bounds for generalized triangulations of even-dimensional manifolds

Source: Jonathan Spreer and Lucy Tobin, https://arxiv.org/abs/2401.11152v2
Credit: @romechenko

Conjecture 5.1. We use the PL manifold setting of §2 and §6. For a closed
triangulation, the manifold condition is encoded by the absence of nonidentity
self-identifications of faces and by all vertex links being PL spheres
(Theorem 2.2 and Definition 6.1).
-/

namespace OMA.S_arxiv_2401_11152

abbrev Occurrence (d n : ℕ) := Fin n × Fin (d + 1)
abbrev Coords (d : ℕ) := Fin (d + 1) → ℝ

/-- A ridge is indexed by its simplex and omitted vertex. -/
structure ClosedTriangulation (d n : ℕ) where
  partner : Equiv.Perm (Occurrence d n)
  vertexPerm : Occurrence d n → Equiv.Perm (Fin (d + 1))
  partner_involution : Function.Involutive partner
  partner_ne : ∀ a, partner a ≠ a
  perm_omitted : ∀ a, vertexPerm a a.2 = (partner a).2
  perm_reverse : ∀ a, vertexPerm (partner a) = (vertexPerm a).symm

namespace ClosedTriangulation

variable {d n : ℕ}

def vertexStep (T : ClosedTriangulation d n) (a b : Occurrence d n) : Prop :=
  ∃ i : Fin (d + 1), a.2 ≠ i ∧
    b = ((T.partner (a.1, i)).1, T.vertexPerm (a.1, i) a.2)

abbrev vertexClasses (T : ClosedTriangulation d n) :=
  Quotient (Relation.EqvGen.setoid T.vertexStep)

def ridgeStep (T : ClosedTriangulation d n) (a b : Fin n × stdSimplex ℝ (Fin (d + 1))) :
    Prop :=
  ∃ i : Fin (d + 1), a.2.val i = 0 ∧ b.1 = (T.partner (a.1, i)).1 ∧
    ∀ j, b.2.val (T.vertexPerm (a.1, i) j) = a.2.val j

/-- A nonidentity return map of a face moves some barycentric point within
that face. The support of the point specifies its minimal face. -/
def HasNoFaceReversal (T : ClosedTriangulation d n) : Prop :=
  ∀ (s : Fin n) (x y : stdSimplex ℝ (Fin (d + 1))),
    (∀ j, x.val j = 0 ↔ y.val j = 0) →
    Relation.EqvGen T.ridgeStep (s, x) (s, y) → x = y

def linkSimplex (v : Fin (d + 1)) : Set (Coords d) :=
  {x ∈ stdSimplex ℝ (Fin (d + 1)) | x v = 0}

def sphereBoundary (d : ℕ) : Set (Coords d) :=
  {x ∈ stdSimplex ℝ (Fin (d + 1)) | ∃ j, x j = 0}

/-- The copies making up the link at the vertex represented by `v`. -/
structure LinkPoint (T : ClosedTriangulation d n) (v : Occurrence d n) where
  corner : Occurrence d n
  sameVertex : Relation.EqvGen T.vertexStep v corner
  coords : Coords d
  onSimplex : coords ∈ linkSimplex corner.2

def linkStep {T : ClosedTriangulation d n} {v : Occurrence d n}
    (x y : LinkPoint T v) : Prop :=
  ∃ i : Fin (d + 1), x.corner.2 ≠ i ∧ x.coords i = 0 ∧
    y.corner = ((T.partner (x.corner.1, i)).1, T.vertexPerm (x.corner.1, i) x.corner.2) ∧
    ∀ j, y.coords (T.vertexPerm (x.corner.1, i) j) = x.coords j

/-- A bijection from the glued link to the boundary of a standard simplex,
affine on finitely many polytopes covering each constituent simplex.
This polyhedral description of a PL homeomorphism uses convex pieces, which
can be subdivided into simplices by taking a common refinement. -/
def HasPLSphereLink (T : ClosedTriangulation d n) (v : Occurrence d n) : Prop :=
  ∃ f : LinkPoint T v → Coords d,
    Set.range f = sphereBoundary d ∧
    (∀ x y, f x = f y ↔ Relation.EqvGen linkStep x y) ∧
    ∀ (a : Occurrence d n) (ha : Relation.EqvGen T.vertexStep v a),
      ∃ pieces : Finset (Finset (Coords d)),
        (∀ x ∈ linkSimplex a.2, ∃ piece ∈ pieces, x ∈ convexHull ℝ (piece : Set (Coords d))) ∧
        ∀ piece ∈ pieces, ∃ A : AffineMap ℝ (Coords d) (Coords d),
          convexHull ℝ (piece : Set (Coords d)) ⊆ linkSimplex a.2 ∧
          ∀ (x : Coords d) (hx : x ∈ linkSimplex a.2),
            x ∈ convexHull ℝ (piece : Set (Coords d)) → f ⟨a, ha, x, hx⟩ = A x

def dualStep (T : ClosedTriangulation d n) (a b : Fin n) : Prop :=
  ∃ i : Fin (d + 1), b = (T.partner (a, i)).1

end ClosedTriangulation

theorem main :
    ∀ d n : ℕ, 0 < d → Even d → 0 < n →
      ∀ T : ClosedTriangulation d n,
        (∀ a b, Relation.EqvGen T.dualStep a b) →
        T.HasNoFaceReversal →
        (∀ v, T.HasPLSphereLink v) →
        2 * Nat.card T.vertexClasses ≤ n + 2 * d := by
  sorry

end OMA.S_arxiv_2401_11152
