import Mathlib

/-!
# Does the $n$-gonal billiards conjecture follow from the $m$-gonal conjecture when $m > n$?

Source: https://mathoverflow.net/questions/118393
Credit: @CrimsonSithria

For $n \ge 3$, the $n$-gonal billiards conjecture is the statement that every convex
$n$-gon admits a periodic billiard trajectory. It is open for every $n$, including
obtuse triangles. The MathOverflow question asks whether the $n$-gonal conjecture
follows from the $m$-gonal conjecture whenever $m > n$; the asker notes that the
$3$-gonal conjecture follows from the $4$-gonal one by reflecting a triangle across
its longest side, but that the argument breaks down in general.

Formalisation choices:

* A convex `n`-gon is given by its cyclically ordered vertices `v : ZMod n → ℝ²`.
  `IsConvexPolygonVertices v` says the vertices are distinct and every consecutive
  pair `(v i, v (i + 1))` spans an edge of the convex hull, witnessed by all other
  vertices lying strictly in one common open half-plane of the edge line. This forces
  the given order to be the cyclic boundary order.
* A periodic billiard trajectory with `m` bounces is a periodic sequence of bounce
  points, each in the relative interior of some edge, with consecutive bounces never
  on the same edge. In a strictly convex polygon a chord between two points of one
  edge lies on that edge, so this rules out degenerate edge-sliding or vanishing
  segments exactly as in the classical theory.
* The reflection law is stated in pure vector form: the unit outgoing direction is the
  reflection of the unit incoming direction across the edge line, i.e. the tangential
  component is preserved and the normal component reversed. Zero-length segments are
  impossible because consecutive bounce points differ.
-/

namespace OMA.S_mo_118393

open scoped RealInnerProductSpace

/-- The Euclidean plane. -/
abbrev Pl := EuclideanSpace ℝ (Fin 2)

/-- The `z`-coordinate of the cross product of two plane vectors. -/
noncomputable def cross (a b : Pl) : ℝ := a 0 * b 1 - a 1 * b 0

/-- `v : ZMod n → Pl` are the vertices of a strictly convex `n`-gon in cyclic order:
they are distinct, and for every consecutive pair `(v i, v (i + 1))` all other vertices
lie strictly in one common open half-plane of the line through the pair, so each such
pair spans an edge of the convex hull. -/
def IsConvexPolygonVertices {n : ℕ} (v : ZMod n → Pl) : Prop :=
  Function.Injective v ∧
  ∀ i : ZMod n,
    (∀ j : ZMod n, j ≠ i → j ≠ i + 1 → cross (v (i + 1) - v i) (v j - v i) ≠ 0) ∧
    ∀ j k : ZMod n, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
      0 < cross (v (i + 1) - v i) (v j - v i) * cross (v (i + 1) - v i) (v k - v i)

/-- `q` lies in the relative interior of edge `i` of the polygon, strictly between
its endpoints. -/
def OnEdgeInterior {n : ℕ} (v : ZMod n → Pl) (i : ZMod n) (q : Pl) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ q = v i + t • (v (i + 1) - v i)

/-- The reflection of the vector `u` across the line spanned by the nonzero vector `d`:
the component parallel to `d` is preserved and the orthogonal component reversed. -/
noncomputable def reflectAcross (d u : Pl) : Pl :=
  (2 * ⟪u, d⟫ / ⟪d, d⟫) • d - u

/-- `q` is a periodic billiard trajectory with `m` bounces in the polygon `v`: an
`m`-periodic sequence of bounce points, each in the interior of some edge, consecutive
bounces never on the same edge, obeying the billiard reflection law at every bounce. -/
structure IsPeriodicBilliardTrajectory {n : ℕ} (v : ZMod n → Pl) (m : ℕ) (q : ℕ → Pl) :
    Prop where
  hm : 2 ≤ m
  periodic : ∀ j : ℕ, q (j + m) = q j
  bounce : ∀ j : ℕ, ∃ i : ZMod n, OnEdgeInterior v i (q j)
  noSameEdge : ∀ j : ℕ, ∀ i : ZMod n, OnEdgeInterior v i (q j) → ¬ OnEdgeInterior v i (q (j + 1))
  reflection : ∀ j : ℕ, ∀ i : ZMod n, OnEdgeInterior v i (q (j + 1)) →
    let d := v (i + 1) - v i
    let u := q (j + 1) - q j
    let w := q (j + 2) - q (j + 1)
    (‖w‖⁻¹) • w = reflectAcross d ((‖u‖⁻¹) • u)

/-- The `n`-gonal billiards conjecture: every convex `n`-gon admits a periodic billiard
trajectory. -/
def NGonalBilliardsConjecture (n : ℕ) : Prop :=
  ∀ v : ZMod n → Pl, IsConvexPolygonVertices v →
    ∃ m : ℕ, ∃ q : ℕ → Pl, IsPeriodicBilliardTrajectory v m q

/-- MathOverflow 118393, exactly as asked: for every `n` and every `m > n`, the
`n`-gonal billiards conjecture follows from the `m`-gonal billiards conjecture. -/
theorem main : ∀ n m : ℕ, 3 ≤ n → n < m →
    NGonalBilliardsConjecture m → NGonalBilliardsConjecture n := by
  sorry

end OMA.S_mo_118393
