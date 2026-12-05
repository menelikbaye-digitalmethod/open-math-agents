import Mathlib.Analysis.Convex.Basic
import Mathlib.Algebra.Order.Field.Basic

/-!
# Do the heights of an acute triangle intersect at a single point (in neutral geometry)?

Source: https://mathoverflow.net/questions/439317

We use the affine-metric coordinates for neutral planes from Pejas's
classification of Hilbert planes (Math. Ann. 143 (1961), 212–235,
https://doi.org/10.1007/BF01342979). In these coordinates the points
form a convex subset of the affine plane over an ordered field.
The perpendicularity form on line coefficients has diagonal entries
$1,1,k$, where the metric parameter $k$ is allowed to be zero or have
either sign. The coordinate field is arbitrary, including non-Archimedean
fields, and the point domain need not be the whole affine plane.

The point domain carries Tarski's two-dimensional neutral axioms, expressed
using affine betweenness and segment congruence. The coordinate form agrees
with geometric perpendicularity at a foot, expressed using two equidistant
points on the opposite line with that foot as their midpoint. Perpendicular
feet exist and are unique in a Hilbert plane.

The coordinate presentation is described in Pambuccian, Axiomatizations of
Hyperbolic and Absolute Geometries, section on H-planes. The neutral axioms
are those in https://geocoq.github.io/GeoCoq/html/GeoCoq.Axioms.tarski_axioms.html.

A triangle is acute exactly when each perpendicular foot lies strictly
between the endpoints of its opposite side. This criterion follows from the
exterior angle theorem applied to the right triangles at the feet. The
conclusion asks for a unique point of the original domain lying on all
three altitude lines.
-/

namespace OMA.S_mo_439317

/-- Affine interpolation from `a` to `b`. -/
def interpolate {K : Type*} [Field K] (a b : K × K) (t : K) : K × K :=
  ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2)

/-- The determinant of the displacements from `a` to `b` and `c`. -/
def orientation {K : Type*} [Field K] (a b c : K × K) : K :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Coefficients of the homogeneous line through the affine points `a` and `b`. -/
def lineCoefficients {K : Type*} [Field K] (a b : K × K) : K × K × K :=
  (a.2 - b.2, b.1 - a.1, a.1 * b.2 - a.2 * b.1)

/-- The perpendicularity form evaluated on two lines. -/
def linePairing {K : Type*} [Field K] (k : K) (a b c d : K × K) : K :=
  let u := lineCoefficients a b
  let v := lineCoefficients c d
  u.1 * v.1 + u.2.1 * v.2.1 + k * u.2.2 * v.2.2

/-- The linear equation for a line through `a` perpendicular to `bc`. -/
def AltitudeEquation {K : Type*} [Field K] (k : K) (a b c h : K × K) : Prop :=
  linePairing k a h b c = 0

/-- The perpendicular from `a` meets the open segment from `b` to `c`. -/
def HasInteriorFoot {K : Type*} [Field K] [LinearOrder K]
    (k : K) (a b c : K × K) : Prop :=
  ∃ t : K, 0 < t ∧ t < 1 ∧ AltitudeEquation k a b c (interpolate b c t)

/-- Non-strict betweenness in an affine chart, allowing either endpoint. -/
def Between {K : Type*} [Field K] [LinearOrder K] (a b c : K × K) : Prop :=
  ∃ t : K, 0 ≤ t ∧ t ≤ 1 ∧ b = interpolate a c t

/-- Tarski's neutral plane axioms using the affine chart for betweenness. -/
structure TarskiNeutral {K : Type*} [Field K] [LinearOrder K]
    (S : Set (K × K)) (cong : S → S → S → S → Prop) : Prop where
  congruence_reversal : ∀ a b, cong a b b a
  congruence_transitivity : ∀ a b c d e f, cong a b c d → cong a b e f → cong c d e f
  congruence_identity : ∀ a b c, cong a b c c → a = b
  segment_construction : ∀ a b c d : S, ∃ e : S, Between a.val b.val e.val ∧ cong b e c d
  five_segment : ∀ a a' b b' c c' d d' : S,
    cong a b a' b' → cong b c b' c' → cong a d a' d' → cong b d b' d' →
    Between a.val b.val c.val → Between a'.val b'.val c'.val → a ≠ b → cong c d c' d'
  betweenness_identity : ∀ a b : S, Between a.val b.val a.val → a = b
  inner_pasch : ∀ a b c p q : S, Between a.val p.val c.val → Between b.val q.val c.val →
    ∃ x : S, Between p.val x.val b.val ∧ Between q.val x.val a.val
  lower_dimension : ∃ a b c : S, orientation a.val b.val c.val ≠ 0
  upper_dimension : ∀ a b c p q : S, p ≠ q →
    cong a p a q → cong b p b q → cong c p c q → orientation a.val b.val c.val = 0

/-- A neutral plane in the affine-metric coordinates of its Pejas representation. -/
structure NeutralPlane (K : Type*) [Field K] [LinearOrder K] [IsOrderedRing K] where
  metric : K
  points : Set (K × K)
  convex : Convex K points
  congruent : points → points → points → points → Prop
  neutral : TarskiNeutral points congruent
  perpendicularity : ∀ a b c d : points,
    orientation a.val b.val c.val ≠ 0 → orientation b.val c.val d.val = 0 →
    (AltitudeEquation metric a.val b.val c.val d.val ↔
      ∃ p q : points,
        p ≠ q ∧ orientation b.val c.val p.val = 0 ∧ orientation b.val c.val q.val = 0 ∧
          Between p.val d.val q.val ∧ congruent p d d q ∧ congruent a p a q)
  perpendicularFoot : ∀ a ∈ points, ∀ b ∈ points, ∀ c ∈ points,
    orientation a b c ≠ 0 →
    ∃! d : K × K, d ∈ points ∧ orientation b c d = 0 ∧ AltitudeEquation metric a b c d

/-- Incidence with the line through the vertex and its perpendicular foot. -/
def OnAltitude {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    (G : NeutralPlane K) (a b c h : K × K) : Prop :=
  ∃ d ∈ G.points, orientation b c d = 0 ∧ AltitudeEquation G.metric a b c d ∧
    orientation a d h = 0

/-- The three altitudes of every acute triangle meet at a unique point of its neutral plane. -/
theorem main :
    ∀ (K : Type*) [Field K] [LinearOrder K] [IsOrderedRing K] (G : NeutralPlane K),
      ∀ a ∈ G.points, ∀ b ∈ G.points, ∀ c ∈ G.points,
        orientation a b c ≠ 0 →
        HasInteriorFoot G.metric a b c →
        HasInteriorFoot G.metric b c a →
        HasInteriorFoot G.metric c a b →
        ∃! h : K × K, h ∈ G.points ∧
          OnAltitude G a b c h ∧ OnAltitude G b c a h ∧ OnAltitude G c a b h := by
  sorry

end OMA.S_mo_439317
