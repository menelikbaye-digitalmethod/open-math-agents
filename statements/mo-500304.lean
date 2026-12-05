import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Is every geodesic net in a NPC ball a minimizer?
Source: https://mathoverflow.net/questions/500304

The ball is a closed Euclidean coordinate ball of arbitrary positive radius, centered at
zero by translation, with a smooth positive definite metric on a neighborhood. The connection
coefficients in these coordinates are specified by symmetry and metric compatibility.
Nonpositive sectional curvature is stated using the numerator of the sectional curvature
formula. Strict convexity is the boundary departure condition from the question, for
nonzero inward or tangent initial velocities.

Segments use regular parametrizations on `[0,1]` and satisfy the geodesic equation up to
reparametrization. At each interior vertex the sum of weighted outward unit tangents
vanishes. Agreement at the boundary means local equality of the vertices and of the
weighted traces of the edges. The two finite graphs can have different combinatorics.
Edge length uses the increment of a primitive of the continuous speed. By the fundamental
theorem of calculus this is its integral on `[0,1]`.
-/

namespace OMA.S_mo_500304

open Set
open scoped RealInnerProductSpace ContDiff

abbrev Coordinates (m : ℕ) := EuclideanSpace ℝ (Fin m)

section Coordinates

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

abbrev MetricCoefficients (X : Type*) := X → X → X → ℝ
abbrev ConnectionCoefficients (X : Type*) := X → X → X → X

noncomputable def directional {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X → Y) (x v : X) : Y :=
  deriv (fun t : ℝ => f (x + t • v)) 0

structure IsRiemannianOn (g : MetricCoefficients X) (C : ConnectionCoefficients X)
    (U : Set X) : Prop where
  smoothMetric : ContDiffOn ℝ ∞ (fun z : X × X × X => g z.1 z.2.1 z.2.2)
    {z | z.1 ∈ U}
  smoothConnection : ContDiffOn ℝ ∞ (fun z : X × X × X => C z.1 z.2.1 z.2.2)
    {z | z.1 ∈ U}
  bilinear : ∀ x ∈ U, IsBilinearMap ℝ (g x)
  symmetric : ∀ x ∈ U, ∀ u v, g x u v = g x v u
  positive : ∀ x ∈ U, ∀ u ≠ 0, 0 < g x u u
  torsionFree : ∀ x ∈ U, ∀ u v, C x u v = C x v u
  compatible : ∀ x ∈ U, ∀ h u v,
    directional (fun y => g y u v) x h = g x (C x h u) v + g x u (C x h v)

noncomputable def curvature (C : ConnectionCoefficients X) (x u v w : X) : X :=
  directional (fun y => C y v w) x u - directional (fun y => C y u w) x v +
    C x u (C x v w) - C x v (C x u w)

def Nonpositive (g : MetricCoefficients X) (C : ConnectionCoefficients X)
    (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ u v, g x (curvature C x u v v) u ≤ 0

def IsGeodesicOn (C : ConnectionCoefficients X) (γ : ℝ → X) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ContDiffAt ℝ 2 γ t ∧ deriv γ t ≠ 0 ∧
    ∃ k : ℝ, deriv (deriv γ) t + C (γ t) (deriv γ t) (deriv γ t) = k • deriv γ t

def StrictlyConvexBoundary (C : ConnectionCoefficients X) (r : ℝ) : Prop :=
  ∀ (γ : ℝ → X) (ε : ℝ), 0 < ε → IsGeodesicOn C γ (Ioo (-ε) ε) →
    ‖γ 0‖ = r → ⟪γ 0, deriv γ 0⟫ ≤ 0 →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∀ t ∈ Ioo 0 δ, ‖γ t‖ ≠ r

structure Edge (X : Type*) where
  path : ℝ → X
  weight : ℝ

def Edge.source (e : Edge X) : X := e.path 0

def Edge.target (e : Edge X) : X := e.path 1

def Edge.trace (e : Edge X) : Set X := e.path '' Icc 0 1

noncomputable def speed (g : MetricCoefficients X) (γ : ℝ → X) (t : ℝ) : ℝ :=
  Real.sqrt (g (γ t) (deriv γ t) (deriv γ t))

noncomputable def integralOnUnitInterval (f : ℝ → ℝ) : ℝ :=
  sSup {a | ∃ F : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (f t) t) ∧ a = F 1 - F 0}

noncomputable def Edge.length (g : MetricCoefficients X) (e : Edge X) : ℝ :=
  e.weight * integralOnUnitInterval (speed g e.path)

noncomputable def Edge.force (g : MetricCoefficients X) (e : Edge X) (x : X) : X := by
  classical
  exact
    (if x = e.source then (e.weight / speed g e.path 0) • deriv e.path 0 else 0) -
    (if x = e.target then (e.weight / speed g e.path 1) • deriv e.path 1 else 0)

structure Graph (X : Type*) where
  vertices : Finset X
  edges : List (Edge X)

def Graph.IsNet (G : Graph X) (g : MetricCoefficients X)
    (C : ConnectionCoefficients X) (r : ℝ) : Prop :=
  (∀ x ∈ G.vertices, ‖x‖ ≤ r) ∧
  G.edges.Pairwise (fun e f => e.trace ≠ f.trace) ∧
  (∀ e ∈ G.edges, 0 < e.weight ∧ e.source ≠ e.target ∧
    e.source ∈ G.vertices ∧ e.target ∈ G.vertices ∧
    e.trace ⊆ Metric.closedBall (0 : X) r ∧ IsGeodesicOn C e.path (Icc 0 1)) ∧
  ∀ x ∈ G.vertices, ‖x‖ < r → (G.edges.map fun e => e.force g x).sum = 0

noncomputable def Graph.length (g : MetricCoefficients X) (G : Graph X) : ℝ :=
  (G.edges.map fun e => e.length g).sum

noncomputable def Graph.restrictEdges (G : Graph X) (U : Set X) : Multiset (Set X × ℝ) := by
  classical
  exact ↑((G.edges.map fun e => (e.trace ∩ U, e.weight)).filter fun q => q.1.Nonempty :
    List (Set X × ℝ))

def Graph.AgreeNearBoundary (G H : Graph X) (r : ℝ) : Prop :=
  ∀ x : X, ‖x‖ = r → ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    (↑G.vertices : Set X) ∩ U = (↑H.vertices : Set X) ∩ U ∧
    G.restrictEdges U = H.restrictEdges U

end Coordinates

theorem main :
    ∀ (m : ℕ) (r : ℝ), 0 < r →
      ∀ (U : Set (Coordinates m)), IsOpen U → Metric.closedBall 0 r ⊆ U →
      ∀ (g : MetricCoefficients (Coordinates m)) (C : ConnectionCoefficients (Coordinates m)),
        IsRiemannianOn g C U → Nonpositive g C (Metric.closedBall 0 r) →
        StrictlyConvexBoundary C r →
        ∀ G H : Graph (Coordinates m),
          G.IsNet g C r → H.IsNet g C r → G.AgreeNearBoundary H r →
          G.length g ≤ H.length g := by sorry

end OMA.S_mo_500304
