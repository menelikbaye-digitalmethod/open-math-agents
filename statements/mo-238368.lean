import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.EMetricSpace.Diam

/-!
# Comparison of angles in Alexandrov space

Source: https://mathoverflow.net/questions/238368

The curvature bound κ is arbitrary and fixed. Comparison angles use the constant-curvature
κ model plane. A hinge consists of two positive-length unit-speed minimizing segments at p,
so the conclusion applies to all endpoints in the punctured ball and to all choices of
minimizing segments. The two lengths are independent.

The lower curvature condition uses the comparison-angle monotonicity formulation of CBB(κ).
The angle is the supremum of the comparison angles along equal-radius truncations. By
monotonicity these truncations are cofinal for the two-parameter angle limit. The data for
a finite-dimensional Alexandrov space retain finite Hausdorff dimension, expressed as
zero Hausdorff measure at some positive exponent, and include the angular triangle inequality and the finite nets of geodesic directions. These
last two fields express the standard angular pseudometric and compactness of its completed
space of directions for every finite-dimensional Alexandrov space. See §6D and §8.17 in
https://anton-petrunin.github.io/book/arXiv.pdf and Theorem 13.1 in
https://anton-petrunin.github.io/alexandrov/alexandrov-old.pdf.
-/

namespace OMA.S_mo_238368

open scoped ENNReal

/-- A nonconstant minimizing geodesic parametrized by arc length from its base point. -/
structure Segment (X : Type*) [MetricSpace X] (p : X) where
  length : ℝ
  positive : 0 < length
  point : ℝ → X
  start : point 0 = p
  dist_eq : ∀ s ∈ Set.Icc 0 length, ∀ t ∈ Set.Icc 0 length,
    dist (point s) (point t) = |s - t|

/-- The normalized sine function for the constant-curvature model, extended at zero. -/
noncomputable def modelFactor (κ t : ℝ) : ℝ :=
  if 0 < κ then Real.sinc (Real.sqrt κ * t)
  else if κ < 0 then dslope Real.sinh 0 (Real.sqrt (-κ) * t)
  else 1

/-- Squared sine of half the comparison angle, via the model half-angle law.
The adjacent sides are a and b, and the opposite side is c. -/
noncomputable def modelHalfAngleSq (κ a b c : ℝ) : ℝ :=
  let u := (c + a - b) / 2
  let v := (c + b - a) / 2
  (u / a) * (v / b) *
    (modelFactor κ u * modelFactor κ v / (modelFactor κ a * modelFactor κ b))

/-- The comparison angle opposite c, with positive adjacent side lengths a and b. -/
noncomputable def comparisonAngle (κ a b c : ℝ) : ℝ :=
  Real.arccos (1 - 2 * modelHalfAngleSq κ a b c)

/-- In positive curvature the triangle must have perimeter less than a great circle. -/
def ModelAdmissible (κ a b c : ℝ) : Prop :=
  κ ≤ 0 ∨ Real.sqrt κ * (a + b + c) < 2 * Real.pi

/-- Equal-radius comparison angles of a hinge, with zero included as a lower bound. -/
noncomputable def angleSamples {X : Type*} [MetricSpace X] {p : X} (κ : ℝ)
    (g h : Segment X p) : Set ℝ :=
  insert 0 {θ | ∃ r, 0 < r ∧ r ≤ g.length ∧ r ≤ h.length ∧
    ModelAdmissible κ r r (dist (g.point r) (h.point r)) ∧
    θ = comparisonAngle κ r r (dist (g.point r) (h.point r))}

/-- Alexandrov angle of a hinge, using the cofinal equal-radius comparison angles. -/
noncomputable def angle {X : Type*} [MetricSpace X] {p : X} (κ : ℝ)
    (g h : Segment X p) : ℝ :=
  sSup (angleSamples κ g h)

/-- Finite-dimensional Alexandrov data with curvature bounded below by κ.
Geodesic existence is stated for distinct endpoints because segments have positive length. -/
structure FiniteAlexandrov (X : Type*) [MetricSpace X] (κ : ℝ) : Prop where
  complete : CompleteSpace X
  locallyCompact : LocallyCompactSpace X
  geodesic : ∀ p x : X, p ≠ x → ∃ g : Segment X p, g.point g.length = x
  finiteDimension : ∃ d : ℝ, 0 < d ∧
    ∀ ε ρ : ℝ≥0∞, 0 < ε → 0 < ρ → ∃ cover : ℕ → Set X,
      (Set.univ : Set X) ⊆ (⋃ n, cover n) ∧
      (∀ n, Metric.ediam (cover n) ≤ ρ) ∧
      (∑' n, Metric.ediam (cover n) ^ d) < ε
  monotoneComparison : ∀ (p : X) (g h : Segment X p) {r s R S : ℝ},
    0 < r → r ≤ R → R ≤ g.length → 0 < s → s ≤ S → S ≤ h.length →
    ModelAdmissible κ R S (dist (g.point R) (h.point S)) →
    comparisonAngle κ R S (dist (g.point R) (h.point S)) ≤
      comparisonAngle κ r s (dist (g.point r) (h.point s))
  angleTriangle : ∀ (p : X) (g h j : Segment X p),
    angle κ g j ≤ angle κ g h + angle κ h j
  directionNets : ∀ (p : X) (η : ℝ), 0 < η →
    ∃ net : Finset (Segment X p), ∀ g : Segment X p,
      ∃ h ∈ net, angle κ g h < η

/-- At a fixed base point the difference of the angles is uniformly small for short hinges. -/
theorem main : ∀ (X : Type*) [MetricSpace X] (κ : ℝ), FiniteAlexandrov X κ →
    ∀ (p : X) (ε : ℝ), 0 < ε →
      ∃ δ > 0, ∀ g h : Segment X p, g.length < δ → h.length < δ →
        ModelAdmissible κ g.length h.length
          (dist (g.point g.length) (h.point h.length)) ∧
        angle κ g h -
          comparisonAngle κ g.length h.length
            (dist (g.point g.length) (h.point h.length)) < ε := by sorry

end OMA.S_mo_238368
