import Mathlib.Geometry.Manifold.HasGroupoid
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.DiscreteSubset
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Homometric ⇒ isometric?

Source: https://mathoverflow.net/questions/65279

The manifolds are second-countable topological manifolds with their intrinsic length metrics.
This is the metric formulation of the author's shortest-path convention, which covers
Riemannian distances and allows polyhedral manifolds. There is no completeness requirement.

Volume is Hausdorff measure in the dimension of the manifold, normalized to agree with
Lebesgue measure in Euclidean space. Following the definition in the comments, the size of a
distance sphere is the right derivative at zero of the volume of its closed neighborhoods.
The volume must be finite near zero for this derivative to be defined. When either sphere
is discrete, the cardinalities must also agree. The conclusion asks for an isometry of the
manifolds.
-/

open Set MeasureTheory
open scoped ENNReal Topology

namespace OMA.S_mo_65279

/-- The given distance is the infimum of the lengths of continuous curves. -/
def IsIntrinsic (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∀ ε : ℝ≥0∞, edist x y < ε →
    ∃ (T : ℝ) (γ : ℝ → X), 0 < T ∧ ContinuousOn γ (Icc 0 T) ∧
      γ 0 = x ∧ γ T = y ∧ eVariationOn γ (Icc 0 T) < ε

/-- The usual Euclidean normalization of Hausdorff volume. -/
noncomputable def metricVolume (n : ℕ) (X : Type*) [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] : Measure X :=
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
  (volume B / (Measure.hausdorffMeasure (n : ℝ)) B) • Measure.hausdorffMeasure (n : ℝ)

/-- The volume derivative at zero of the closed tube around a distance sphere. -/
def HasSphereProfile {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (n : ℕ) (x : X) (r a : ℝ) : Prop :=
  let ν := metricVolume n X
  let V := fun t => ν (Metric.cthickening t (Metric.sphere x r))
  V 0 ≠ ∞ ∧ (∀ᶠ t in 𝓝[Ici 0] 0, V t ≠ ∞) ∧
    HasDerivWithinAt (fun t => (V t).toReal) a (Ici 0) 0

/-- Does agreement of all distance-sphere profiles imply a metric isometry? -/
theorem main :
    ∀ (n₁ n₂ : ℕ) (X Y : Type) [MetricSpace X] [MetricSpace Y]
      [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
      [SecondCountableTopology X] [SecondCountableTopology Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin n₁)) X]
      [ChartedSpace (EuclideanSpace ℝ (Fin n₂)) Y] [Nonempty X] [Nonempty Y],
      IsIntrinsic X → IsIntrinsic Y →
      (∃ f : X → Y, ∀ x : X, ∀ r : ℝ, 0 < r →
        (∃ a : ℝ, HasSphereProfile n₁ x r a ∧ HasSphereProfile n₂ (f x) r a) ∧
        ((IsDiscrete (Metric.sphere x r) ∨ IsDiscrete (Metric.sphere (f x) r)) →
          Cardinal.mk (Metric.sphere x r) = Cardinal.mk (Metric.sphere (f x) r))) →
      Nonempty (X ≃ᵢ Y) := by sorry

end OMA.S_mo_65279
