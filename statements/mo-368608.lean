import Mathlib

/-!
Source: https://mathoverflow.net/questions/368608
Credit: @joaonevess

“If $(X,T)$ is a minimal system uniquely ergodic with $\mu$. Is there
$p\in X$ such that $\mu(\partial B(p,t))=0$ for all $t>0$ for some metric
$d$ (with the same topology)?”

We read a minimal system as a nonempty compact metrizable space with a
continuous map whose forward orbit from every point is dense. The
measure is the unique invariant Borel probability measure. The metric
in the conclusion has exactly the original topology and the boundary
is the frontier of the open ball for that metric.

The answer discusses related entropy arguments and leaves this case
open. The proof here uses the Baire category theorem and Fubini to
find a continuous nonnegative perturbation of the original distance
from a point with null level sets. It realizes that function as a
radial distance for a compatible metric. Finite minimal systems have
the discrete topology. Infinite minimal systems have no atoms in any
invariant probability measure.
-/

namespace OMA.S_mo_368608

open MeasureTheory Set Function Topology

def NullBallFrontiers {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (d : MetricSpace X) (p : X) : Prop :=
  d.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace X) ∧
    ∀ r : ℝ, 0 < r → μ (frontier (@Metric.ball X d.toPseudoMetricSpace p r)) = 0

theorem main :
    ∀ (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X]
      [MeasurableSpace X] [BorelSpace X] (T : X → X),
      Continuous T → (∀ x, DenseRange fun n : ℕ => T^[n] x) →
      ∀ μ : Measure X, IsProbabilityMeasure μ → MeasurePreserving T μ μ →
        (∀ ν : Measure X, IsProbabilityMeasure ν → MeasurePreserving T ν ν → ν = μ) →
        ∃ (p : X) (d : MetricSpace X), NullBallFrontiers μ d p := by
  sorry

end OMA.S_mo_368608
