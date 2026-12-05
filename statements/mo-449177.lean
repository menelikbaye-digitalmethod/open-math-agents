import Mathlib
/-! # The world of non-weak*-topologies on P(X)
https://mathoverflow.net/questions/449177

The topology of setwise convergence, and laws of random Dirac masses on the weak Borel space.
-/
namespace OMA.S_mo_449177
open MeasureTheory Filter Topology

def setwise (X : Type*) [MeasurableSpace X] : TopologicalSpace (ProbabilityMeasure X) :=
  ⨅ s : {s : Set X // MeasurableSet s}, TopologicalSpace.induced (fun μ : ProbabilityMeasure X => μ.toMeasure s.val) inferInstance

theorem main :
    (∀ (X : Type) [MeasurableSpace X] (ι : Type) (l : Filter ι) (f : ι → ProbabilityMeasure X) (μ : ProbabilityMeasure X),
      Tendsto f l (@nhds _ (setwise X) μ) ↔ ∀ s : Set X, MeasurableSet s → Tendsto (fun i => (f i).toMeasure s) l (𝓝 (μ.toMeasure s))) ∧
    setwise ℝ ≠ (inferInstance : TopologicalSpace (ProbabilityMeasure ℝ)) ∧
    (∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X),
      letI := borel (ProbabilityMeasure X)
      ∃ P : ProbabilityMeasure (ProbabilityMeasure X), ∀ A : Set (ProbabilityMeasure X), MeasurableSet A → P.toMeasure A = μ.toMeasure (diracProba ⁻¹' A)) := by sorry
end OMA.S_mo_449177
