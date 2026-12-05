import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.UnitInterval

namespace OMA.S_mo_210742

noncomputable def signedIntegral (μ : MeasureTheory.SignedMeasure unitInterval)
    (φ : unitInterval → ℝ) : ℝ :=
  (∫ x, φ x ∂μ.toJordanDecomposition.posPart) -
    ∫ x, φ x ∂μ.toJordanDecomposition.negPart

def quadSet (f : BoundedContinuousFunction (unitInterval × unitInterval) ℝ) :
    Set (MeasureTheory.SignedMeasure unitInterval) :=
  { μ | signedIntegral μ (fun x => signedIntegral μ (fun y => f (x, y))) ≤ 1 }

theorem main :
    ∀ f : BoundedContinuousFunction (unitInterval × unitInterval) ℝ,
      @IsClosed _
        (TopologicalSpace.induced
          (fun (μ : MeasureTheory.SignedMeasure unitInterval)
            (φ : BoundedContinuousFunction unitInterval ℝ) => signedIntegral μ φ)
          Pi.topologicalSpace)
        (quadSet f) := by
  sorry

end OMA.S_mo_210742
