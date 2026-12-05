import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.Bounded

namespace OMA.S_mo_346533

/-- Rotation of the Euclidean plane about `p` by angle `θ`. -/
noncomputable def rotateAbout (p : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![
    p 0 + Real.cos θ * (z 0 - p 0) - Real.sin θ * (z 1 - p 1),
    p 1 + Real.sin θ * (z 0 - p 0) + Real.cos θ * (z 1 - p 1)
  ]

theorem main :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2)),
      IsCompact K ∧
      (∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧ dist x y < Metric.diam K) ∧
      ∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y < Metric.diam K →
        ∃ θ : ℝ,
          x ∈ rotateAbout p θ '' K ∧
          y ∈ rotateAbout p θ '' K ∧
          (x ∈ interior (rotateAbout p θ '' K) ∨ y ∈ interior (rotateAbout p θ '' K)) := by
  sorry

end OMA.S_mo_346533
