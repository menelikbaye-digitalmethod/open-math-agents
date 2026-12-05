import Mathlib

namespace OMA.S_mo_268858

open MeasureTheory Filter Topology

abbrev Ambient (k : ℕ) := EuclideanSpace ℝ (Fin (k + 1))
abbrev Sphere (k : ℕ) := Metric.sphere (0 : Ambient k) 1

noncomputable def uniformSphere (k : ℕ) : ProbabilityMeasure (Sphere k) := by
  letI : Nonempty (Sphere k) := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  exact FiniteMeasure.normalize (⟨(volume : Measure (Ambient k)).toSphere, inferInstance⟩ : FiniteMeasure (Sphere k))

noncomputable def moment (k : ℕ) (a : ℝ) : ℝ :=
  ∫ x : Sphere k, Real.exp (a * x.val 0) ∂(uniformSphere k : Measure (Sphere k))

theorem main : ∀ a : ℕ → ℝ, Tendsto a atTop atTop →
    Tendsto (fun k : ℕ ↦ moment k (a (k + 1)) /
      Real.exp (a (k + 1) ^ 2 / ((k : ℝ) + 1))) atTop (𝓝 1) := by
  sorry

end OMA.S_mo_268858
