import Mathlib

/-! Source: https://mathoverflow.net/questions/250634, uniformity in the rotation
parameter on a set of full measure. -/

namespace OMA.S_mo_250634

open Filter MeasureTheory Set

/-- The rotation averages of a real observable of period one. -/
noncomputable def rotationAverage (f : ℝ → ℝ) (N : ℕ) (θ x : ℝ) : ℝ :=
  (∑ j ∈ Finset.range N, f (x + j * θ)) / N

/-- The asserted convergence rate is uniform in the rotation parameter
almost everywhere. It may depend on the observable and the starting point. -/
theorem main : ∀ f : ℝ → ℝ, Continuous f → Function.Periodic f 1 →
    ∀ x : ℝ, ∃ b : ℕ → ℝ, Tendsto b atTop (nhds 0) ∧
      ∀ N : ℕ, 0 < N →
        ∀ᵐ θ ∂(volume.restrict (Icc (0 : ℝ) 1)),
          |rotationAverage f N θ x - ∫ t in (0 : ℝ)..1, f t| ≤ b N := by sorry

end OMA.S_mo_250634
