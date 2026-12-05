import Mathlib

/-!
# Convergence of interpolation on growing samples

Source: https://mathoverflow.net/questions/344840
Credit: @marcusbuffett
-/

namespace OMA.S_mo_344840

open scoped BigOperators

open Filter Set Topology

/-- Nested finite samples with dense union give a convergence test when the
interpolants share equicontinuity. Continuity of the target suffices, so this
applies in particular to smooth targets. -/
theorem main : ∀ (D : Type*) [TopologicalSpace D] (samples : ℕ → Finset D)
    (f : D → ℝ) (interp : ℕ → D → ℝ),
    Monotone samples → Dense (⋃ n, (samples n : Set D)) →
    Continuous f → Equicontinuous interp →
    (∀ n x, x ∈ samples n → interp n x = f x) →
    ∀ K : Set D, IsCompact K → TendstoUniformlyOn interp f atTop K := by
  sorry

end OMA.S_mo_344840
