import Mathlib

open MeasureTheory TopologicalSpace

namespace OMA.S_mo_140950

/-- For a weak equation on a finite time interval, write R(t) for the
residual viewed as a continuous linear functional on the test space.
If the test space is separable or the residual is Bochner measurable,
allowing the exceptional null set to depend on the square-integrable
test function gives the same condition as a single common null set. -/
theorem main :
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
      (T : ℝ) (R : ℝ → (V →L[ℝ] ℝ)),
      let μ := volume.restrict (Set.Icc 0 T)
      (SeparableSpace V ∨ AEStronglyMeasurable R μ) →
      ((∀ v : ℝ → V, MemLp v 2 μ → ∀ᵐ t ∂μ, R t (v t) = 0) ↔
        ∃ N : Set ℝ, MeasurableSet N ∧ μ N = 0 ∧ ∀ t ∉ N, ∀ v : V, R t v = 0) := by
  sorry

end OMA.S_mo_140950
