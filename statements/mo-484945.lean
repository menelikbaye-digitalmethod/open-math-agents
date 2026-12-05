import Mathlib

open Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_484945

/-- The ambient dimension is d+1, so the exceptional-set measure has dimension d. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

noncomputable def truncated {d : ℕ} (j : Fin (d + 1)) (f : Space d → ℝ)
    (x : Space d) (r : ℝ) : ℝ :=
  ∫ y in {y | r < ‖y - x‖}, f y * (y j - x j) / ‖x - y‖ ^ (d + 1)

/-- MathOverflow 484945. For a Lebesgue-integrable density, does the
truncated weakly singular convolution have a finite limit almost everywhere
for codimension-one Hausdorff measure? -/
theorem main :
    ∀ (d : ℕ) (j : Fin (d + 1)) (f : Space d → ℝ), Integrable f →
      ∀ᵐ x ∂(Measure.hausdorffMeasure (d : ℝ)),
        ∃ l : ℝ, Tendsto (truncated j f x) (𝓝[>] (0 : ℝ)) (𝓝 l) := by
  sorry

end OMA.S_mo_484945
