import Mathlib

namespace OMA.S_mo_417348

open MeasureTheory

abbrev Space := Fin 3 → ℝ

noncomputable def transform (k : Space → Space → ℝ) (f : Space → ℝ) (x : Space) : ℝ :=
  ∫ t : Space, k x t * f (x - t)

noncomputable def direction (v : Space → Space) (f : Space → ℝ) (x : Space) : ℝ :=
  deriv (fun s : ℝ => f (x + s • v x)) 0

/-- Does every positive variable kernel admit a single operator taking the
transform of an unknown positive smooth function to the transform of its
directional derivative? Both transforms are required to be integrable. -/
theorem main :
    ∀ (k : Space → Space → ℝ) (v : Space → Space), (∀ x t, 0 < k x t) →
      ∃ F : (Space → ℝ) → (Space → ℝ), ∀ f : Space → ℝ,
        ContDiff ℝ ⊤ f → (∀ x, 0 < f x) →
        (∀ x, Integrable (fun t => k x t * f (x - t))) →
        (∀ x, Integrable (fun t => k x t * direction v f (x - t))) →
        F (transform k f) = transform k (direction v f) := by
  sorry

end OMA.S_mo_417348
