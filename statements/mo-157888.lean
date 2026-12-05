import Mathlib

/-!
# Tauberian theorem wanted

Source: https://mathoverflow.net/questions/157888 (James Propp).
Credit: @matteson

The kernels are read as continuous on the nonnegative half-line (including
where they are normalized), and decreasing means nonincreasing. The displayed
integrals are read as Lebesgue integrals; their existence as finite real
integrals is explicit below. No integrability of a on the whole half-line,
positivity of a, or existence of a limit of either transform is assumed.
-/

open Set Filter MeasureTheory

namespace OMA.S_mo_157888

/-- The nonnegative, decreasing, normalized integrable kernels in the question. -/
def IsKernel (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ici 0) ∧ AntitoneOn f (Ici 0) ∧
  (∀ t ∈ Ici (0 : ℝ), 0 ≤ f t) ∧ f 0 = 1 ∧ IntegrableOn f (Ioi 0)

noncomputable def transform (f a : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), f (x * t) * a t

/-- The integral is required to exist for every positive scale. -/
def HasTransform (f a : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → IntegrableOn (fun t => f (x * t) * a t) (Ioi 0)

theorem main : ∀ f g a : ℝ → ℝ,
    IsKernel f → IsKernel g →
    ContinuousOn a (Ioi 0) → LocallyIntegrableOn a (Ioi 0) →
    HasTransform f a → HasTransform g a →
    (∃ C : ℝ, ∀ x : ℝ, 0 < x → |transform f a x| ≤ C) →
    (∃ C : ℝ, ∀ x : ℝ, 0 < x → |transform g a x| ≤ C) →
    Filter.liminf (transform f a) (nhdsWithin 0 (Ioi 0)) =
      Filter.liminf (transform g a) (nhdsWithin 0 (Ioi 0)) := by
  sorry

end OMA.S_mo_157888
