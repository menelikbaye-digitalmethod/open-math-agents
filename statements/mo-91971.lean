import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Basic

namespace OMA.S_mo_91971

open MeasureTheory
open scoped unitInterval

noncomputable def energy (f : I × I → ℂ) : ℝ :=
  ∫ p, ‖f p‖^2 ∂((volume : Measure I).prod volume)

noncomputable def compose (f g : I × I → ℂ) (p : I × I) : ℂ :=
  ∫ z : I, f (p.1,z) * g (z,p.2)

/-- The squared integral norm controls the composition and hence the
 deficits from unit energy of each input. -/
theorem main :
    ∀ f g : I × I → ℂ, Measurable f → Measurable g →
      (∀ p, ‖f p‖ ≤ 1) → (∀ p, ‖g p‖ ≤ 1) →
      energy (compose f g) ≤ energy f * energy g ∧
      1 - energy f ≤ 1 - energy (compose f g) ∧
      1 - energy g ≤ 1 - energy (compose f g) := by
  sorry

end OMA.S_mo_91971
