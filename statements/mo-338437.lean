import Mathlib

/-!
# Moving one distinguished point across a set

Question by domotorp (Dömötör Pálvölgyi):
https://mathoverflow.net/questions/338437
Formalization by ANaka.

The two copies may be obtained by any Euclidean congruences, including
reflections. The set A need not be measurable: volume on an arbitrary set
is its Lebesgue outer measure. Pulling each intersection back to S makes
the symmetric difference express that only the distinguished point changes
membership in A.
-/

namespace OMA.S_mo_338437

open MeasureTheory
open scoped symmDiff

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem main :
    ∀ (S : Set Plane), S.Finite → ∀ s₀ ∈ S,
      ∀ (A : Set Plane), volume A ≠ 0 → volume Aᶜ ≠ 0 →
        ∃ e₁ e₂ : Plane ≃ᵢ Plane,
          (S ∩ e₁ ⁻¹' A) ∆ (S ∩ e₂ ⁻¹' A) = {s₀} := by
  sorry

end OMA.S_mo_338437
