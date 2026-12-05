import Mathlib

/-!
# Non-atomic probabilities invariant under precomposition

Source: https://mathoverflow.net/questions/345362
Credit: @marcusbuffett
-/

namespace OMA.S_mo_345362

open MeasureTheory

/-- A diffuse random constant function is invariant under precomposition
with every continuous self-map of Euclidean space. -/
theorem main :
    ∀ d : ℕ, 0 < d →
      let E := Fin d → ℝ
      letI : MeasurableSpace C(E, E) := borel C(E, E)
      ∃ μ : Measure C(E, E), IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧
        ∀ g : C(E, E), μ.map (fun f : C(E, E) => f.comp g) = μ := by
  sorry

end OMA.S_mo_345362
