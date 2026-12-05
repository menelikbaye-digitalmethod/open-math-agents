import Mathlib

/-! # Relationship between measure theory and quantification

Source: https://mathoverflow.net/questions/439903
-/

namespace OMA.S_mo_439903

open MeasureTheory

/-- Existential quantification over the fibers of a map: the assignments in a
fiber are indistinguishable after forgetting the quantified variable. -/
def existsFiber {X Y : Type*} (p : X → Y) (S : Set X) : Set X :=
  {x | ∃ x', p x' = p x ∧ x' ∈ S}

/-- The averaging identity in the quoted paragraph in its probabilistic and
set-algebra interpretations. Boolean multiplication is intersection. -/
theorem main :
    (∀ {Ω : Type*} {m m₀ : MeasurableSpace Ω} (μ : Measure[m₀] Ω)
        [IsProbabilityMeasure μ], m ≤ m₀ →
        ∀ (f g : Ω → ℝ), Integrable f μ → Integrable g μ →
          Integrable (f * condExp m μ g) μ →
          condExp m μ f * condExp m μ g =ᵐ[μ]
            condExp m μ (f * condExp m μ g)) ∧
    (∀ {X Y : Type*} (p : X → Y) (S T : Set X),
       existsFiber p S ∩ existsFiber p T =
         existsFiber p (S ∩ existsFiber p T)) := by
  sorry

end OMA.S_mo_439903
