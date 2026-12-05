import Mathlib

/-! Source: https://mathoverflow.net/questions/194991 -/

namespace OMA.S_mo_194991

open MeasureTheory
open scoped NNReal

/-- For a function continuous in the state variable, progressive measurability of every fixed-state section characterizes preservation of progressive measurability under substitution. -/
theorem main : (∀ {Ω : Type*} {m : MeasurableSpace Ω} (d : ℕ) (𝓕 : Filtration ℝ≥0 m)
    (f : (Fin d → ℝ) → ℝ≥0 → Ω → ℝ),
    (∀ t ω, Continuous fun x => f x t ω) →
    ((∀ x, IsProgressive 𝓕 (f x)) ↔
      ∀ X : ℝ≥0 → Ω → Fin d → ℝ, IsProgressive 𝓕 X →
        IsProgressive 𝓕 (fun t ω => f (X t ω) t ω))) ∧
  ∃ (𝓕 : Filtration ℝ≥0 (⊤ : MeasurableSpace Bool))
    (f : (Fin 1 → ℝ) → ℝ≥0 → Bool → ℝ) (X : ℝ≥0 → Bool → Fin 1 → ℝ),
    (∀ t ω, Continuous fun x => f x t ω) ∧ IsProgressive 𝓕 X ∧
      ¬ IsProgressive 𝓕 (fun t ω => f (X t ω) t ω) := by sorry

end OMA.S_mo_194991
