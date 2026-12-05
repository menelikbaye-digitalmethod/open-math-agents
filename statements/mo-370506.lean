import Mathlib

open scoped ContDiff

namespace OMA.S_mo_370506

/-- For every dimension `d ≥ 1`, there exists a smooth, compactly supported,
positive-definite function `f : (Fin d → ℝ) → ℝ` that cannot be written as
`g * g` for any compactly supported integrable function `g : (Fin d → ℝ) → ℂ`. -/
theorem main :
    ∀ d : ℕ, 1 ≤ d →
      ∃ f : (Fin d → ℝ) → ℝ,
        ContDiff ℝ ∞ f ∧
        HasCompactSupport f ∧
        (∀ (m : ℕ) (x : Fin m → Fin d → ℝ) (c : Fin m → ℂ),
          0 ≤ (∑ j : Fin m, ∑ k : Fin m, c j * star (c k) * (f (x j - x k) : ℂ)).re) ∧
        ¬ ∃ g : (Fin d → ℝ) → ℂ,
          MeasureTheory.Integrable g MeasureTheory.volume ∧
          HasCompactSupport g ∧
          ∀ x : Fin d → ℝ,
            (∫ y : Fin d → ℝ, g y * g (x - y)) = (f x : ℂ) := by
  sorry

end OMA.S_mo_370506
