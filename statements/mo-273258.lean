import Mathlib

namespace OMA.S_mo_273258

/-- Purpose of using a saturable logistic-like term.
Source: https://mathoverflow.net/questions/273258
The response P/(k+P), for k positive and P nonnegative, is increasing,
bounded by one, equals one half at the half-saturation input k, and tends
to one in the explicit epsilon sense below.
-/
theorem main :
    ∀ k : ℝ, 0 < k →
      let f : ℝ → ℝ := fun P ↦ P / (k + P)
      ( (∀ P : ℝ, 0 ≤ P → 0 ≤ f P ∧ f P < 1)
        ∧ f k = (1 : ℝ) / 2
        ∧ (∀ P Q : ℝ, 0 ≤ P → P < Q → f P < f Q)
        ∧ (∀ ε : ℝ, 0 < ε → ∃ P₀ : ℝ, ∀ P : ℝ, P₀ ≤ P → 1 - ε < f P) ) := by
  sorry

end OMA.S_mo_273258
