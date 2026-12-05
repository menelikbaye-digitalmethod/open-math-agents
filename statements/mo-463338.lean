import Mathlib
open Set MeasureTheory

namespace OMA.S_mo_463338

/-- If fewer than `d` vectors generate the cone in MathOverflow 463338,
its intersection with the unit infinity-norm ball has empty interior in
`ℝ^d`. Thus in the question's `n=100`, `d=10000` regime, ambient-volume
sampling cannot be based on ambient Lebesgue measure. This does not
formalize a probability distribution or an intrinsic-volume sampler.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (n d : ℕ) (hnd : n < d) (v : Fin n → (Fin d → ℝ)),
    interior {x : Fin d → ℝ | ‖x‖ ≤ 1 ∧
      ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i} = ∅ ∧
    volume {x : Fin d → ℝ | ‖x‖ ≤ 1 ∧
      ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i} = 0 := by
  sorry

end OMA.S_mo_463338
