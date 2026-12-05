import Mathlib

/-!
# A calculus question related to quantization dimension

Source: https://mathoverflow.net/questions/34671

Let `s₁, s₂, p₁, p₂` be positive real numbers such that `s₁ < 1`, `s₂ < 1`, and
`p₁ + p₂ = 1`. For `r > 0`, define `D = D(r) > 0` implicitly by
`(p₁ * s₁ ^ r) ^ (D / (r + D)) + (p₂ * s₂ ^ r) ^ (D / (r + D)) = 1`.
The source post asks whether `D'(r) ≥ 0` (answered positively) and whether
`D''(r) ≤ 0` (marked open). This formalizes the resolved first part:
on `(0, ∞)`, `D(r) > 0` is uniquely determined by the implicit equation,
differentiable at every `r > 0`, and satisfies `0 ≤ deriv D r`.
-/

namespace OMA.S_mo_34671

theorem main :
    ∀ (s₁ s₂ p₁ p₂ : ℝ),
      0 < s₁ → s₁ < 1 →
      0 < s₂ → s₂ < 1 →
      0 < p₁ → 0 < p₂ → p₁ + p₂ = 1 →
      ∃ D : ℝ → ℝ,
        (∀ r > 0, 0 < D r ∧
          (p₁ * s₁ ^ r) ^ (D r / (r + D r)) +
            (p₂ * s₂ ^ r) ^ (D r / (r + D r)) = 1) ∧
        (∀ r > 0, ∀ d > 0,
          (p₁ * s₁ ^ r) ^ (d / (r + d)) +
            (p₂ * s₂ ^ r) ^ (d / (r + d)) = 1 → d = D r) ∧
        (∀ r > 0, DifferentiableAt ℝ D r ∧ 0 ≤ deriv D r) := by
  sorry

end OMA.S_mo_34671
