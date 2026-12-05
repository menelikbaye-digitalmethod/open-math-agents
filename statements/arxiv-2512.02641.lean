import Mathlib

/-!
# Pressure coefficient for two weighted Gauss digits

Ayreena Bakhtawar and Michał Rams, *Hausdorff dimension for the weighted products of
multiple digits in d-decaying Gauss like systems*, Section 1.2, two weighted consecutive
partial quotients.
https://arxiv.org/abs/2512.02641

For the Gauss map and two positive weights, the coefficient from (1.3) is the attained
minimum of the maximum of two affine functions on the weighted simplex. The formula
gives this minimum for every pressure parameter strictly between one half and one.
-/

namespace OMA.S_arxiv_2512_02641

def possibleCoefficients (s t₁ t₂ : ℝ) : Set ℝ :=
  {a | ∃ b₁ b₂ : ℝ, 0 ≤ b₁ ∧ 0 ≤ b₂ ∧ t₁ * b₁ + t₂ * b₂ = 1 ∧
    a = max (s * b₁) (s * b₂ + (2 * s - 1) * b₁)}

theorem main : ∀ s t₁ t₂ : ℝ, 1 / 2 < s → s < 1 → 0 < t₁ → 0 < t₂ →
    IsLeast (possibleCoefficients s t₁ t₂)
      (min (s / t₂) (s ^ 2 / (s * t₁ + (1 - s) * t₂))) := by
  sorry

end OMA.S_arxiv_2512_02641
