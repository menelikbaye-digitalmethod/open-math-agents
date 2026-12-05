import Mathlib

/-!
# The horizontal cutting lemma

Ting-Yang Hsiao, Yun-Feng Lo, and Winnie Wang, *Synchronization in the
quaternionic Kuramoto model*, Lemma 4.5.
https://arxiv.org/abs/2309.01893

Two continuous strictly monotone functions on closed intervals with matching
endpoint values define a curve through the corresponding opposite corners.
A continuous function with opposite signs at those corners vanishes at an
interior point of the curve.
-/

namespace OMA.S_arxiv_2309_01893

open Set

theorem main : ∀ (f : ℝ × ℝ → ℝ) (g₁ g₂ : ℝ → ℝ) (x₁ x₂ y₁ y₂ : ℝ),
    x₁ ≤ x₂ → y₁ ≤ y₂ → Continuous f →
    ContinuousOn g₁ (Icc y₁ y₂) → ContinuousOn g₂ (Icc x₁ x₂) →
    (StrictMonoOn g₁ (Icc y₁ y₂) ∨ StrictAntiOn g₁ (Icc y₁ y₂)) →
    (StrictMonoOn g₂ (Icc x₁ x₂) ∨ StrictAntiOn g₂ (Icc x₁ x₂)) →
    g₁ y₁ = g₂ x₁ → g₁ y₂ = g₂ x₂ →
    f (x₁, y₁) * f (x₂, y₂) < 0 →
    ∃ x ∈ Ioo x₁ x₂, ∃ y ∈ Ioo y₁ y₂, f (x, y) = 0 ∧ g₂ x - g₁ y = 0 := by
  sorry

end OMA.S_arxiv_2309_01893
