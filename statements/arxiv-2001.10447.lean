import Mathlib

/-!
# Relative flow force identity

Vladimir Kozlov, Evgeniy Lokharu and Miles H. Wheeler,
*Nonexistence of subcritical solitary waves*, equation (3.3).
https://arxiv.org/abs/2001.10447

At a fixed horizontal coordinate, h and H are the wave and laminar height
profiles, hp and Hp are their vertical derivatives, and hq is the transverse
derivative of h. The laminar Bernoulli relation and zero bottom heights give
the difference of the two flow forces as a surface term plus the flux integral.
-/

namespace OMA.S_arxiv_2001_10447

open Set

noncomputable def density (h hp hq head : ℝ) : ℝ :=
  ((1 - hq ^ 2) / (2 * hp ^ 2) - h + head) * hp

noncomputable def flowForce (h hp hq Ω : ℝ → ℝ) (R : ℝ) : ℝ :=
  ∫ p in (0 : ℝ)..1, density (h p) (hp p) (hq p) (-Ω p + Ω 1 + R)

theorem main : ∀ (h H hp Hp hq Ω : ℝ → ℝ) (R : ℝ),
    ContinuousOn h (Icc 0 1) → ContinuousOn H (Icc 0 1) →
    ContinuousOn hp (Icc 0 1) → ContinuousOn Hp (Icc 0 1) →
    ContinuousOn hq (Icc 0 1) → ContinuousOn Ω (Icc 0 1) →
    (∀ p ∈ Ioo 0 1, HasDerivAt h (hp p) p) →
    (∀ p ∈ Ioo 0 1, HasDerivAt H (Hp p) p) →
    (∀ p ∈ Icc 0 1, 0 < hp p ∧ 0 < Hp p) →
    (∀ p ∈ Icc 0 1, -Ω p + Ω 1 + R = 1 / (2 * Hp p ^ 2) + H 1) →
    h 0 = 0 → H 0 = 0 →
    2 * (flowForce h hp hq Ω R - flowForce H Hp 0 Ω R) =
      -(h 1 - H 1) ^ 2 +
        ∫ p in (0 : ℝ)..1, (hp p - Hp p) ^ 2 / (hp p * Hp p ^ 2) - hq p ^ 2 / hp p := by
  sorry

end OMA.S_arxiv_2001_10447
