import Mathlib

/-!
# Sensitivity of a frozen linear tilt

Haihan Zhang, Wendao Wu, Chenheng Zhang, Yanyi Li, Chunyuan Zheng, Cong Fang,
Haoxuan Li, and Zhouchen Lin, *Closing the Accuracy Gap in Stochastic
First-Order Bilevel Optimization*, v3 Lemma B.1, displacement bound in (69)
and the two sensitivity bounds in (70).
https://arxiv.org/abs/2610.03633v3

At a fixed outer point, gy and gx are the lower-variable and outer-variable
gradients of the lower objective as functions of the lower variable.
Strong monotonicity is the gradient form of lower strong convexity.
The minimizers y₀ and yₜ are specified by their stationarity equations,
which characterize them under strong convexity. The constant L is the
lower gradient smoothness bound.
-/

namespace OMA.S_arxiv_2610_03633

open scoped InnerProductSpace NNReal

theorem main : ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (gy : Y → Y) (gx : Y → X) (fx : X) (μ t Cf : ℝ) (L : ℝ≥0),
    0 < μ → 0 < t →
    (∀ y z, μ * ‖y - z‖ ^ 2 ≤ ⟪gy y - gy z, y - z⟫_ℝ) →
    LipschitzWith L gx →
    ∀ (y₀ : Y) (yt : Y → Y), gy y₀ = 0 →
    (∀ a, gy (yt a) + t • a = 0) →
    ∀ a a' : Y, ‖a‖ ≤ Cf → ‖a'‖ ≤ Cf →
    let ht := fun b => fx + t⁻¹ • (gx (yt b) - gx y₀)
    ‖yt a - y₀‖ ≤ t * Cf / μ ∧
      ‖yt a - yt a'‖ ≤ (t / μ) * ‖a - a'‖ ∧
      ‖ht a - ht a'‖ ≤ ((L : ℝ) / μ) * ‖a - a'‖ := by
  sorry

end OMA.S_arxiv_2610_03633
