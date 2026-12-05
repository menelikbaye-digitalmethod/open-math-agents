import Mathlib

/-!
# Stability of the spreading-speed ODE

Pascal Maillard, Gaël Raoul and Julie Tourniaire,
*Spreading speed of locally regulated population models in macroscopically heterogeneous
environments*, Lemma B.1 in version 3.
https://arxiv.org/abs/2105.06985

The two trajectories have the same initial position and their vector fields differ
by the constant δ. Their maximum separation up to time T is bounded by
δ (T + 1) exp (L T), with L the Lipschitz constant in equation (1.4).
-/

namespace OMA.S_arxiv_2105_06985

open Set
open scoped NNReal

def SmoothGrowthRate (r : ℝ → ℝ → ℝ) : Prop :=
  (∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧ ∀ t ≥ 0, ∀ z, lo ≤ r t z ∧ r t z ≤ hi) ∧
  ContDiffOn ℝ 1 (fun p : ℝ × ℝ => r p.1 p.2) (Ioi 0 ×ˢ univ) ∧
  ∃ M : ℝ, 0 < M ∧ ∀ s > 0, ∀ t > 0, ∀ u v,
    |deriv (fun a => r a u) s| + |deriv (r t) v| < M

theorem main : ∀ (r : ℝ → ℝ → ℝ) (L : ℝ≥0) (δ T : ℝ) (x y : ℝ → ℝ),
    SmoothGrowthRate r →
    (∀ t ≥ 0, ∀ s ≥ 0, ∀ z w,
      |Real.sqrt (2 * r t z) - Real.sqrt (2 * r s w)| ≤ (L : ℝ) * (|t - s| + |z - w|)) →
    0 < δ → 0 < T → x 0 = 0 → y 0 = 0 →
    (∀ t ≥ 0, HasDerivWithinAt x (Real.sqrt (2 * r t (x t))) (Ici 0) t) →
    (∀ t ≥ 0, HasDerivWithinAt y (Real.sqrt (2 * r t (y t)) + δ) (Ici 0) t) →
    sSup ((fun t => |x t - y t|) '' Icc 0 T) ≤ δ * (T + 1) * Real.exp (L * T) := by
  sorry

end OMA.S_arxiv_2105_06985
