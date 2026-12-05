import Mathlib

/-!
# Stability under a multiplicative drift perturbation with common additive noise

MathOverflow 110446, Approximation of stochastic differential equations.
https://mathoverflow.net/a/141627

This is the pathwise Grönwall estimate in the answer for bounded globally
Lipschitz drift. The two integral equations have the same initial value and
additive forcing path, which represents the common Brownian term on each sample.
-/

namespace OMA.S_mo_110446

open Set MeasureTheory
open scoped NNReal

theorem main :
    ∀ (K : ℝ≥0) (M ε T x₀ : ℝ) (f g x y w : ℝ → ℝ),
      0 ≤ M → 0 ≤ ε → LipschitzWith K f →
      (∀ z, ‖f z‖ ≤ M) → (∀ z, ‖1 - g z‖ ≤ ε) →
      Continuous x → Continuous y →
      IntervalIntegrable (fun s => f (y s) * g (y s)) volume 0 T →
      (∀ t ∈ Icc 0 T, x t = x₀ + w t + ∫ s in 0..t, f (x s)) →
      (∀ t ∈ Icc 0 T, y t = x₀ + w t + ∫ s in 0..t, f (y s) * g (y s)) →
      ∀ t ∈ Icc 0 T, ‖x t - y t‖ ≤ ε * t * M * Real.exp ((K : ℝ) * t) := by
  sorry

end OMA.S_mo_110446
