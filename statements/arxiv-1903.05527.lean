import Mathlib

/-!
# A shifted Gaussian moment on the positive half-line

Carlos Beltrán, Paul Breiding, and Nick Vannieuwenhoven,
*The average condition number of most tensor rank decomposition problems is infinite*,
Lemma 2.4.
https://arxiv.org/abs/1903.05527

For positive real parameters, the power-weighted shifted Gaussian integral is finite
and strictly positive on the positive half-line. Integrability expresses finiteness
separately because the real-valued Bochner integral is totalized.
-/

open MeasureTheory Set

namespace OMA.S_arxiv_1903_05527

theorem main : ∀ u v : ℝ, 0 < u → 0 < v →
    IntegrableOn (fun t : ℝ => t ^ u * Real.exp (-((t + v) ^ 2) / 2)) (Ioi 0) ∧
      0 < ∫ t in Ioi (0 : ℝ), t ^ u * Real.exp (-((t + v) ^ 2) / 2) := by
  sorry

end OMA.S_arxiv_1903_05527
