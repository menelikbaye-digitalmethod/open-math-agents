import Mathlib

/-!
# Comparison of interval integral inequalities

Florent Noisette and Franck Sueur, *Uniqueness of Yudovich's solutions to the 2D
incompressible Euler equation despite the presence of sources and sinks*, Lemma 10.1.
https://arxiv.org/abs/2106.11556

An increment of a continuous nondecreasing function is bounded by a linear
term and an integral, uniformly over a parameter. If the parameter can be
chosen at each value to bound the integrand by a continuous envelope,
the same increment bound holds from time zero with that envelope.
-/

open Set MeasureTheory

namespace OMA.S_arxiv_2106_11556

theorem main : ∀ (T a : ℝ) (ha : 0 ≤ a) (y μ : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (hy : ContinuousOn y (Icc 0 T)) (hy₀ : ∀ t ∈ Icc 0 T, 0 ≤ y t)
    (hym : MonotoneOn y (Icc 0 T))
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Ici 2 ×ˢ Ici 0))
    (hF₀ : ∀ p ≥ 2, ∀ x ≥ 0, 0 ≤ F p x)
    (hFm : ∀ p ≥ 2, MonotoneOn (F p) (Ici 0))
    (hμ : ContinuousOn μ (Ici 0)) (hμ₀ : ∀ x ≥ 0, 0 ≤ μ x)
    (hinc : ∀ s t : ℝ, 0 < s → s < t → t < T → ∀ p ≥ 2,
      y t - y s ≤ a * (t - s) + ∫ x in s..t, F p (y x))
    (henv : ∀ x ≥ 0, ∃ p ≥ 2, F p x ≤ μ x),
    ∀ t : ℝ, 0 < t → t < T → y t - y 0 ≤ a * t + ∫ x in 0..t, μ (y x) := by
  sorry

end OMA.S_arxiv_2106_11556
