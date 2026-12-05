import Mathlib

/-!
# Curvature integral bound for a tubular neighbourhood

Wadim Gerner, *Non-optimal domains for the helicity maximisation problem*,
the integral estimate following equation (3.26) in the proof of Lemma 3.5.
https://arxiv.org/abs/2510.20533

The scalar factor in the curvature integral is strictly increasing and lies
between zero and one. Applying that bound to the squared curvature times the
squared tube radius gives the stated upper bound for the integral expression.
-/

namespace OMA.S_arxiv_2510_20533

noncomputable def curvatureFactor (z : ℝ) : ℝ := (1 - Real.sqrt (1 - z)) / z

theorem main :
    StrictMonoOn curvatureFactor (Set.Ioo (0 : ℝ) 1) ∧
    (∀ z ∈ Set.Ioo (0 : ℝ) 1, 0 < curvatureFactor z ∧ curvatureFactor z < 1) ∧
    (∀ (L R : ℝ) (κ : ℝ → ℝ), 0 < L → 0 < R →
      ContinuousOn κ (Set.Icc 0 L) →
      (∀ s ∈ Set.Icc 0 L, 0 < |κ s * R| ∧ |κ s * R| < 1) →
      (2 * Real.pi * R ^ 2 / L ^ 2) *
        (∫ s in 0..L, curvatureFactor ((κ s * R) ^ 2)) ≤ 2 * Real.pi * R ^ 2 / L) := by
  sorry

end OMA.S_arxiv_2510_20533
