import Mathlib

/-!
# Summability of ratios of moments of a weight

Source: https://mathoverflow.net/questions/183058
Credit: @jaredwilder

READING CHOICES:
- The source explicitly asks for sufficient conditions if a full characterization is unknown.
- We give a sufficient condition: the probability density w is pointwise bounded
  above by C and below by a fixed positive c on the entire unit interval.
- Such weights form a nontrivial class, not only a specific example.
- The source's moments use Lebesgue interval integrals over [0,1].
- Integrability and normalization express that w is a probability density.
- The target is summability of the precise original moment-ratio sequence.
-/

namespace OMA.S_mo_183058

noncomputable def moment (w : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ k * w x

theorem main :
    ∀ (w : ℝ → ℝ) (c C : ℝ), 0 < c →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, c ≤ w x ∧ w x ≤ C) →
      IntervalIntegrable w MeasureTheory.volume 0 1 →
      (∫ x in (0 : ℝ)..1, w x) = 1 →
      Summable (fun k : ℕ =>
        (moment w (2*k) - 2 * moment w (2*k+1) + moment w (2*k+2)) /
          moment w (2*k+1)) := by
  sorry

end OMA.S_mo_183058
