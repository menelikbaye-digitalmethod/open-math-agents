import Mathlib

/-!
# Biharmonic equation with L¹ data and Navier Condition
Source: https://mathoverflow.net/questions/212391

The pointwise smooth approximation assertion in the question, specialized to the
smooth bounded domain `(0,1)` in dimension one. Smooth test functions are written
as smooth functions on `ℝ` with compact support contained in `(0,1)`.
-/
namespace OMA.S_mo_212391

open Set MeasureTheory Filter Topology

theorem main : ∀ f : ℝ → ℝ,
    IntegrableOn f (Ioo (0 : ℝ) 1) volume →
    (∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ f x) →
    ∃ g : ℕ → ℝ → ℝ,
      (∀ n, ContDiff ℝ ⊤ (g n) ∧ HasCompactSupport (g n) ∧
        tsupport (g n) ⊆ Ioo (0 : ℝ) 1) ∧
      (∀ n x, x ∈ Ioo (0 : ℝ) 1 → g n x ≤ f x) ∧
      Tendsto (fun n => ∫ x in Ioo (0 : ℝ) 1, |g n x - f x|) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_212391
