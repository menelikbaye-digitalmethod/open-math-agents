import Mathlib

namespace OMA.S_mo_368450

/-- Two kinds of generating functions: https://mathoverflow.net/questions/368450.
For an arbitrary law on `ℕ`, its masses are the coefficients of its probability
generating series. Inverse-transform sampling gives fibers equal to the cumulative
half-open intervals, whose lengths recover those coefficients. This is a sampling
characterization, not a computability claim for arbitrary real coefficients. -/
theorem main :
    ∀ p : ℕ → ℝ, (∀ n, 0 ≤ p n) → Summable p → (∑' n, p n) = 1 →
    ∃ sample : Set.Ico (0 : ℝ) 1 → ℕ,
      (∀ n, PowerSeries.coeff n (PowerSeries.mk p) = p n) ∧
      (∀ u : Set.Ico (0 : ℝ) 1,
        (u : ℝ) < ∑ k ∈ Finset.range (sample u + 1), p k ∧
        ∀ m, m < sample u →
          ¬ ((u : ℝ) < ∑ k ∈ Finset.range (m + 1), p k)) ∧
      (∀ n, {x : ℝ | ∃ u : Set.Ico (0 : ℝ) 1,
          (u : ℝ) = x ∧ sample u = n} =
        Set.Ico (∑ k ∈ Finset.range n, p k)
          (∑ k ∈ Finset.range (n + 1), p k)) ∧
      (∀ n, MeasureTheory.volume {x : ℝ | ∃ u : Set.Ico (0 : ℝ) 1,
          (u : ℝ) = x ∧ sample u = n} =
        ENNReal.ofReal (PowerSeries.coeff n (PowerSeries.mk p))) := by
  sorry

end OMA.S_mo_368450
