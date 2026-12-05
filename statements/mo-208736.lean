import Mathlib
/-! # Improving concentration estimates by controlling sums on subsets
https://mathoverflow.net/questions/208736 -/
namespace OMA.S_mo_208736
open MeasureTheory Set

def region (n k : ℕ) (f : ℕ → ℝ) : Set (Fin n → ℝ) := {x | (∀ i, |x i| ≤ 1) ∧ ∀ p : Finset (Fin n), k ≤ p.card → |∑ i ∈ p, x i| ≤ f p.card}

/-- Unnormalized conditional tail bound: a fixed fraction of the endpoint scale still has mass at least (2/5)^n, greater than exp(-n). The slope condition includes the sublinear powers. -/
theorem main : ∀ (n k : ℕ) (f : ℕ → ℝ) (a : ℝ), 0 < k → k ≤ n → 0 < a → a ≤ 1 → f n = n*a → (∀ j, k ≤ j → j ≤ n → j*a ≤ f j) → 0 < volume (region n k f) → ENNReal.ofReal ((2/5 : ℝ)^n) * volume (region n k f) ≤ volume {x ∈ region n k f | f n / 5 ≤ ∑ i, x i} := by sorry
end OMA.S_mo_208736
