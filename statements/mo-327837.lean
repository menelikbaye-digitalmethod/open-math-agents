import Mathlib

namespace OMA.S_mo_327837

open Filter

noncomputable def f (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * Real.logb 2 (n.choose k)) / 2 ^ n

theorem main : (∀ n : ℕ, (n : ℝ) - Real.logb 2 (n + 1) ≤ f n ∧ f n ≤ n) ∧
    Tendsto (fun n : ℕ => f n / n) atTop (nhds 1) := by
  sorry

end OMA.S_mo_327837
