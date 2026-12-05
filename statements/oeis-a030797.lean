import Mathlib

open Filter Topology

namespace OMA.S_oeis_a030797

/-- The real iteration in the entry with z = e. -/
noncomputable def step (x : ℝ) : ℝ := (1 + x) / (1 + |Real.log x|)

noncomputable def sequence (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => step (sequence x n)

/-- The stated convergence for positive starting values other than 1/e.
The limit is characterized by L log L = 1. -/
theorem main : ∀ x : ℝ, 0 < x → x ≠ 1 / Real.exp 1 →
  ∃ L : ℝ, 1 < L ∧ L * Real.log L = 1 ∧ Tendsto (sequence x) atTop (𝓝 L) := by
  sorry

end OMA.S_oeis_a030797
