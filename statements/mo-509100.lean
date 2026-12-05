import Mathlib

namespace OMA.S_mo_509100

open Filter
open scoped Topology

/-- The empirical distribution functions of the fractional parts converge to
the distribution function of the uniform law on the unit interval. -/
noncomputable def uniformModOne (s : ℕ → ℝ) : Prop :=
  ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
    Tendsto (fun N : ℕ =>
      ((∑ i ∈ Finset.range N, if Int.fract (s i) < a then 1 else 0) : ℝ) / N)
      atTop (𝓝 a)

theorem main : ∃ x : ℕ → ℝ, (∀ n, x n ≠ 0) ∧
    (∃ B : ℝ, ∀ n, |x (n + 1) / x n| ≤ B) ∧
    uniformModOne (fun n => x (n + 1) / x n) ∧
    uniformModOne (fun n => x (n + 2) / x n) := by
  sorry

end OMA.S_mo_509100
