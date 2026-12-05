import Mathlib
/-! # A208327: Position of f(n) in the joint ranking of f and g
https://oeis.org/A208327
-/
namespace OMA.S_oeis_a208327
noncomputable def f (j : ℕ) : ℝ := j + |Real.cos j|
noncomputable def g (k : ℕ) : ℝ := k + |Real.sin k|
theorem main : ∀ n : ℕ, 0 < n → g n ≠ f n ∧
  1 + {j : ℕ | 0 < j ∧ f j < f n}.ncard + {k : ℕ | 0 < k ∧ g k < f n}.ncard =
    if 0 < Real.cos (2 * (n : ℝ)) then 2*n else 2*n-1 := by sorry
end OMA.S_oeis_a208327
