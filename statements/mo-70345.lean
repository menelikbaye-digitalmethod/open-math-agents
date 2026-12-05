import Mathlib

/-!
# Welford's recurrence for the sum of squared deviations

Source: https://mathoverflow.net/questions/70345
Credit: @zarnab222-dev

The source quotes Welford's recurrence for the sum of squares
S_n = Σ_{i=1}^n (x_i - μ_n)^2 = S_{n-1} + ((n-1)/n) (x_n - μ_{n-1})^2, μ_n being the mean of x_1, ..., x_n.
This states that identity for every real sequence x and every n ≥ 1, written with n + 1 in place of n:
S_{n+1} = S_n + (n/(n+1)) (x_{n+1} - μ_n)^2 for all n : ℕ. Indices run from 1, μ_n = (Σ_{i=1}^n x_i)/n and
S_n = Σ_{i=1}^n (x_i - μ_n)^2; for n = 0 the empty mean is 0 by Lean's convention (it is multiplied by 0).
-/

namespace OMA.S_mo_70345

/-- The mean of x_1, ..., x_n. -/
noncomputable def mean (x : ℕ → ℝ) (n : ℕ) : ℝ := (∑ i ∈ Finset.Icc 1 n, x i) / n

/-- The sum of squared deviations of x_1, ..., x_n from their mean. -/
noncomputable def S (x : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.Icc 1 n, (x i - mean x n) ^ 2

theorem main : ∀ (x : ℕ → ℝ) (n : ℕ),
    S x (n + 1) = S x n + ((n : ℝ) / (n + 1)) * (x (n + 1) - mean x n) ^ 2 := by
  sorry

end OMA.S_mo_70345
