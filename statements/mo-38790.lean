import Mathlib

namespace OMA.S_mo_38790

/-- Exponential generating coefficients at degree k and Fourier index n. -/
noncomputable def coeff : ℕ → ℤ → ℝ
  | 0, n => if n = 0 then 1 else 0
  | k + 1, n => ((k : ℝ) + 1) * (coeff k (n + 1) + coeff k (n - 1)) /
      (2 * ((k : ℝ) + 1 + (n : ℝ)^2))

noncomputable def term (a : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  a k / k.factorial * t^k

noncomputable def solution (n : ℤ) (t : ℝ) : ℝ := ∑' k, term (coeff · n) k t

theorem main : ∃ g : ℤ → ℝ → ℝ, ∀ n : ℤ,
    g n 0 = (if n = 0 then 1 else 0) ∧
    ∀ t : ℝ, 0 ≤ t →
      HasSum (fun k => term (coeff · n) k t) (g n t) ∧
      AnalyticAt ℝ (g n) t ∧ g (-n) t = g n t ∧
      (n : ℝ)^2 * g n t + t * deriv (g n) t = t / 2 * (g (n+1) t + g (n-1) t) := by
  sorry

end OMA.S_mo_38790
