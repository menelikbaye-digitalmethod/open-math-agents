import Mathlib
/-! # Estimates for higher order derivatives of the Airy Kernel
https://mathoverflow.net/questions/426333

We state the estimate for any smooth solution of the Airy equation satisfying the two given bounds. -/
namespace OMA.S_mo_426333
open scoped ContDiff
noncomputable def decay (c x : ℝ) := Real.exp (-c * (max x 0) ^ (3/2 : ℝ))
noncomputable def envelope (c x : ℝ) := decay c x / (1 + max (-x) 0) ^ (1/4 : ℝ)
theorem main : ∀ (f : ℝ → ℝ) (c : ℝ), 0 < c → ContDiff ℝ ∞ f →
  (∀ x, iteratedDeriv 2 f x = x * f x) →
  (∀ x, |f x| ≤ envelope c x) →
  (∀ x, |deriv f x| ≤ (1 + max (-x) 0) ^ (1/4 : ℝ) * decay c x) →
  ∀ k : ℕ, 2 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ x, |iteratedDeriv k f x| ≤ C * (1 + |x|) ^ ((k : ℝ)/2) * envelope c x := by sorry
end OMA.S_mo_426333
