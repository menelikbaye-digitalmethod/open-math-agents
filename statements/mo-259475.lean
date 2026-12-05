import Mathlib

/-! # Constrained optimization with a Proportional-Integral-Derivative (PID) controller
Source: https://mathoverflow.net/questions/259475

Even for a smooth problem with a unique regular constrained minimizer,
there can be a starting point from which no positive step size or choice of PID
gains drives the constraint residual to zero. The integral sums errors through
the current sample and the derivative differences successive samples with zero
prehistory. The initial multiplier is arbitrary.
-/
namespace OMA.S_mo_259475

theorem main :
    ∃ (f g : ℝ → ℝ) (z x₀ : ℝ), ContDiff ℝ ⊤ f ∧ ContDiff ℝ ⊤ g ∧
      (∀ y, g y = 0 → deriv g y ≠ 0) ∧ g z = 0 ∧
      (∀ y, g y = 0 → y ≠ z → f z < f y) ∧
      ∀ α : ℝ, 0 < α → ∀ kp ki kd μ₀ : ℝ,
        ∃ x μ : ℕ → ℝ, x 0 = x₀ ∧ μ 0 = μ₀ ∧
          (∀ n, x (n+1) = x n - α * (deriv f (x n) + μ n * deriv g (x n))) ∧
          (∀ n, μ (n+1) = kp * g (x n) + ki * (∑ j ∈ Finset.range (n+1), g (x j)) +
            kd * (g (x n) - (if n = 0 then 0 else g (x (n-1))))) ∧
          ¬ Filter.Tendsto (fun n => g (x n)) Filter.atTop (nhds 0) := by sorry

end OMA.S_mo_259475
