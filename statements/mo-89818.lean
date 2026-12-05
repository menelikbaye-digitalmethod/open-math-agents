import Mathlib

/-!
For each fixed positive shift α, the optimal uniform multiplicative bound on the shifted
Lyapunov solution is already 1 in dimension one. In this dimension a stable matrix is
a negative real number, transpose is the identity and Loewner order is ordinary order.
The counterexamples have strictly positive forcing and positive solutions.

Source: https://mathoverflow.net/questions/89818
-/

namespace OMA.S_mo_89818


theorem main : ∀ α : ℝ, 0 < α →
    (∀ A Q P M : ℝ, A < 0 → 0 < Q → A * P + P * A + Q = 0 →
      (A - α) * M + M * (A - α) + Q = 0 → 0 < M ∧ M < P) ∧
    ∀ c : ℝ, c < 1 → ∃ A Q P M : ℝ, A < 0 ∧ 0 < Q ∧ 0 < P ∧ 0 < M ∧
      A * P + P * A + Q = 0 ∧ (A - α) * M + M * (A - α) + Q = 0 ∧ c * P < M := by sorry

end OMA.S_mo_89818
