import Mathlib

/-!
# Maximizing the power-ratio objective
Source: https://mathoverflow.net/questions/467688

Put a = s₀r₁, d = r₀, g = s₀γ and c = λ/s₁. Then the power
in the objective is (1 + cx)^(-k). There is a maximizer on x > 0
exactly when ack > d, and in that case it is the unique positive
root of the stationarity equation. The result applies to all
positive exponents. For k = 1/4 and k = 4, the substitution
t = (1 + cx)^(-1/4) gives polynomial equations on 0 < t < 1.
-/

namespace OMA.S_mo_467688

open Set

noncomputable def gain (c k x : ℝ) : ℝ := 1 - (1 + c * x) ^ (-k)

noncomputable def score (a d g c k x : ℝ) : ℝ :=
  a * gain c k x / (d + g * gain c k x) - x

noncomputable def residual (a d g c k x : ℝ) : ℝ :=
  (d + g * gain c k x) ^ 2 - a * d * c * k * (1 + c * x) ^ (-k - 1)

theorem main : ∀ a d g c k : ℝ, 0 < a → 0 < d → 0 ≤ g → 0 ≤ c → 0 < k →
    ((∀ x > 0, (∀ y > 0, score a d g c k y ≤ score a d g c k x) ↔
        residual a d g c k x = 0) ∧
    ((∃! x : ℝ, 0 < x ∧ residual a d g c k x = 0) ↔ d < a * c * k) ∧
    (0 < c → ∀ x > 0, ∃ t ∈ Ioo (0 : ℝ) 1, t ^ 4 * (1 + c * x) = 1 ∧
      residual a d g c (1 / 4) x = (d + g * (1 - t)) ^ 2 - a * d * c / 4 * t ^ 5 ∧
      residual a d g c 4 x = (d + g * (1 - t ^ 16)) ^ 2 - a * d * c * 4 * t ^ 20)) := by
  sorry

end OMA.S_mo_467688
