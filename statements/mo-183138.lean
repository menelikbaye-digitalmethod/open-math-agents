import Mathlib

namespace OMA.S_mo_183138

/-- Source: https://mathoverflow.net/questions/183138
Every nonnegative nonincreasing summable sequence obeys the trace-class
bound s_n ≤ (sum s_k)/(n+1). Applied to singular values, this gives a general
individual bound from the trace norm. The identification of a particular
operator's singular values and any stronger exponential decay are not proved. -/
theorem main : ∀ s : ℕ → ℝ, Summable s → (∀ n, 0 ≤ s n) → Antitone s →
    ∀ n, s n ≤ (∑' k, s k) / (n+1) := by
  sorry

end OMA.S_mo_183138