import Mathlib

namespace OMA.S_mo_133708

theorem main : ∀ {s : ℝ}, 0 < s →
    Summable (fun n : ℕ => (1 : ℝ) / (Nat.factorial n : ℝ) ^ s) := by
  sorry

end OMA.S_mo_133708
