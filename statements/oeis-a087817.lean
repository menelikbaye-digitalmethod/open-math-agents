import Mathlib

open Filter

namespace OMA.S_oeis_a087817

/-- The recurrence and initial values of the one-indexed sequence A087817. -/
def followsRecurrence (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ a 2 = 1 ∧ ∀ n ≥ 3,
    a n = a (a (a (n - 1))) + a (n - a (n - 1))

/-- The OEIS conjecture writes the exponent as 0.677 followed by unspecified digits. -/
theorem main : ∃ a : ℕ → ℕ, followsRecurrence a ∧
    ∃ c : ℝ, 677 / 1000 ≤ c ∧ c < 678 / 1000 ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ) ^ c) atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a087817
