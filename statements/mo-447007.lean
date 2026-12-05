import Mathlib

/-!
# Irrational points in the intersection of the middle third and middle half Cantor sets

Source: https://mathoverflow.net/questions/447007

Credit: @max-otc

The claim: there is an irrational real number lying in both C_{1/3} (numbers in [0,1] with a base 3 expansion using only digits 0 and 2) and C_{1/2} (numbers in [0,1] with a base 4 expansion using only digits 0 and 3).
Convention: an expansion is a sequence of digits d 0, d 1, ... with value the sum of d n / b^(n+1); membership means some such digit sequence exists. The source reports this as an open problem, and the statement follows the modified question, with the expected answer yes.
-/

namespace OMA.S_mo_447007

/-- Numbers with a base 3 expansion using only the digits 0 and 2 (the middle third Cantor set). -/
def C3 : Set ℝ :=
  {x | ∃ d : ℕ → ℕ, (∀ n, d n = 0 ∨ d n = 2) ∧
    x = ∑' n : ℕ, (d n : ℝ) / (3 : ℝ) ^ (n + 1)}

/-- Numbers with a base 4 expansion using only the digits 0 and 3 (the middle half Cantor set). -/
def C4 : Set ℝ :=
  {x | ∃ d : ℕ → ℕ, (∀ n, d n = 0 ∨ d n = 3) ∧
    x = ∑' n : ℕ, (d n : ℝ) / (4 : ℝ) ^ (n + 1)}

theorem main : ∃ x : ℝ, Irrational x ∧ x ∈ C3 ∧ x ∈ C4 := by
  sorry

end OMA.S_mo_447007
