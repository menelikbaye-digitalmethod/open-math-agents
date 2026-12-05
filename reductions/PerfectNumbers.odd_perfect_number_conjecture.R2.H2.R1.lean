import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2
import Mathlib

-- Reduction PerfectNumbers.odd_perfect_number_conjecture.R2.H2.R1: split by whether n is a square. An odd square has an odd divisor sum
-- (the divisors pair up as d ↔ n / d, all odd, the square root unpaired), so it is never perfect;
-- this square case is H1 and is elementary. The non-squares carry the whole odd perfect number
-- problem: H2.

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R1

/-- A perfect square not divisible by 105 is even. -/
def H1 : Prop := ∀ n : ℕ, Nat.Perfect n → ¬ 105 ∣ n → IsSquare n → Even n

/-- A perfect non-square not divisible by 105 is even. -/
def H2 : Prop := ∀ n : ℕ, Nat.Perfect n → ¬ 105 ∣ n → ¬ IsSquare n → Even n

theorem main : H1 → H2 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2.H2 := by
  intro h1 h2 n hn h105
  by_cases hsq : IsSquare n
  · exact h1 n hn h105 hsq
  · exact h2 n hn h105 hsq

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R1
