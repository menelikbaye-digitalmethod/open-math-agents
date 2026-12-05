import OMAReductions.R_oeis_a254748_R1
import Mathlib

-- Reduction oeis-a254748.R1.H1.R1: split by whether n is a square. An odd square has an odd divisor sum
-- (the divisors pair up as d ↔ n / d, all odd, the square root unpaired), so it is never perfect;
-- this square case is H1 and is elementary. The non-squares carry the whole odd perfect number
-- problem: H2.

namespace OMA.R_oeis_a254748_R1_H1_R1

/-- A perfect square that is perfect is even. -/
def H1 : Prop := ∀ n : ℕ, OMA.S_oeis_a254748.IsPerfect n → IsSquare n → Even n

/-- A perfect number that is not a square is even. -/
def H2 : Prop := ∀ n : ℕ, OMA.S_oeis_a254748.IsPerfect n → ¬ IsSquare n → Even n

theorem main : H1 → H2 → OMA.R_oeis_a254748_R1.H1 := by
  intro h1 h2 n hn
  by_cases hsq : IsSquare n
  · exact h1 n hn hsq
  · exact h2 n hn hsq

end OMA.R_oeis_a254748_R1_H1_R1
