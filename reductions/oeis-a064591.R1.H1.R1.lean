import OMAReductions.R_oeis_a064591_R1
import Mathlib

-- Reduction oeis-a064591.R1.H1.R1: split by whether n is a square. An odd square has an odd divisor sum
-- (the divisors pair up as d ↔ n / d, all odd, the square root unpaired), so it is never perfect;
-- this square case is H1 and is elementary. The non-squares carry the whole odd perfect number
-- problem: H2.

namespace OMA.R_oeis_a064591_R1_H1_R1

/-- No odd square is perfect. -/
def H1 : Prop := ∀ m : ℕ, Odd m → IsSquare m → ¬m.Perfect

/-- No odd non-square is perfect. -/
def H2 : Prop := ∀ m : ℕ, Odd m → ¬ IsSquare m → ¬m.Perfect

theorem main : H1 → H2 → OMA.R_oeis_a064591_R1.H1 := by
  intro h1 h2 m hm
  by_cases hsq : IsSquare m
  · exact h1 m hm hsq
  · exact h2 m hm hsq

end OMA.R_oeis_a064591_R1_H1_R1
