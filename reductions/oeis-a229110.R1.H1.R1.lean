import OMAReductions.R_oeis_a229110_R1
import Mathlib

-- Reduction oeis-a229110.R1.H1.R1: no odd n has sigma(n) = 2n (no odd perfect number).
-- For an odd square n, sigma(n) is odd (the divisors pair up as d ↔ n / d, every divisor is odd,
-- and the square root is the only unpaired one), so sigma(n) ≠ 2n: this is H1, elementary.
-- The odd non-squares carry the whole difficulty of the odd perfect number problem: H2.

namespace OMA.R_oeis_a229110_R1_H1_R1

/-- No odd square is perfect. -/
def H1 : Prop := ∀ n : ℕ, Odd n → IsSquare n → OMA.S_oeis_a229110.sigmaFun n ≠ 2 * n

/-- No odd non-square is perfect. -/
def H2 : Prop := ∀ n : ℕ, Odd n → ¬ IsSquare n → OMA.S_oeis_a229110.sigmaFun n ≠ 2 * n

theorem main : H1 → H2 → OMA.R_oeis_a229110_R1.H1 := by
  intro h1 h2 n hn
  by_cases hsq : IsSquare n
  · exact h1 n hn hsq
  · exact h2 n hn hsq

end OMA.R_oeis_a229110_R1_H1_R1
