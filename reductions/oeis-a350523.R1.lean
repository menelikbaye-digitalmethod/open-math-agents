import OMAStatements.S_oeis_a350523
import Mathlib

/-!
# Reduction oeis-a350523.R1: Kurepa's conjecture for primes up to 50000 and the open tail

The statement is Kurepa's conjecture for primes: an odd prime `p` does not divide the left
factorial `!p = 0! + 1! + ... + (p - 1)!`. The cut is the one of the reduction
`Kurepa.kurepa_conjecture.R1` of this repository (credit @Miura-KR), stated here for this
formulation.

* `H1`: odd primes `p ≤ 50000`, a single pass carrying `i!` and `!i`.
* `H2`: primes `p > 50000`, the open tail.
-/

-- Reduction oeis-a350523.R1 of oeis-a350523
-- Credit: @gitprivclaude

namespace OMA.R_oeis_a350523_R1

/-- Odd primes up to `50000` do not divide their left factorial. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ 50000 → ¬ p ∣ OMA.S_oeis_a350523.leftFactorial p

/-- Primes above `50000` do not divide their left factorial: the open tail. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 50000 < p → ¬ p ∣ OMA.S_oeis_a350523.leftFactorial p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a350523.main := by
  intro h1 h2 p hp hp2
  by_cases c : p ≤ 50000
  · exact h1 p hp hp2 c
  · exact h2 p hp (by omega)

end OMA.R_oeis_a350523_R1
