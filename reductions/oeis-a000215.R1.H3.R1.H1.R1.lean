import OMAReductions.R_oeis_a000215_R1_H3_R1

-- Reduction oeis-a000215.R1.H3.R1.H1.R1 of step oeis-a000215.R1.H3.R1.H1
-- Credit: @peva3
--
-- Split by whether `m = 16t²+1` is prime.  Composite `m` is excluded by the
-- divisor structure: every prime `q ∣ m` satisfies `2t ∣ q-1`, so `m` has at
-- most two prime factors, and two distinct factors force `q = 2ta+1`,
-- `r = 2tb+1` with `2tab + a + b = 8t`, which has no solution for odd `t`.
-- The prime case is the remaining order/quartic-residue argument.

namespace OMA.R_oeis_a000215_R1_H3_R1_H1_R1

/-- Composite case: a composite `16t²+1` cannot divide `2^(4t)-1`. -/
def H1 : Prop := ∀ t : ℕ, Odd t → 1 < t → ¬ (16 * t ^ 2 + 1).Prime →
  ¬ (16 * t ^ 2 + 1 ∣ 2 ^ (4 * t) - 1)

/-- Prime case: a prime `16t²+1` cannot divide `2^(4t)-1`. -/
def H2 : Prop := ∀ t : ℕ, Odd t → 1 < t → (16 * t ^ 2 + 1).Prime →
  ¬ (16 * t ^ 2 + 1 ∣ 2 ^ (4 * t) - 1)

theorem main : H1 → H2 → OMA.R_oeis_a000215_R1_H3_R1.H1 := by
  intro hcomp hprime t ht hgt hdvd
  by_cases hp : (16 * t ^ 2 + 1).Prime
  · exact hprime t ht hgt hp hdvd
  · exact hcomp t ht hgt hp hdvd

end OMA.R_oeis_a000215_R1_H3_R1_H1_R1
