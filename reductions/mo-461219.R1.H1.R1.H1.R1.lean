import OMAReductions.R_mo_461219_R1_H1_R1

/-!
# Reduction mo-461219.R1.H1.R1.H1.R1: the two neighboring divisor-sum cases

The parent tests a local primality implication when `N` is one of the two
neighbors `2kp - 1` or `2kp + 1`. That family splits into the lower
neighbor `N + 1 = 2kp` (H1) and the upper neighbor `N = 2kp + 1` (H2).
-/

-- Credit: @josephabickel

open Finset Nat

namespace OMA.R_mo_461219_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ p N k : ℕ, p.Prime → 8 * k + 4 ≤ p → N + 1 = 2 * k * p →
    (p ∣ ∑ d ∈ N.divisors, d) → N ≠ 0 → N.Prime ∧ N + 1 = 2 * k * p

def H2 : Prop :=
  ∀ p N k : ℕ, p.Prime → 8 * k + 4 ≤ p → N = 2 * k * p + 1 →
    (p ∣ ∑ d ∈ N.divisors, d) → N ≠ 0 → N.Prime ∧ N + 1 = 2 * k * p

theorem main : H1 → H2 → OMA.R_mo_461219_R1_H1_R1.H1 := by
  intro hlo hhi p N k hp hle hor hdvd hN
  rcases hor with h | h
  · exact hlo p N k hp hle h hdvd hN
  · exact hhi p N k hp hle h hdvd hN

end OMA.R_mo_461219_R1_H1_R1_H1_R1
