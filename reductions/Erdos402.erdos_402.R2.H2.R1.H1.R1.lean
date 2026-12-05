import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1
import Mathlib

-- Reduction of Erdos402.erdos_402.R2.H2.R1.H1
-- Credit: @vantawhiteout
-- Splits the bounded composite N into a small finite range and the remaining large range.

namespace OMA.R_Erdos402_erdos_402_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ N : ℕ, 7001 ≤ N → N ≤ 1000000 → ¬ N.Prime →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N < p ∧ p < 2 * N ∧
      3 * N ≤ 2 * p ∧ 3 < p - N ∧ q ∈ Finset.Icc (p - N) N ∧
      (2 * N - p) ^ 2 < p - N

def H2 : Prop :=
  ∀ N : ℕ, 1000000 < N → N ≤ 2220000000000 → ¬ N.Prime →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N < p ∧ p < 2 * N ∧
      3 * N ≤ 2 * p ∧ 3 < p - N ∧ q ∈ Finset.Icc (p - N) N ∧
      (2 * N - p) ^ 2 < p - N

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_R2_H2_R1.H1 := by
  intro h1 h2
  intro N hlo hhi hcomp
  by_cases h : N ≤ 1000000
  · exact h1 N hlo h hcomp
  · exact h2 N (by omega) hhi hcomp

end OMA.R_Erdos402_erdos_402_R2_H2_R1_H1_R1
