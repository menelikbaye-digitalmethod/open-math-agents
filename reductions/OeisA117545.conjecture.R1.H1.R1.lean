import OMAReductions.R_OeisA117545_conjecture_R1
import Mathlib

-- Reduction of OeisA117545.conjecture.R1.H1
-- Credit: @vantawhiteout
-- Splits the finite range n <= 300 at 100.

namespace OMA.R_OeisA117545_conjecture_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 100 →
  ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (n : ℤ)).natAbs.Prime

def H2 : Prop := ∀ n : ℕ, 100 < n → n ≤ 300 →
  ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (n : ℤ)).natAbs.Prime

theorem main : H1 → H2 → OMA.R_OeisA117545_conjecture_R1.H1 := by
  intro h1 h2 n hn h300
  by_cases h : n ≤ 100
  · exact h1 n hn h
  · exact h2 n (by omega) h300

end OMA.R_OeisA117545_conjecture_R1_H1_R1
