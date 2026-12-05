import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1
import Mathlib

-- Reduction of Erdos30.erdos_30.R2.H2.R1.H1
-- Credit: @vantawhiteout
-- Splits the exponent delta at 1/2.

namespace OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1

def H1 : Prop := ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
  ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n : ℝ) - (n : ℝ) ^ δ / 8 ≤ (p : ℝ)

def H2 : Prop := ∀ δ : ℝ, 1 / 2 < δ → δ ≤ 1 → ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
  ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n : ℝ) - (n : ℝ) ^ δ / 8 ≤ (p : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2_H2_R1.H1 := by
  intro h1 h2 δ hδ0 hδ1
  by_cases h : δ ≤ 1 / 2
  · exact h1 δ hδ0 h
  · exact h2 δ (by linarith) hδ1

end OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1
