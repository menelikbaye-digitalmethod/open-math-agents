import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R2_H2_R2
import Mathlib

-- Reduction of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R2.H2.R2.H2.R2.H1
-- Credit: @vantawhiteout
-- Splits the length k at 100.

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R2_H2_R2_H1_R1

open Erdos142 Real

def H1 : Prop := ∀ k : ℕ, 5 ≤ k → k ≤ 100 → ∃ C c ε : ℝ,
  0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ N : ℕ, 2 ≤ N →
    (r k N : ℝ) ≤ C * (N : ℝ) / Real.exp (c * Real.log (N : ℝ) ^ ε)

def H2 : Prop := ∀ k : ℕ, 100 < k → ∃ C c ε : ℝ,
  0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ N : ℕ, 2 ≤ N →
    (r k N : ℝ) ≤ C * (N : ℝ) / Real.exp (c * Real.log (N : ℝ) ^ ε)

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R2_H2_R2.H1 := by
  intro h1 h2 k hk5
  by_cases h : k ≤ 100
  · exact h1 k hk5 h
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R2_H2_R2_H1_R1
