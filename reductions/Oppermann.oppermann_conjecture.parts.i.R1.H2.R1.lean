import OMAReductions.R_Oppermann_oppermann_conjecture_parts_i_R1
import Mathlib

-- Reduction of Oppermann.oppermann_conjecture.parts.i.R1.H2
-- Credit: @vantawhiteout
-- Splits the integer x at one million.

namespace OMA.R_Oppermann_oppermann_conjecture_parts_i_R1_H2_R1

def H1 : Prop := ∀ x : ℕ, 1000 < x → x ≤ 1000000 →
  ∃ p ∈ Finset.Ioo (x * (x - 1)) (x ^ 2), p.Prime

def H2 : Prop := ∀ x : ℕ, 1000000 < x →
  ∃ p ∈ Finset.Ioo (x * (x - 1)) (x ^ 2), p.Prime

theorem main : H1 → H2 → OMA.R_Oppermann_oppermann_conjecture_parts_i_R1.H2 := by
  intro h1 h2 x hx
  by_cases h : x ≤ 1000000
  · exact h1 x hx h
  · exact h2 x (by omega)

end OMA.R_Oppermann_oppermann_conjecture_parts_i_R1_H2_R1
