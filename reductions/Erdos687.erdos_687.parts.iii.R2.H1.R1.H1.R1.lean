import OMAReductions.R_Erdos687_erdos_687_parts_iii_R2_H1_R1
import Mathlib

-- Reduction of Erdos687.erdos_687.parts.iii.R2.H1.R1.H1
-- Credit: @vantawhiteout
-- Splits the threshold J at 100.

namespace OMA.R_Erdos687_erdos_687_parts_iii_R2_H1_R1_H1_R1

def H1 : Prop := ∀ J : ℕ, J ≤ 100 → ∃ j ≥ J, Erdos687.Y (2 * 2 ^ (4 * j)) < 2 ^ (6 * j)

def H2 : Prop := ∀ J : ℕ, 100 < J → ∃ j ≥ J, Erdos687.Y (2 * 2 ^ (4 * j)) < 2 ^ (6 * j)

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_parts_iii_R2_H1_R1.H1 := by
  intro h1 h2 J
  by_cases h : J ≤ 100
  · exact h1 J h
  · exact h2 J (by omega)

end OMA.R_Erdos687_erdos_687_parts_iii_R2_H1_R1_H1_R1
