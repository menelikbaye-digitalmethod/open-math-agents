import OMAReductions.R_oeis_a014573_R1_H1_R2
import Mathlib

-- Step oeis-a014573.R1.H1.R2.H2: hypothesis H2 of reduction oeis-a014573.R1.H1.R2
-- Credit: @altock

theorem OMA.solution : OMA.R_oeis_a014573_R1_H1_R2.H2 := by
  unfold OMA.R_oeis_a014573_R1_H1_R2.H2
  intro x hx hd h8 hcut
  exact OMA.R_oeis_a014573_R1_H1_R2.partner_unless_forced_squares x hx h8
    ((by norm_num : 9 ∣ (1806 : ℕ) ^ 2).trans hd) hcut
