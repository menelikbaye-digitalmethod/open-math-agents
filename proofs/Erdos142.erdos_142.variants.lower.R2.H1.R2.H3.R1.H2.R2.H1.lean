import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R1.H2.R2.H1
-- Credit: @weed1231
-- The rounding argument is also used in our four-term companion proof.

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R2.H1 := by
  intro x hx
  have hx0 : 0 ≤ x := by linarith
  have hc := Nat.ceil_lt_add_one hx0
  push_cast
  linarith
