import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R3_H3_R3
import Mathlib.NumberTheory.Padics.PadicVal.Basic

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R1.H3.R3.H3.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R1.H3.R3.H3.R3
-- Credit: @cristianuibar
-- H1 := ∀ m p : ℕ, p.Prime → p ∣ m → m ≠ 0 → padicValNat p m = padicValNat p (m / p) + 1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R3_H3_R3.H1 := by
  intro m p hp hdiv hm
  haveI : Fact p.Prime := ⟨hp⟩
  have h1 : 1 ≤ padicValNat p m := one_le_padicValNat_of_dvd hm hdiv
  have hsub : padicValNat p (m / p) = padicValNat p m - 1 := padicValNat.div hdiv
  omega
