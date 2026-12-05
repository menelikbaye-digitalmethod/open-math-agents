import OMAReductions.R_oeis_a080262_R1_H2_R1
import Mathlib

open OMA.S_oeis_a080262

/-! `c^2 - a^2 = 2` is impossible: `c > a` forces `c^2 ≥ a^2 + 2a + 1`, so `a = 0` and `c^2 = 2`. -/

theorem OMA.solution : OMA.R_oeis_a080262_R1_H2_R1.H2 := by
  intro x hx _ ⟨a, ha⟩ ⟨c, hc⟩ _ _
  have hlt : a < c := by nlinarith
  have hle : a + 1 ≤ c := hlt
  have : (a + 1) * (a + 1) ≤ c * c := Nat.mul_le_mul hle hle
  nlinarith
