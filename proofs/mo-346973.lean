import OMAStatements.S_mo_346973
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_346973.main := by
  intro a b c ha hb hc
  apply Int.one_le_abs
  intro h
  have h' : (a : ℤ) ^ 3 + (b : ℤ) ^ 3 = (c : ℤ) ^ 3 := by linarith
  exact fermatLastTheoremThree a b c ha.ne' hb.ne' hc.ne' (by exact_mod_cast h')
