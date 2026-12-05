import OMAReductions.R_oeis_a341658_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a341658_R1.H2 := by
  intro h
  have hcount : ((13 : ℕ) ^ 2 - 1).divisors.card = 16 := by decide
  have hne : (16 : ℕ) ≠ 32 := by decide
  exact (hne (hcount.symm.trans h.2.1)).elim
