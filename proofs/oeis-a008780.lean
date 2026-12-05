import OMAStatements.S_oeis_a008780
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a008780.main := by
  intro n
  simp only [OMA.S_oeis_a008780.a, OMA.S_oeis_a008780.p]
  simp only [Nat.choose_succ_succ, Nat.choose_one_right]
  norm_num
  omega
