import OMAStatements.S_mo_288849
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_288849.main := by
  intro x m n
  have e1 : (1 + x ^ 3) = (1 + x) * (1 - x + x ^ 2) := by ring
  have e2 : (1 + x ^ 2 + x ^ 4) = (1 + x + x ^ 2) * (1 - x + x ^ 2) := by ring
  rw [e1, e2]
  simp only [mul_pow, ← add_mul]
  generalize (1 + x) ^ m + (1 + x + x ^ 2) ^ m = a
  generalize (1 + x) ^ n + (1 + x + x ^ 2) ^ n = b
  ring
