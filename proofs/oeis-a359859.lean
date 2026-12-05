import OMAStatements.S_oeis_a359859
import Mathlib

-- At n = 1 the grid has two points, each the centre of exactly one circle (squared radius 1),
-- so there are 2 circles, while 4 * a001859 0 = 4 * (0 + 1 / 4) = 0 in natural division.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a359859.main) := by
  intro h
  have h1 := h 1 Nat.one_pos
  have hc : (OMA.S_oeis_a359859.circles 1).card = 2 := by decide
  have hr : 4 * OMA.S_oeis_a359859.a001859 (1 - 1) = 0 := by decide
  omega
