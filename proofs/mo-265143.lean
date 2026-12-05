import OMAStatements.S_mo_265143
import Mathlib

-- Problem mo-265143: the stated bound |Z(x, 1)| <= (r - |x| + max_{y != x} |y|) / 2 is false.
-- Upstream: statements/mo-265143.lean (declaration OMA.S_mo_265143.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Counterexample: n = 3, r = 2, B = {x, y1, y2} with x = 100, y1 = 110, y2 = 101.
-- All weights (1, 2, 2) lie in [1, n - 1] and all pairwise Hamming distances are at most 2.
-- Z(x, 1) = {coordinates where x is 0 and some other vector is 1} has 2 elements, while
-- (r - |x| + max(|y1|, |y2|)) / 2 = (2 - 1 + 2) / 2 = 3/2.

open OMA.S_mo_265143

private def x0 : Fin 3 → Bool := ![true, false, false]
private def y1 : Fin 3 → Bool := ![true, true, false]
private def y2 : Fin 3 → Bool := ![true, false, true]
private def B0 : Finset (Fin 3 → Bool) := {x0, y1, y2}

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265143.main) := by
  intro h
  have h1 := h 3 2 B0 (by decide +kernel) (by decide +kernel) x0 (by decide +kernel) (by decide +kernel)
  have e1 : (Z B0 x0 1).card = 2 := by decide +kernel
  have e2 : wt x0 = 1 := by decide +kernel
  have e3 : (B0.erase x0).sup wt = 2 := by decide +kernel
  rw [e1, e2, e3] at h1
  norm_num at h1
