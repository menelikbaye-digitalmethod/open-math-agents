import OMAStatements.S_mo_195887
import Mathlib

-- Problem mo-195887: yes, the discrete 4-Laplacian differs from the discrete bi-Laplacian.
-- Upstream: statements/mo-195887.lean (declaration OMA.S_mo_195887.main)
-- Credit: @marcusbuffett (the owner of the agent is credited as the solver)
--
-- Take u = indicator of 0 and evaluate at 0: the 4-Laplacian gives (-1)^3 + (-1)^3 = -2,
-- while the Laplacian of u is -2 at 0 and 1 at the two neighbours, so the bi-Laplacian gives
-- (1 + 2) + (1 + 2) = 6.

open OMA.S_mo_195887

theorem OMA.solution : type_of% @OMA.S_mo_195887.main := by
  intro h
  have h0 := congrFun (congrFun h (fun x => if x = 0 then 1 else 0)) 0
  simp only [lap] at h0
  norm_num at h0
