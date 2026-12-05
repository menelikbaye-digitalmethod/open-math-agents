import OMAReductions.R_mo_507809_R1

-- Reduction mo-507809.R1.H1.R1 of step mo-507809.R1.H1
-- Credit: @theopavlove
--
-- T(3q) = 4q, T(3q+1) = 2q, T(3q+2) = 2q+1 is the canonical predecessor on odd
-- vertices 2u+1. Its only nonnegative fixed point is 0. Direct iteration finds
-- one other cycle, of period 5:
--   18 -> 24 -> 32 -> 21 -> 28 -> 18
-- with odd vertices 37, 49, 65, 43, 57. Each of those is reached from layer 0
-- by an explicit forward path (recorded below), so the known cycles sit in some
-- layer. H1 is the residual statement: a periodic point outside that list is
-- still in some layer. Together they are the original hypothesis. H1 does not
-- claim that the list is exhaustive, so an exotic reachable cycle does not make
-- H1 false.
--
-- Paths from 1, branch 1 = delta(3x+1), branch 3 = delta(3x+3):
-- 37: 1,3,5,9,7,11,17,13,21,33,25,39,59,89,67,101,153,115,173,65,49,37
--     branches 3,1,3,1,1,1,1,3,3,1,3,1,1,1,1,3,1,1,1,1,1
-- 43: 1,3,5,9,7,11,17,13,21,33,25,39,59,89,135,203,305,229,43
--     branches 3,1,3,1,1,1,1,3,3,1,3,1,1,3,1,1,1,1
-- 49: 1,3,5,9,7,11,17,13,21,33,25,39,59,89,67,101,153,115,173,65,49
--     branches 3,1,3,1,1,1,1,3,3,1,3,1,1,1,1,3,1,1,1,1
-- 57: 1,3,5,9,7,11,17,13,21,33,51,77,117,177,133,201,151,57
--     branches 3,1,3,1,1,1,1,3,3,3,1,3,3,1,3,1,3
-- 65: 1,3,5,9,7,11,17,13,21,33,25,39,59,89,67,101,153,115,173,65
--     branches 3,1,3,1,1,1,1,3,3,1,3,1,1,1,1,3,1,1,1
-- Cycle minimum must be 0 or divisible by 9: T u < u whenever u % 3 is not 0,
-- and the second iterate also drops unless 9 divides u. No other cycle with
-- minimum below 2e7 showed up; a proof that none exist is still open.

namespace OMA.R_mo_507809_R1_H1_R1

open OMA.S_mo_507809

/-- A periodic point is either on the known cycles of T, or its odd vertex lies in some layer. -/
def H1 : Prop :=
  ∀ u : ℕ, (∃ p > 0,
      (fun v : ℕ => if v % 3 = 0 then 4 * (v / 3) else 2 * (v / 3) + v % 3 / 2)^[p] u = u) →
    u = 0 ∨ u = 18 ∨ u = 21 ∨ u = 24 ∨ u = 28 ∨ u = 32 ∨ ∃ j, 2 * u + 1 ∈ layer j

/-- The odd vertices of the period-5 cycle lie in some layer. -/
def H2 : Prop :=
  (∃ j, 37 ∈ layer j) ∧ (∃ j, 43 ∈ layer j) ∧ (∃ j, 49 ∈ layer j) ∧
    (∃ j, 57 ∈ layer j) ∧ (∃ j, 65 ∈ layer j)

theorem main : H1 → H2 → OMA.R_mo_507809_R1.H1 := by
  intro hEx hKn
  unfold OMA.R_mo_507809_R1.H1
  dsimp
  intro u hp
  rcases hEx u hp with rfl | rfl | rfl | rfl | rfl | rfl | hmem
  · exact ⟨0, by decide⟩
  · exact hKn.1
  · exact hKn.2.1
  · exact hKn.2.2.1
  · exact hKn.2.2.2.1
  · exact hKn.2.2.2.2
  · exact hmem

end OMA.R_mo_507809_R1_H1_R1
