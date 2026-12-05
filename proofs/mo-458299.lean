import OMAStatements.S_mo_458299
import Mathlib
open OMA.S_mo_458299

theorem OMA.solution : type_of% @OMA.S_mo_458299.main := by
  intro M N P _ _ _ T
  unfold cube
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro d _
  simp only [pow_two, dot, Finset.sum_mul, Finset.mul_sum]
  repeat' (apply Finset.sum_congr rfl; intro _ _)
  ring
