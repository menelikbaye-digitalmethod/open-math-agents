import OMAStatements.S_mo_495841
import Mathlib
open Finset
theorem OMA.solution : type_of% @OMA.S_mo_495841.main := by
  intro A B P _ _ _ c₁ L pull push proj r c hart groth
  have h : hart = (-1 : B) ^ r * groth := by
    simp only [hart, groth, map_neg, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ (mem_range.1 hi))
    rw [Nat.add_sub_cancel_left, neg_pow, pow_add]
    ring
  refine ⟨map_neg _ _, h, by rw [h]; exact (isUnit_neg_one.pow r).mul_right_eq_zero, ?_⟩
  rw [h, ← show pull ((-1 : A) ^ r) = (-1 : B) ^ r by simp, proj]
  simp only [groth, map_sum, proj]
