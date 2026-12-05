import OMAStatements.S_mo_77022
import Mathlib

open OMA.S_mo_77022

theorem OMA.solution : type_of% @OMA.S_mo_77022.main := by
  refine ⟨⟨by norm_num, by norm_num⟩, fun n s => ?_⟩
  simp only
  have e : (1 - s) * (s ^ n + (1 - s) ^ n) + s * (s ^ n + (1 - s) ^ n) = s ^ n + (1 - s) ^ n := by
    ring
  rw [e, mul_pow, mul_pow, pow_succ]
  ring
