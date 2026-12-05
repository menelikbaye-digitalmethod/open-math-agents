import OMAStatements.S_mo_378415
import Mathlib

/-!
# `12` is superabundant

For each `n` from `1` to `11` the inequality `σ(n) * 12 < σ(12) * n` is checked directly.
-/

theorem OMA.solution : type_of% @OMA.S_mo_378415.main := by
  refine ⟨by norm_num, ?_⟩
  intro n h0 h12
  interval_cases n <;> decide +kernel
