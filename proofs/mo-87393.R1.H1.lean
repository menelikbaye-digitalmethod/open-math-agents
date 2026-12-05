import OMAReductions.R_mo_87393_R1
import Mathlib

-- READY step mo-87393.R1.H1 | PR 116524 | by LB1 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_mo_87393_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨C + 1, by positivity, fun N => ?_⟩
  calc (OMA.S_mo_87393.count N : ℝ) ≤ ((C ^ N : ℕ) : ℝ) := by exact_mod_cast hC N
    _ = (C : ℝ) ^ N := by push_cast; ring
    _ ≤ ((C : ℝ) + 1) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
