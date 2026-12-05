import OMAStatements.S_mo_356183

open OMA.S_mo_356183

theorem OMA.solution : type_of% @OMA.S_mo_356183.main := by
  intro c₁ c₂ u v _ hc _ _
  have h := Real.exp_lt_exp.mpr (show v < v + 1 by linarith)
  have hp := mul_pos (Real.exp_pos u) (mul_pos (sub_pos.mpr hc) (sub_pos.mpr h))
  unfold objective
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [hp]
