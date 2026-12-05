import OMAStatements.S_mo_77514

open Real

theorem OMA.solution : type_of% @OMA.S_mo_77514.main := by
  intro k
  let a : ℝ := 4*k+1
  have ha : a ≠ 0 := by dsimp [a]; exact_mod_cast (show 4*k+1 ≠ 0 by omega)
  refine ⟨fun y => cos (a*y), ⟨0, ⟨le_rfl, by positivity⟩, by simp⟩, fun x _ => ?_⟩
  rw [intervalIntegral.integral_comp_mul_left cos ha, integral_cos,
    show a*(π/2-x)=π/2-a*x+k*(2*π) by dsimp [a]; ring, sin_add_int_mul_two_pi, sin_pi_div_two_sub]
  simp [a,one_div]
