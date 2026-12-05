import OMAStatements.S_mo_431214

-- Proof of mo-431214: ∫_l^u (a x^2 + b x + c) dx = a (u^3 - l^3)/3 + b (u^2 - l^2)/2 + c (u - l),
-- and subtracting the trapezoid value leaves -a (u - l)^3 / 6 by `ring`.

theorem OMA.solution : type_of% @OMA.S_mo_431214.main := by
  intro a b c l u
  have h : ∫ x in l..u, (a * x ^ 2 + b * x + c) =
      a * ((u ^ 3 - l ^ 3) / 3) + b * ((u ^ 2 - l ^ 2) / 2) + c * (u - l) := by
    rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
      integral_id, intervalIntegral.integral_const]
    · simp only [smul_eq_mul]; ring
    all_goals (apply Continuous.intervalIntegrable; fun_prop)
  rw [h]
  ring
