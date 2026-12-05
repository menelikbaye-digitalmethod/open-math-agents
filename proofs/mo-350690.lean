import OMAStatements.S_mo_350690

theorem OMA.solution : type_of% @OMA.S_mo_350690.main := by
  intro n hn x hx
  have h1 : (n : ℝ) * x ^ (n - 1) = 0 := (hasDerivAt_pow n x).unique hx
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : x ^ (n - 1) = 0 := (mul_eq_zero.mp h1).resolve_left hn0
  have hexp : n - 1 ≠ 0 := by omega
  have hx0 : x = 0 := (pow_eq_zero_iff hexp).mp hpow
  rw [hx0]
  exact zero_pow (by omega)
