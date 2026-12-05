import OMAStatements.S_mo_394678

theorem OMA.solution : type_of% @OMA.S_mo_394678.main := by
  intro x q φ hq hqx hφ
  have hqpos : 0 < q := by linarith
  have hx1 : 1 < x := lt_trans hq hqx
  have hxpos : 0 < x := by linarith
  have hlx : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
  have hlq : Real.log q < Real.log x := Real.log_lt_log hqpos hqx
  have hsub : Real.log x - Real.log q ≠ 0 := sub_ne_zero.mpr hlq.ne'
  have hsub1 : 1 - Real.log q / Real.log x ≠ 0 := by
    intro h
    apply hsub
    have h1 : Real.log q / Real.log x = 1 := by linarith
    have h2 : Real.log q = Real.log x := (div_eq_one_iff_eq hlx).mp h1
    exact sub_eq_zero.mpr h2.symm
  rw [Real.log_div hxpos.ne' hqpos.ne']
  field_simp [hφ, hlx, hsub, hsub1]
