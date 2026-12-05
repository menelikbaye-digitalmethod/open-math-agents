import OMAStatements.S_mo_279502

theorem OMA.solution : type_of% @OMA.S_mo_279502.main := by
  intro a c d ha hcd h
  have h0 := h 0
  have h1 := h 1
  have hm := h (-1)
  have han : a ≠ 0 := ne_of_gt ha
  field_simp at h0 h1 hm
  have hp : c * (c + d) = 0 := by
    linear_combination (-1 / 4 : ℝ) * ((c + d) * h1 + hm - 2 * h0)
  exact (mul_eq_zero.mp hp).resolve_right hcd