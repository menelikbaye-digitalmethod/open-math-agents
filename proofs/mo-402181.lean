import OMAStatements.S_mo_402181

theorem OMA.solution : type_of% @OMA.S_mo_402181.main := by
  intro y t w hw
  refine ⟨?_, ?_⟩
  · have h1 : HasDerivAt (fun s => (w s) ^ 2 - y)
        (2 * w t * (-4 * w t * ((w t) ^ 2 - y))) t := by
      simpa using (hw.pow 2).sub_const y
    have h2 := h1.pow 2
    exact h2.congr_deriv (by ring)
  · have hsq : 0 ≤ (w t * ((w t) ^ 2 - y)) ^ 2 := sq_nonneg _
    nlinarith
