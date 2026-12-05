import OMAStatements.S_mo_120676

theorem OMA.solution : type_of% @OMA.S_mo_120676.main := by
  intro d p A ε hd he hp ha
  have h1 : 0 ≤ d * (p - 2 * d) := mul_nonneg hd (sub_nonneg.mpr hp)
  have h2 := mul_le_mul_of_nonneg_left ha he
  calc
    (4 * ε / Real.pi) * A = ε * (4 / Real.pi * A) := by ring
    _ ≤ ε * d ^ 2 := h2
    _ ≤ d * (p - (2 - ε) * d) := by nlinarith