import OMAStatements.S_mo_418008

open OMA.S_mo_418008

theorem OMA.solution : type_of% @OMA.S_mo_418008.main := by
  constructor
  · intro r s
    simp [boxed]
  · intro r s t
    have h : (r : ℚ) + s + t + 1 ≠ 0 := by positivity
    simp only [boxed, Finset.prod_range_succ, Finset.prod_mul_distrib]
    field_simp [h]
