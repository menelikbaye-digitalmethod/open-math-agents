import OMAStatements.S_mo_331740

/-! Bézout's identity follows directly from Mathlib's coprimality characterization. -/

theorem OMA.solution : type_of% @OMA.S_mo_331740.main := by
  intro a b
  simpa [IsCoprime, mul_comm] using (@Int.isCoprime_iff_gcd_eq_one a b)
