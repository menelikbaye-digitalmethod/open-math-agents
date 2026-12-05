import OMAStatements.S_mo_374935

/-!
# Norms of two principal logarithms

Mathlib's `Complex.log_neg_one` and `Complex.log_I` give the two logarithms.
Credit: @yintangyang123
-/

theorem OMA.solution : type_of% @OMA.S_mo_374935.main := by
  simp [Complex.log_neg_one, Complex.log_I, norm_mul, norm_div, Real.pi_nonneg]
