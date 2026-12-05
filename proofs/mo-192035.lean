import OMAStatements.S_mo_192035
open OMA.S_mo_192035
theorem OMA.solution : type_of% @OMA.S_mo_192035.main := by
  intro m a _ k hk
  simp [entropy, ← Finset.mul_sum, mul_div_mul_left _ _ hk.ne']
