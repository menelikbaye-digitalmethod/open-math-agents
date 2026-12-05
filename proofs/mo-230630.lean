import OMAStatements.S_mo_230630

open OMA.S_mo_230630 Matrix

-- Induction on n: rewrite M^(n+1) v as M (M^n v), replace M^n v by the IH, then split on the row index.
theorem OMA.solution : type_of% @OMA.S_mo_230630.main := by
  intro w F _ _ _ b _ r n R
  induction n
  apply Fin.cases <;> simp [*]
  next n ih =>
    rw [pow_succ', ← mulVec_mulVec, ← funext ih]
    apply Fin.cases <;> simp [mulVec, transition, dotProduct, add_mul, Finset.sum_add_distrib, Pi.single_apply, r, b, pow_succ']
