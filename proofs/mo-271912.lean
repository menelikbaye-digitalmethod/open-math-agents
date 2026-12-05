import OMAStatements.S_mo_271912

/-!
# The one-dimensional block similarity condition as a quadratic in `t`

Multiply `d - (a + b / t - t c)` by `t ≠ 0`: the product is `c t^2 + (d - a) t - b`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_271912.main := by
  intro a b c d t ht
  field_simp
  constructor <;> intro h <;> linarith only [h]
