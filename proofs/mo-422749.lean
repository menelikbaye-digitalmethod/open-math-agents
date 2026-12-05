import OMAStatements.S_mo_422749

-- Problem: MathOverflow 422749 (sums of two squares for powers of 1 + c^2)
-- Credit: @SulkBash

/-- Positivity, `1 < c`, and `k^(2m+1) = (k^m)^2 * (1 + c^2) = (k^m)^2 + (c k^m)^2` for `k = 1 + c^2`. -/
theorem OMA.solution : type_of% @OMA.S_mo_422749.main := by
  intro c m hc
  have hp : 0 < (1 + c ^ 2) ^ m := by positivity
  refine ⟨hp, ?_, ?_⟩
  · have := Nat.mul_lt_mul_of_pos_right hc hp
    simpa using this
  · ring
