import OMAStatements.S_mo_258111

-- Shortens the trace proof by @cclyles.

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_258111.main := by
  rintro n hn A N Q _ _ hQ ⟨X, hX, h⟩
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have e := congrArg trace h
  simp only [trace_add, trace_sub, trace_zero, trace_mul_comm X A, sub_self, zero_add,
    ← conjTranspose_eq_transpose_of_trivial N] at e
  exact (ne_of_gt (add_pos_of_nonneg_of_pos
    (hX.posSemidef.conjTranspose_mul_mul_same N).trace_nonneg hQ.trace_pos)) e
