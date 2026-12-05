import OMAStatements.S_mo_236533

-- Original proof: @ivillar (#12752); shorter proof: @Smarcastic (#33968).
-- Uses the same constant stochastic matrix; all four properties simplify together.
theorem OMA.solution : type_of% @OMA.S_mo_236533.main := by
  intro n m hn A _ hA
  refine ⟨.of fun _ _ => 1 / n, ?_⟩
  simp [Matrix.mul_apply, ← Finset.sum_mul, hA, hn.ne']
