import OMAStatements.S_oeis_a104934

open OMA.S_oeis_a104934 in
theorem k : ∀ n, 2 * a (n+1) = b (n+1) + c n ∧ 2 * a (n+2) = b (n+2) + c (n+1)
  | 0 => ⟨rfl, rfl⟩
  | n+1 => ⟨(k n).2, by have := k n; simp only [a, b, c] at *; omega⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a104934.main := by
  refine ⟨rfl, ?_⟩
  rintro (_|m) h
  · omega
  · exact (k m).1
