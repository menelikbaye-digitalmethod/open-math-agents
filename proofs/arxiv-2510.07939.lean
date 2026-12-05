import OMAStatements.S_arxiv_2510_07939

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_07939.main := by
  intro n
  unfold OMA.S_arxiv_2510_07939.IsSumOfFourSquares
  first
  | exact Nat.sum_four_squares n
  | obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares n
    exact ⟨a,b,c,d,h.symm⟩
  | exact?