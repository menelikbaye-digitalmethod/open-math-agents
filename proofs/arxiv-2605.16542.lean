import OMAStatements.S_arxiv_2605_16542

open OMA.S_arxiv_2605_16542

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_16542.main := by
  intro n
  induction n with
  | zero => simp [triangularNumber]
  | succ n ih =>
    unfold triangularNumber at ih ⊢
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring