import OMAStatements.S_arxiv_2306_15300

-- Problem: Bertrand's postulate (arXiv:2306.15300)
-- Credit: @uchiha-asha

/-- Bertrand's postulate is `Nat.exists_prime_lt_and_le_two_mul` in Mathlib. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_15300.main := fun n h =>
  Nat.exists_prime_lt_and_le_two_mul n h.ne'
