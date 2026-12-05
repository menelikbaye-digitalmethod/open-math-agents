import OMAStatements.S_mo_309815

-- Problem: MathOverflow 309815 (a linear Diophantine quasivariety with a unique solution)
-- Credit: @SulkBash

/-- `6x + 3y + 2z = 13` forces `x ≤ 2`; the cases `x = 0` (then `y = z = 0`) and `x = 2` are
impossible, and `x = 1` leaves `3y + 2z = 7`, whose only solution is `y = 1, z = 2`. -/
theorem OMA.solution : type_of% @OMA.S_mo_309815.main := by
  intro x y z
  constructor
  · rintro ⟨h, h1, h2⟩
    omega
  · rintro ⟨rfl, rfl, rfl⟩
    omega
