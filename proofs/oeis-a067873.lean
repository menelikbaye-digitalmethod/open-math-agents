import OMAStatements.S_oeis_a067873

open OMA.S_oeis_a067873 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a067873.main) := by
  intro h
  have := h 170 ⟨by decide, 3211, 171, 3, 13, by decide⟩ (by decide)
  change 2 < (28899 : ℕ).primeFactorsList.length - (28899 : ℕ).primeFactorsList.toFinset.card at this
  rw [show Nat.primeFactorsList 28899 = [3, 3, 13, 13, 19] by simp] at this
  revert this
  decide
