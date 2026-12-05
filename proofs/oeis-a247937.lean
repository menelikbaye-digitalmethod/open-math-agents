import OMAStatements.S_oeis_a247937

-- A = 0: u 0 alternates 0, 1, 0, 1, ... (two-step induction), so for n = 3 the sum u 0 m + u 0 3 is 1 or 2,
-- which no m + 3 > 3 divides; hence the set is empty, not infinite.
open OMA.S_oeis_a247937 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a247937.main) := fun h => by
  obtain ⟨m, hm, hd⟩ := (h 0 (by decide) 3 (by decide)).nonempty
  have bounds (i : ℕ) : 0 ≤ u 0 i ∧ u 0 i ≤ 1 := by
    induction i using Nat.twoStepInduction <;> simp_all [u]
  have := bounds m
  have := Int.le_of_dvd (show 0 < u 0 m + 1 by omega) hd
  omega
