import OMAStatements.S_oeis_a309054

-- S (m + 1) = S m + aZ (-(m + 1)) + aZ m + 2; three steps from 3 m use a (3 m) = 1 and the two recursions.
open Finset OMA.S_oeis_a309054 in
theorem OMA.solution : type_of% @OMA.S_oeis_a309054.main := by
  let S (m : ℕ) := ∑ n ∈ Ico (-(m : ℤ)) m, (aZ n + 1)
  have step (m : ℕ) : S (m + 1) = S m + (a (m + 1) + 1) + (a m + 1) := by
    dsimp [S]
    rw [← sum_Ico_add_eq_sum_Ico_add_one (by omega), ← insert_Ico_add_one_left_eq_Ico (by omega), sum_insert (by simp)]
    simp [aZ, show (-1 + -(m : ℤ)).natAbs = m + 1 by omega]
    omega
  have h (m : ℕ) : a (3 * m) = 1 ∧ a (3 * m + 1) = 2 * a (m + 1) := by cases m <;> simp +arith [a]
  show ∀ m, S (3 * m) = 4 * S m
  exact Nat.rec (by simp [S]) fun m ih => by simp +arith [step, ih, a, h]
