import OMAStatements.S_oeis_a026002

namespace OMA.S_oeis_a026002

theorem Z i : D i 0 = 1 := by cases i <;> simp [D]

theorem U i j : D (i + 1) (j + 1) = D i (j + 1) + D i j + D (i + 1) j := by simp [D]

theorem T i : D i 2 = 2 * i * i + 2 * i + 1 := by
  have O i : D i 1 = 2 * i + 1 := by
    induction i with | zero => simp [D] | succ i ih => rw [U, ih, Z, Z]; ring
  induction i with | zero => simp [D] | succ i ih => rw [U, ih, O, O]; ring

theorem S : ∀ i j, D i j = D j i
  | 0, j => by rw [Z]; simp [D]
  | i + 1, 0 => by rw [Z]; simp [D]
  | i + 1, j + 1 => by rw [U, U, S i (j + 1), S i j, S (i + 1) j]; ring

theorem K : ∀ i j, 2 * mm i j = D i (j + 2) + D (i + 2) j
  | i, 0 => by simp only [mm]; rw [T, Z]; ring
  | 0, j + 1 => by simp only [mm]; rw [S 2, T]; simp [D]; ring
  | i + 1, j + 1 => by
    simp only [mm]
    rw [U i (j + 2), U (i + 2) j]
    linear_combination K (i + 1) j + K i j + K i (j + 1)

end OMA.S_oeis_a026002

open OMA.S_oeis_a026002 in
theorem OMA.solution : type_of% @OMA.S_oeis_a026002.main := by
  rintro (_ | k) h
  · omega
  have := K k k
  rw [S (k + 2) k] at this
  simp only [m, a, Nat.add_sub_cancel, add_assoc, Nat.reduceAdd]
  omega
