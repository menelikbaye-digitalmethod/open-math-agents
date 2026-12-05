import OMAStatements.S_oeis_a360926

open OMA.S_oeis_a360926

private theorem diagonal_radicand (n : ℕ) :
    4 * (n + 1 + triangular n) = 2 * (n + 1) ^ 2 + 2 * (n + 1) := by
  have twice : 2 * triangular n = n * (n + 1) := by
    rw [triangular, mul_comm 2, Nat.div_mul_cancel (Nat.two_dvd_mul_add_one n)]
  calc
    4 * (n + 1 + triangular n) = 4 * (n + 1) + 2 * (2 * triangular n) := by ring
    _ = 2 * (n + 1) ^ 2 + 2 * (n + 1) := by rw [twice]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a360926.main := by
  rintro ⟨zerothRow, rowShift⟩ n
  cases n with
  | zero =>
    have zeroMoves : Reaches 0 (((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) (0, 0) := rfl
    exact Nat.eq_zero_of_le_zero (Nat.sInf_le zeroMoves)
  | succ n =>
    have shiftedRow := rowShift (n + 1) (n + 1) (by omega)
    have zerothAtShift := zerothRow (n + 1 + triangular n) (by omega)
    rw [a, shiftedRow, show n + 1 - 1 = n by omega, zerothAtShift]
    simp only [diagonalFormula, if_neg (Nat.succ_ne_zero n)]
    rw [diagonal_radicand]
    ac_rfl
