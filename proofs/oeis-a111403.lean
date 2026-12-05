import OMAStatements.S_oeis_a111403

open OMA.S_oeis_a111403

theorem e (k) : A002716 (2*k+2) = A002716 (2*k+1) ^ 2 - 3 * A002716 (2*k+1) + 3 := by
  rw [A002716, if_pos (by omega)]

theorem o : ∀ n, A002716 (2*n+1) = 2^2^(n+1) + 1
  | 0 => by simp [A002716]
  | n+1 => by
    rw [show 2*(n+1)+1 = 2*n+1+2 by ring, A002716, if_neg (by omega), e, o n, pow_succ 2 (n+1), pow_mul]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a111403.main := by
  rintro (_|k)
  · simp [a, f, A002716]
  · rw [show 2*(k+1) = 2*k+2 by ring, e, o]; simp [a, f]; ring
