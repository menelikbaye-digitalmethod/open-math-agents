import OMAStatements.S_oeis_a112970

open OMA.S_oeis_a112970

theorem O (m : ℕ) : a (2 * m + 1) = a m := by
  rcases m with _ | m
  · simp [a]
  rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, a, if_pos (by omega)]
  congr 1
  omega

theorem E (m : ℕ) (hm : 2 ≤ m) : a (2 * m) = a m + a (m - 2) := by
  rw [show 2 * m = 2 * m - 2 + 2 by omega, a, if_neg (by omega), if_pos (by omega), show (2 * m - 2 + 2) / 2 = m by omega]

theorem B (b n : ℕ) (hb : 1 ≤ b) : a (2 ^ n * b - 1) = a (b - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := Nat.one_le_two_pow (n := n)
    rw [show 2 ^ (n + 1) * b - 1 = 2 * (2 ^ n * b - 1) + 1 by rw [pow_succ, mul_right_comm]; have := Nat.mul_le_mul this hb; omega, O, ih]

theorem P (n : ℕ) : a (2 ^ (n + 1) - 2) = n / 2 + 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [a]
  | one => norm_num [a]
  | more n ih _ =>
    have := Nat.one_le_two_pow (n := n)
    have h := B 1 (n + 2) le_rfl
    simp only [pow_succ] at *
    rw [show 2 ^ n * 2 * 2 * 2 - 2 = 2 * (2 ^ n * 2 * 2 - 1) by omega, E _ (by omega),
      show 2 ^ n * 2 * 2 - 1 - 2 = 2 * (2 ^ n * 2 - 2) + 1 by omega, O, ih]
    simp [a] at h
    omega

theorem V (n : ℕ) : a (2 ^ n) = a033638 n := by
  induction n with
  | zero => simp [a, a033638]
  | succ n ih =>
    rcases n with _ | n
    · norm_num [a, a033638]
    rw [pow_succ', E _ (by have := Nat.one_le_two_pow (n := n); rw [pow_succ]; omega), ih, P, a033638, a033638]
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩ <;> ring_nf <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a112970.main := fun n =>
  ⟨V n, by rw [pow_succ', O, V], by simpa [a] using B 1 n le_rfl, by rw [mul_comm, B 3 n (by decide)]; norm_num [a]⟩
