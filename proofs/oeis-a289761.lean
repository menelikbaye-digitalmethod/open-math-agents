import OMAStatements.S_oeis_a289761

open PowerSeries OMA.S_oeis_a289761

theorem L (k : ℕ) : a (k + 6) = a k + 4 * k + 18 := by
  simp [a, add_sq]; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a289761.main := by
  constructor
  · intro n h
    rw [show n = n - 10 + 10 by omega]
    simp [L]; ring
  · rw [mul_assoc]; congr 1; ring_nf
    ext (_|_|_|_|_|_|_|_|m) <;> simp [coeff_mul_X_pow', ← map_ofNat C, L, add_assoc, add_comm 2] <;> norm_num [a] <;> ring
