import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2

-- Shorter proof (the first solve keeps its credit).
-- With n = i + p m and i < p, n mod p^(j+1) = i + p (m mod p^j); as 2i < p, a carry of n at level j+1 is a carry of m at level j (j = 0 never carries).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2.H1 := by
  intro p i n hp hi hin ⟨m, hm⟩
  rw [hm, Nat.mul_div_cancel_left _ (by omega)]
  have key : ∀ j, n % p ^ (j + 1) = i + p * (m % p ^ j) := by
    intro j
    have q := Nat.mod_lt m (pow_pos (by omega : 0 < p) j)
    have e : n = i + p * (m % p ^ j) + p ^ (j + 1) * (m / p ^ j) := by
      conv_lhs => rw [show n = i + p * m by omega, ← Nat.mod_add_div m (p ^ j)]
      ring
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by rw [pow_succ']; nlinarith)]
  constructor
  · rintro ⟨_ | k, hj, h⟩
    · omega
    rw [key] at h
    rcases k with _ | k
    · simp only [pow_zero, Nat.mod_one, zero_add, pow_one, mul_zero, add_zero] at h
      omega
    refine ⟨k + 1, by omega, ?_⟩
    rw [pow_succ' p (k + 1)] at h
    have : p * p ^ (k + 1) < p * (2 * (m % p ^ (k + 1)) + 1) := by nlinarith
    have := Nat.lt_of_mul_lt_mul_left this
    omega
  rintro ⟨k, hk, h⟩
  exact ⟨k + 1, by omega, by rw [key, pow_succ']; nlinarith⟩
