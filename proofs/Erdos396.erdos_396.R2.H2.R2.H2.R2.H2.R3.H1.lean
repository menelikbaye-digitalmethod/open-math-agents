import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R3

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R3
-- Credit: @futurum-dev

/-! Uses q mod p^(j+1) = q mod p^j + p^j d_j. The least carrying position j + 1 has a large digit d_j
(the lower part is below p^j / 2), and a large digit d_r forces a carry at position r + 1. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R3.H1 := by
  intro p q hp
  constructor
  · rintro ⟨j, hj1, hj⟩
    induction j with
    | zero => omega
    | succ j ih =>
      rw [Nat.mod_pow_succ, pow_succ] at hj
      by_cases h : 1 ≤ j ∧ p ^ j ≤ 2 * (q % p ^ j)
      · exact ih h.1 h.2
      · refine ⟨j, ?_⟩
        have hlt : 2 * (q % p ^ j) < p ^ j := by
          rcases Nat.eq_zero_or_pos j with rfl | hj0
          · simp [Nat.mod_one]
          · omega
        by_contra hd
        have hd' : 2 * (q / p ^ j % p) + 1 ≤ p := by omega
        have h3 := Nat.mul_le_mul_left (p ^ j) hd'
        nlinarith
  · rintro ⟨r, hr⟩
    refine ⟨r + 1, by omega, ?_⟩
    rw [Nat.mod_pow_succ, pow_succ]
    have h3 := Nat.mul_le_mul_left (p ^ r) hr
    nlinarith [Nat.zero_le (q % p ^ r)]
