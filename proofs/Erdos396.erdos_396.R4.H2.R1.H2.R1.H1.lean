import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R1

-- Use the factorial valuation identity to cancel the scaling terms.
-- Credit: @samyycX

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1.H1 := by
  intro p q hp
  have : Fact p.Prime := ⟨hp⟩
  have h (m : ℕ) : padicValNat p m.centralBinom + padicValNat p m.factorial +
      padicValNat p m.factorial = padicValNat p (2 * m).factorial := by
    have e := congrArg (padicValNat p) (Nat.add_choose_mul_factorial_mul_factorial m m)
    simpa only [← two_mul, ← Nat.centralBinom_eq_two_mul_choose,
      padicValNat.mul (mul_ne_zero (Nat.centralBinom_ne_zero _) (Nat.factorial_ne_zero _))
        (Nat.factorial_ne_zero _),
      padicValNat.mul (Nat.centralBinom_ne_zero _) (Nat.factorial_ne_zero _)] using e
  have h₁ := h (p * q)
  have h₂ := h q
  rw [show 2 * (p * q) = p * (2 * q) by ring, padicValNat_factorial_mul,
    padicValNat_factorial_mul] at h₁
  simp only [Nat.factorization_def _ hp]
  omega
