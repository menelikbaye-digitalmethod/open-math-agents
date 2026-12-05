import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R4.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R4
-- Credit: @jhkchan
-- H1 := ∀ p m : ℕ, p.Prime → 0 < m → p ∣ m → m.factorization p = (m / p).factorization p + 1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4.H1 := by
-- m = p * c, so the factorization at p is 1 + that of c = m / p.
  intro p m hp hm hdvd
  obtain ⟨c, rfl⟩ := hdvd
  have hc : c ≠ 0 := by
    rintro rfl
    simp at hm
  rw [Nat.mul_div_cancel_left c hp.pos, Nat.factorization_mul hp.ne_zero hc, Finsupp.add_apply,
    hp.factorization_self]
  omega

