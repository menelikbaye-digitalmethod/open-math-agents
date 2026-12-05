import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R1_H2_R3

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R3.H3.R1.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R3.H3.R1.H2.R3
-- Credit: @idyllize

-- v_p(m) = v_p(m / p) + 1 when p is prime and p divides m != 0: write m = p * k.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R1_H2_R3.H1 := by
  intro m p hp hpm hm
  haveI := Fact.mk hp
  obtain ⟨k, rfl⟩ := hpm
  have hk : k ≠ 0 := by
    rintro rfl
    exact hm (Nat.mul_zero p)
  rw [Nat.mul_div_cancel_left k hp.pos, padicValNat.mul hp.ne_zero hk, padicValNat.self hp.one_lt]
  omega
