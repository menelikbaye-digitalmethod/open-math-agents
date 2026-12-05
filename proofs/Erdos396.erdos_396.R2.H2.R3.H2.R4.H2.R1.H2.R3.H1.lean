import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R3.H1 := by
  intro p q i j hp hi hj1 hc
  refine ⟨by omega, ?_⟩
  have hr := Nat.mod_lt q (pow_pos hp.pos j)
  have hlt : p * (q % p ^ j) + i < p ^ (j + 1) := by
    rw [pow_succ']
    have := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hr)
    nlinarith
  have hsplit : p * q + i = (p * (q % p ^ j) + i) + p ^ (j + 1) * (q / p ^ j) := by
    have he := congrArg (fun x : ℕ => p * x + i) (Nat.mod_add_div q (p ^ j))
    rw [pow_succ']
    nlinarith
  conv_rhs => rw [hsplit]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, pow_succ']
  have := Nat.mul_le_mul_left p hc
  nlinarith
