import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R2.H2 := by
  intro p c r hp hdig
  have hpr : 0 < p ^ r := pow_pos hp.pos r
  have hsplit : c % p ^ (r + 1) = p ^ r * ((c / p ^ r) % p) + c % p ^ r := by
    set q := c / p ^ r
    set rem := c % p ^ r
    have h1 : c = p ^ r * q + rem := (Nat.div_add_mod c (p ^ r)).symm
    have h2 : q = p * (q / p) + q % p := (Nat.div_add_mod q p).symm
    have h3 : c = p ^ (r + 1) * (q / p) + (p ^ r * (q % p) + rem) := by
      calc c = p ^ r * q + rem := h1
        _ = p ^ r * (p * (q / p) + q % p) + rem := congrArg (fun x => p ^ r * x + rem) h2
        _ = p ^ r * p * (q / p) + (p ^ r * (q % p) + rem) := by ring
        _ = p ^ (r + 1) * (q / p) + (p ^ r * (q % p) + rem) := by rw [← pow_succ]
    have hrem_lt : rem < p ^ r := Nat.mod_lt c hpr
    have hq_lt : q % p < p := Nat.mod_lt q hp.pos
    have hlt : p ^ r * (q % p) + rem < p ^ (r + 1) := by
      rw [pow_succ]
      have : q % p + 1 ≤ p := hq_lt
      nlinarith
    rw [h3, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [hsplit, pow_succ]
  calc p ^ r * p ≤ p ^ r * (2 * (c / p ^ r % p)) := Nat.mul_le_mul_left (p ^ r) hdig
    _ = 2 * (p ^ r * (c / p ^ r % p)) := by ring
    _ ≤ 2 * (p ^ r * (c / p ^ r % p) + c % p ^ r) := Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)
