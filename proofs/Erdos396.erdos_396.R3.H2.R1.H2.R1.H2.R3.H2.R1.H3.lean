import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R3_H2_R1

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R3.H2.R1.H3: hypothesis H3 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R3.H2.R1

/-! Write q = p^j and n = q(n/q) + n mod q. Then 2n/q = 2(n/q) + 2(n mod q)/q, and the last quotient is 0 or 1. It equals 1 exactly when q is at most 2(n mod q). -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R3_H2_R1.H3 := by
  intro n p j hp
  have hq : 0 < p ^ j := pow_pos hp j
  generalize p ^ j = q at hq ⊢
  have hr : n % q < q := Nat.mod_lt n hq
  have h1 := Nat.div_add_mod n q
  have hd : 2 * n = 2 * (n % q) + q * (2 * (n / q)) := by rw [mul_left_comm]; omega
  have he : (2 * n) / q = 2 * (n % q) / q + 2 * (n / q) := by
    rw [hd, Nat.add_mul_div_left _ _ hq]
  rw [he]
  have hlt : 2 * (n % q) / q < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hiff : q ≤ 2 * (n % q) ↔ 1 ≤ 2 * (n % q) / q := by
    rw [Nat.le_div_iff_mul_le hq]; simp
  omega
