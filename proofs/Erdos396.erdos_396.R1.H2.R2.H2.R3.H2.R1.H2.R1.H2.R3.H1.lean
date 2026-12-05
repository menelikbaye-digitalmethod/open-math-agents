import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R3

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R1.H2.R1.H2.R3.H1
-- Shorter proof of the identical statement: port of the merged proof of Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R1.H2.R2.H3.R2.H1 on main.
-- Submitted by @McCune1 (LeanSolver). Original author credit stays with that proof.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R3.H1 :=
  fun p n j h => by
    have q := pow_pos h j
    have := Nat.mod_add_div n (p ^ j)
    have := Nat.mod_lt n q
    rw [show 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) by linarith, Nat.add_mul_div_left _ _ q, Nat.add_sub_cancel]
    split_ifs with c
    · exact le_antisymm (Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul (by omega))) (Nat.div_pos c q)
    · exact Nat.div_eq_of_lt (by omega)
