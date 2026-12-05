import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R3

-- Credit: @eltociear
-- With n % p = i, n - i = n - n % p, which is a multiple of p (Nat.dvd_sub_mod).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R3.H3 := by
  intro n p i _ _ h
  subst h
  exact Nat.dvd_sub_mod n
