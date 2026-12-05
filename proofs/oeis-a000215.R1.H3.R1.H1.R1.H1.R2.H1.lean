import OMAReductions.R_oeis_a000215_R1_H3_R1_H1_R1_H1_R2

theorem OMA.solution : OMA.R_oeis_a000215_R1_H3_R1_H1_R1_H1_R2.H1 := by
  intro t _ ht s hs
  have lower : (4 * t) ^ 2 < 16 * t ^ 2 + 1 := by
    calc
      (4 * t) ^ 2 = 16 * t ^ 2 := by ring
      _ < 16 * t ^ 2 + 1 := Nat.lt_succ_self _
  have upper : 16 * t ^ 2 + 1 < (4 * t + 1) ^ 2 := by
    calc
      16 * t ^ 2 + 1 < 16 * t ^ 2 + 1 + 8 * t := by omega
      _ = (4 * t + 1) ^ 2 := by ring
  exact Nat.not_exists_sq' lower upper ⟨s, hs.symm⟩
