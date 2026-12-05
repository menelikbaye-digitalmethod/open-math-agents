import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R3.H4 := by
  intro a
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  rcases Nat.even_or_odd a with ⟨b,rfl⟩ | ho
  · have hm : (2^(b+b)+1)%3=2 := by
      rw [← two_mul, pow_mul, Nat.add_mod, Nat.pow_mod]
      norm_num
    rw [padicValNat.eq_zero_of_not_dvd (by omega)]
    omega
  · have h := padicValNat.pow_add_pow (p := 3) (x := 2) (y := 1)
      (by decide : Odd 3) (by decide) (by decide) ho
    norm_num at h
    omega
