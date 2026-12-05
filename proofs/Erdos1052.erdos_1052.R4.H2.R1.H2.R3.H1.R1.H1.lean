import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H1_R1.H1 := by
  intro q e he
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  by_cases h : q % 3 = 2 ∧ Odd e
  · rw [if_pos h]
    simp only [Nat.factorization_def _ Nat.prime_three]
    have hdiv : 3 ∣ q + 1 := by omega
    have hndiv : ¬ 3 ∣ q := by omega
    simpa [add_comm] using
      (padicValNat.pow_add_pow (p := 3) (x := q) (y := 1)
        (by decide : Odd (3 : ℕ)) hdiv hndiv h.2)
  · rw [if_neg h]
    apply Nat.factorization_eq_zero_of_not_dvd
    have hmod : q ^ e % 3 = 0 ∨ q ^ e % 3 = 1 := by
      rcases (show q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 by omega) with h0 | h1 | h2
      · left
        simp [Nat.pow_mod, h0, Nat.ne_of_gt he]
      · right
        simp [Nat.pow_mod, h1]
      · right
        have hev : Even e := Nat.not_odd_iff_even.mp (fun ho => h ⟨h2, ho⟩)
        obtain ⟨k, rfl⟩ := hev
        rw [← two_mul, pow_mul]
        simp [Nat.pow_mod, h2]
    omega
