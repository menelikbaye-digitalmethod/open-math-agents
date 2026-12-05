import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1
-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H2.R1.H4.R1.H4.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H2.R1.H4.R1.H4.R1
-- Credit: @muhuuh

/-!
The unitary factor `1 + z ^ e` of a prime `z ∣ n` divides `2 * n` by the balance equation, and
`e % (2 * d) = d` makes `e / d` odd, so `z ^ d + 1 ∣ z ^ e + 1`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1.H1 := by
  intro n z d h hz hzn hl
  have hn : n ≠ 0 := h.2.ne'
  have hmem : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn⟩
  have hd := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hmem
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h] at hd
  have hu : z ^ n.factorization z + 1 ∣ 2 * n := by
    rw [add_comm]
    exact hd
  have hdm := Nat.div_add_mod (n.factorization z) (2 * d)
  rw [hl] at hdm
  obtain ⟨j, hj⟩ : ∃ j, 2 * d * j + d = n.factorization z := ⟨_, hdm⟩
  have e2 : n.factorization z = d * (2 * j + 1) := by rw [← hj]; ring
  have hlay : z ^ d + 1 ∣ z ^ n.factorization z + 1 := by
    rw [e2, pow_mul]
    simpa using (show Odd (2 * j + 1) from ⟨j, rfl⟩).nat_add_dvd_pow_add_pow (z ^ d) 1
  exact hlay.trans hu
