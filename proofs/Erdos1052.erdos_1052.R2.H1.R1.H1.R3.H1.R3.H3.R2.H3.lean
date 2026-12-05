import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R3_H3_R2

/-!
# Powers of two plus one are odd

For `a ≥ 1` the number `2 ^ a + 1` is odd, so its `2`-adic valuation is zero.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R3_H3_R2.H3 := by
  intro a ha
  have heven : Even (2 ^ a) := by
    by_cases h0 : a = 0
    · omega
    · exact (Nat.even_pow' h0).mpr (by decide)
  have hmod : (2 ^ a + 1) % 2 = 1 := by
    obtain ⟨m, hm⟩ := heven
    have h2 : 2 ^ a = 2 * m := by omega
    omega
  refine ⟨?_, ?_⟩
  · have hd : ¬ 2 ∣ 2 ^ a + 1 := by
      intro d
      obtain ⟨m, hm⟩ := d
      have : 2 ^ a = 2 * m := by omega
      omega
    exact Nat.factorization_eq_zero_of_not_dvd (by
      have : 1 + 2 ^ a = 2 ^ a + 1 := by ring
      omega)
  · rw [add_comm]
    exact Even.one_add heven
