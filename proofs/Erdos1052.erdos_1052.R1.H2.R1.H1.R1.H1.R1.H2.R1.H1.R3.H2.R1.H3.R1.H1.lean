import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3_H2_R1_H3_R1

/-! Original proof: m-miyawaki-m (git author); this is a shorter version of it. Each conjunct
`a % m = t → r ∣ 2 ^ a + 1` follows from `2 ^ m ≡ 1 [MOD r]` and `r ∣ 2 ^ t + 1`, both checked by `decide`. -/

theorem d {m t r a : ℕ} (h : a % m = t) (hm : 2 ^ m ≡ 1 [MOD r] := by decide)
    (ht : r ∣ 2 ^ t + 1 := by decide) : r ∣ 2 ^ a + 1 := by
  rw [← Nat.div_add_mod a m, h, pow_add, pow_mul]
  exact Nat.modEq_zero_iff_dvd.1 ((((hm.pow _).mul_right _).add_right 1).trans
    (by simpa using Nat.modEq_zero_iff_dvd.2 ht))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3_H2_R1_H3_R1.H1 := by
  intro a; and_intros <;> exact fun h => d h
