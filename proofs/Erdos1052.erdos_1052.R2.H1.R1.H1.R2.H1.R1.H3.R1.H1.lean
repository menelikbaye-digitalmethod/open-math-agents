import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1

/-! A shorter proof using the merged classification for small two-adic exponents. -/

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R1.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R1.H3.R1
-- Credit: @william-dk
-- H1 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     0 < padicValNat 2 n ∧ 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1.H1 := by
  intro n hn
  rw [← Nat.factorization_def n Nat.prime_two]
  have ha : 0 < n.factorization 2 := by
    by_contra h
    have hz : n.factorization 2 = 0 := by omega
    have hc := OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn (by omega)
    rcases hc with rfl | rfl | rfl <;> norm_num [Nat.factorization_eq_zero_iff] at hz
  refine ⟨ha, ?_⟩
  obtain ⟨Q, _, _, hsplit, hbalance⟩ :=
    OMA.R_Erdos1052_erdos_1052_R2.odd_component_data hn
  simp only [if_neg (Nat.ne_of_gt ha)] at hbalance
  have hdiv : 2 ^ n.factorization 2 + 1 ∣ 2 * n := by
    rw [← hbalance, add_comm 1]
    exact dvd_mul_right _ _
  have hodd : Odd (2 ^ n.factorization 2 + 1) := by
    exact (Nat.even_pow.mpr ⟨by decide, ha.ne'⟩).add_one
  have hcop : (2 ^ n.factorization 2 + 1).Coprime (2 * 2 ^ n.factorization 2) :=
    hodd.coprime_two_right.mul_right (hodd.coprime_two_right.pow_right _)
  have hdiv' : 2 ^ n.factorization 2 + 1 ∣ ∏ q ∈ Q, q := by
    apply hcop.dvd_of_dvd_mul_left
    have heq := congrArg (fun k : ℕ => 2 * k) hsplit
    simpa only [mul_assoc] using (heq ▸ hdiv)
  have hquot := congrArg (fun k : ℕ => k / 2 ^ n.factorization 2) hsplit
  rw [Nat.mul_div_cancel_left _ (pow_pos (by decide : 0 < (2 : ℕ)) _)] at hquot
  rwa [hquot]
