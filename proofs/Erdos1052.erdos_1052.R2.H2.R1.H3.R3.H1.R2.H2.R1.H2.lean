import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H1.R2.H2.R1
-- Credit: @TKainZero
-- H2 := ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →     (1 + p ^ e).factorization 2 = 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R2_H2_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R2_H2_R1.H2
  intro p e hp hp2 he
  have hodd : p % 2 = 1 := (hp.eq_one_or_self_of_dvd 2 |>.mt (by omega) |> fun h => by
    rcases Nat.even_or_odd p with ⟨k, hk⟩ | ⟨k, hk⟩
    · exfalso
      have h2 : 2 ∣ p := ⟨k, by omega⟩
      rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
    · omega)
  have hpe : p ^ e % 4 = 1 := by
    rcases he with ⟨k, hk⟩ | h1
    · have hsq : (p ^ 2) % 4 = 1 := by
        have : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases this with h | h <;> simp [Nat.pow_mod, h]
      have : e = 2 * k := by omega
      rw [this, pow_mul, Nat.pow_mod, hsq, one_pow]; rfl
    · rw [Nat.pow_mod, h1, one_pow]; rfl
  have hm : (1 + p ^ e) = 2 * ((1 + p ^ e) / 2) := by omega
  have hmodd : ¬ 2 ∣ (1 + p ^ e) / 2 := by omega
  have hm0 : (1 + p ^ e) / 2 ≠ 0 := by omega
  rw [hm, Nat.factorization_mul (by norm_num) hm0, Finsupp.add_apply,
    Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd hmodd]
