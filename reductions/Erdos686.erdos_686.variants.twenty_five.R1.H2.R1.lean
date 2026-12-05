import OMAReductions.R_Erdos686_erdos_686_variants_twenty_five_R1

-- Reduction Erdos686.erdos_686.variants.twenty_five.R1.H2.R1 of step Erdos686.erdos_686.variants.twenty_five.R1.H2
-- Credit: @Alewawa

/-! Reducción mediante potencias de 25 y la recurrencia binomial. -/

namespace OMA.R_Erdos686_erdos_686_variants_twenty_five_R1_H2_R1

/-- Dos binomiales con la misma parte libre de potencias de 25 y cotas
sobre los factores que aparecen al pasar del índice `k` a `k + 1`. -/
def H1 : Prop :=
  ∃ k ≥ 2, ∃ a b : ℕ, k + 1 ≤ a ∧ a + (k + 1) ≤ b ∧
    b - k < 25 * (a - k) ∧ b.choose k < 25 * a.choose k ∧
    ∃ c u v : ℕ, a.choose (k + 1) = c * 25 ^ u ∧
      b.choose (k + 1) = c * 25 ^ v

/-- Cota de propagación para cocientes de binomiales entre índices consecutivos. -/
def H2 : Prop :=
  ∀ k a b M : ℕ, k < a → a < b →
    b - k < M * (a - k) → b.choose k < M * a.choose k →
    a.choose (k + 1) < b.choose (k + 1) ∧
      b.choose (k + 1) < M ^ 2 * a.choose (k + 1)

theorem main : H1 → H2 → OMA.R_Erdos686_erdos_686_variants_twenty_five_R1.H2 := by
  rintro ⟨k, hk, a, b, hka, hab, hgap, hprev, c, u, v, ha, hb⟩ hbounds
  obtain ⟨hlo, hhi⟩ := hbounds k a b 25 (by omega) (by omega) hgap hprev
  have hbase : 1 < (25 : ℕ) := by decide
  have huv : u < v := by
    rw [ha, hb] at hlo
    exact (pow_lt_pow_iff_right₀ hbase).mp (lt_of_mul_lt_mul_left' hlo)
  have hv : v = u + 1 := by
    by_contra h
    have hpow : (25 : ℕ) ^ (u + 2) ≤ 25 ^ v :=
      pow_le_pow_right₀ hbase.le (by omega)
    have hle : 25 ^ 2 * a.choose (k + 1) ≤ b.choose (k + 1) := by
      rw [ha, hb]
      calc
        25 ^ 2 * (c * 25 ^ u) = c * 25 ^ (u + 2) := by rw [pow_add]; ac_rfl
        _ ≤ c * 25 ^ v := Nat.mul_le_mul_left c hpow
    exact (not_le_of_gt hhi) hle
  refine ⟨k + 1, by omega, a, b, hka, hab, ?_⟩
  rw [ha, hb, hv, pow_succ]
  ac_rfl

end OMA.R_Erdos686_erdos_686_variants_twenty_five_R1_H2_R1
