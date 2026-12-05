import OMAReductions.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1

namespace OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1_H1_R1

/-- La mitad inferior del intervalo de Oppermann en cuadrados de primos impares. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p →
    ∃ q : ℕ, q.Prime ∧ p * (p - 1) < q ∧ q < p ^ 2

/-- Una cota de brecha de exponente dos tercios en potencias de orden al menos tres. -/
def H2 : Prop :=
  ∀ p e : ℕ, p.Prime → Odd p → 3 ≤ e →
    ∃ q : ℕ, q.Prime ∧ q ≤ p ^ e ∧ (p ^ e - q) ^ 3 < (p ^ e) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1.H1 := by
  intro hsquare hgap p e hp ho he
  by_cases he2 : e = 2
  · subst e
    obtain ⟨q, hq, hlo, hhi⟩ := hsquare p hp ho
    exact ⟨q, hq, by simpa using hlo, hhi.le⟩
  · have he3 : 3 ≤ e := by omega
    obtain ⟨q, hq, hhi, hqgap⟩ := hgap p e hp ho he3
    have hpow : (p ^ e) ^ 2 ≤ (p ^ (e - 1)) ^ 3 := by
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right hp.pos (by omega)
    have hwidth : p ^ e - q < p ^ (e - 1) := by
      by_contra! h
      exact (hqgap.trans_le hpow).not_ge (Nat.pow_le_pow_left h 3)
    have hsplit : p ^ e = p ^ (e - 1) * (p - 1) + p ^ (e - 1) := by
      calc
        p ^ e = p ^ (e - 1 + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ e)]
        _ = p ^ (e - 1) * p := pow_succ _ _
        _ = p ^ (e - 1) * ((p - 1) + 1) := by rw [Nat.sub_add_cancel hp.one_lt.le]
        _ = _ := by rw [Nat.mul_add, Nat.mul_one]
    exact ⟨q, hq, by omega, hhi⟩

end OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1_H1_R1
