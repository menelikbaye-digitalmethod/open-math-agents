import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R2
import Mathlib

lemma sq_mod4 (p : ℕ) (h : p % 2 = 1) (k : ℕ) : (p * p) ^ k % 4 = 1 := by
  have h1 : p * p % 4 = 1 := by
    have : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases this with h | h <;> simp [Nat.mul_mod, h]
  rw [Nat.pow_mod, h1]; simp

lemma stepA : ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) → (1 + p ^ e).factorization 2 = 1 := by
  intro p e hp hp2 h
  have hodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
  have h4 : p ^ e % 4 = 1 := by
    rcases h with ⟨k, rfl⟩ | h
    · have : p ^ (k + k) = (p * p) ^ k := by rw [← two_mul, pow_mul, sq]
      rw [this]; exact sq_mod4 p hodd k
    · rw [Nat.pow_mod, h]; simp
  obtain ⟨m, hm⟩ : ∃ m, 1 + p ^ e = 2 * (2 * m + 1) := ⟨(1 + p ^ e) / 4, by omega⟩
  rw [hm, Nat.factorization_mul (by norm_num) (by omega)]
  have h0 : (2 * m + 1).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
  simp [Nat.prime_two.factorization_self, h0]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R2.H1 := stepA
