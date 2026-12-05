import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H1_R2
import Mathlib

lemma sq_mod4 (p : ℕ) (h : p % 2 = 1) (k : ℕ) : (p * p) ^ k % 4 = 1 := by
  have h1 : p * p % 4 = 1 := by
    have : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases this with h | h <;> simp [Nat.mul_mod, h]
  rw [Nat.pow_mod, h1]; simp

lemma stepB : ∀ p e : ℕ, p.Prime → p ≠ 2 → p % 4 = 3 → Odd e → 2 ≤ (1 + p ^ e).factorization 2 := by
  intro p e hp hp2 h3 ⟨k, hk⟩
  subst hk
  have hodd : p % 2 = 1 := by omega
  have e1 : p ^ (2 * k + 1) = (p * p) ^ k * p := by rw [pow_succ, pow_mul, sq]
  have h4 : p ^ (2 * k + 1) % 4 = 3 := by
    rw [e1, Nat.mul_mod, sq_mod4 p hodd k, h3]
  have hd : 2 ^ 2 ∣ 1 + p ^ (2 * k + 1) := by norm_num; omega
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hd

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H1_R2.H2 := stepB
