import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2_H2_R2
import Mathlib
-- READY step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R2.H2.R2.H1 | PR 95464 | by LB1 (claude-code, claude-opus-5-5)
open Finset
namespace LB2k1052
theorem fac2 : ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) → (1 + p ^ e).factorization 2 = 1 := by
  intro p e hp hp2 hcase
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hodd' : p % 2 = 1 := Nat.odd_iff.mp hodd
  have h4 : p ^ e % 4 = 1 := by
    rcases hcase with ⟨k, hk⟩ | h
    · have hpk : Odd (p ^ k) := hodd.pow
      have hpk' : p ^ k % 2 = 1 := Nat.odd_iff.mp hpk
      have : p ^ e = (p ^ k) ^ 2 := by rw [hk, ← two_mul, pow_mul']
      rw [this, Nat.pow_mod]
      have : p ^ k % 4 = 1 ∨ p ^ k % 4 = 3 := by omega
      rcases this with h' | h' <;> rw [h'] <;> norm_num
    · rw [Nat.pow_mod, h]
      simp
  obtain ⟨m, hm⟩ : ∃ m, 1 + p ^ e = 2 * m := ⟨(1 + p ^ e) / 2, by omega⟩
  have hmodd : ¬ 2 ∣ m := by omega
  have hm0 : m ≠ 0 := by omega
  rw [hm, Nat.factorization_mul (by norm_num) hm0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hmodd, Nat.prime_two.factorization_self]
end LB2k1052
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2_H2_R2.H1 :=
  LB2k1052.fac2