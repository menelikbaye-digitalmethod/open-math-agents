import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R3_H2_R3
import Mathlib

namespace OMAStepProof

lemma pow_mod4 (p e : ℕ) (hp : Odd p) (h : Even e ∨ p % 4 = 1) : p ^ e % 4 = 1 := by
  rcases h with ⟨k, rfl⟩ | h
  · rw [← two_mul, pow_mul, Nat.pow_mod]
    have : p ^ 2 % 4 = 1 := by
      obtain ⟨j, rfl⟩ := hp; ring_nf; omega
    rw [this]; simp
  · rw [Nat.pow_mod, h]; simp

lemma v2_one (p e : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h : Even e ∨ p % 4 = 1) :
    (1 + p ^ e).factorization 2 = 1 := by
  have hm := pow_mod4 p e (hp.eq_two_or_odd'.resolve_left h2) h
  have h1 : 2 ∣ 1 + p ^ e := by omega
  have h2' : ¬ 2 ^ 2 ∣ 1 + p ^ e := by norm_num; omega
  have a := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).1 h1
  have b := mt (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).2 h2'
  omega

end OMAStepProof

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R3_H2_R3.H1 := by
  intro p e hp hp2 he
  exact OMAStepProof.v2_one p e hp hp2 he
