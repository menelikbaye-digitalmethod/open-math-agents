import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R3_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H1.R3.H1.R1.H2: an odd p with e even or p = 1 mod 4 has p ^ e = 1 mod 4, so 1 + p ^ e = 2 mod 4.

namespace A8V2

theorem v2_eq_one_of_even_or_mod4 {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : Even e ∨ p % 4 = 1) : (1 + p ^ e).factorization 2 = 1 := by
  have hp_odd : p % 2 = 1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2; omega
  have hmod4 : p ^ e % 4 = 1 := by
    rcases h with ⟨k, rfl⟩ | h1
    · have h2 : (p * p) % 4 = 1 := by
        have : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases this with h1 | h1 <;> (rw [Nat.mul_mod, h1]; try norm_num)
      rw [← two_mul, pow_mul, pow_two, Nat.pow_mod, h2, one_pow]; try norm_num
    · rw [Nat.pow_mod, h1, one_pow]; try norm_num
  have h2dvd : 2 ∣ 1 + p ^ e := by omega
  have hnot4 : ¬ (2 ^ 2 ∣ 1 + p ^ e) := by omega
  have hlo : 1 ≤ (1 + p ^ e).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp h2dvd
  have hhi : ¬ 2 ≤ (1 + p ^ e).factorization 2 := fun hle =>
    hnot4 ((Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr hle)
  omega

end A8V2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R3_H1_R1.H2 :=
  fun _ _ hp hp2 h => A8V2.v2_eq_one_of_even_or_mod4 hp hp2 h
