import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R2_H2_R2
import Mathlib

/-!
# Step `H2` of the reduction `Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H2.R2.H2.R2`

For `p ≡ 3 (mod 4)` and `Odd e`, write `e = 2 m + 1`: `p ^ e ≡ p * (p ^ 2) ^ m ≡ 3 (mod 4)`
and `3 + 1 ≡ 0`, so `4 ∣ 1 + p ^ e`; the valuation is at least `2` by
`Nat.Prime.pow_dvd_iff_le_factorization`.
-/

-- Credit: @TnzGit

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R2_H2_R2.H2 := by
  intro p e hp hp2 h3 he
  obtain ⟨m, rfl⟩ := (odd_iff_exists_bit1 (α := ℕ)).2 he
  rw [Nat.pow_add, Nat.pow_mul, Nat.pow_one]
  have hsq : p ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod, h3]
  have hk : (p ^ 2) ^ m % 4 = 1 := by
    rw [Nat.pow_mod, hsq, Nat.one_pow]
  have hsum : (1 + (p ^ 2) ^ m * p) % 4 = 0 := by
    rw [Nat.add_mod, Nat.mul_mod, hk, h3]
  have hn : 1 + (p ^ 2) ^ m * p ≠ 0 := by positivity
  have hd : 2 ^ 2 ∣ 1 + (p ^ 2) ^ m * p := by
    rw [show (2:ℕ) ^ 2 = 4 by norm_num]
    exact Nat.dvd_of_mod_eq_zero hsum
  exact (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp hd
