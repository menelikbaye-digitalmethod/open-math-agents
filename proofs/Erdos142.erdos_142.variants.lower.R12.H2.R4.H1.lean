import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R4
import Mathlib

/-!
# A composite power of two above k

Step H1 of reduction R12.H2.R4 of Erdős 142 (reduction by @JustinFleenor): for every k ≥ 4 that is
not prime, either k = 4 or there is m ≥ 3 with k ≤ 2^m and 2^m not prime. Elementary.

Proof. take m = k: k < 2^k, and 2^k = 2 · 2^(k-1) is a product of two numbers greater than 1.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R4.H1 := by
  intro k hk _
  right
  refine ⟨k, by omega, Nat.lt_two_pow_self.le, ?_⟩
  have e : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h2 : 2 ^ 1 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [e]
  exact Nat.not_prime_mul (by norm_num) (by omega)
