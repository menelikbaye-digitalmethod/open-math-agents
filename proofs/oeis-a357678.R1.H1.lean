import OMAReductions.R_oeis_a357678_R1
import Mathlib

/-!
Write `n = 2 ^ k * m` with `m` odd. If `m > 1`, then `10 ^ 2 ^ k + 1` is a proper divisor of
`10 ^ n + 1` (sum of two odd powers), so `10 ^ n + 1` is not prime. Hence `m = 1`.
-/

theorem OMA.solution : OMA.R_oeis_a357678_R1.H1 := by
  intro n hn hp
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show n ≠ 0 by omega)
  by_cases h1 : m = 1
  · exact ⟨k, by rw [h1, mul_one]⟩
  exfalso
  have hdvd : 10 ^ 2 ^ k + 1 ∣ 10 ^ (2 ^ k * m) + 1 := by
    have h := Odd.nat_add_dvd_pow_add_pow (10 ^ 2 ^ k) 1 hm
    rwa [one_pow, ← pow_mul] at h
  have hm2 : 2 ≤ m := by
    have := hm.pos
    omega
  have hk : 0 < 2 ^ k := Nat.two_pow_pos k
  have hexp : 2 ^ k < 2 ^ k * m := by nlinarith
  have hpow : 10 ^ 2 ^ k < 10 ^ (2 ^ k * m) := Nat.pow_lt_pow_right (by norm_num) hexp
  have hone : 1 ≤ 10 ^ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
  exact Nat.not_prime_of_dvd_of_lt hdvd (by omega) (by omega) hp
