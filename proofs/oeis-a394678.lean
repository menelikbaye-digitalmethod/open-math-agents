import OMAStatements.S_oeis_a394678

open Nat

theorem OMA.solution : type_of% @OMA.S_oeis_a394678.main := by
  intro n hn1 hn4 hpr
  unfold OMA.S_oeis_a394678.a at hpr
  obtain rfl | h2 := hn1.eq_or_lt
  · norm_num at hpr
  have h := mul_factorial_pred (n := n) (by omega)
  have : n + 1 ≤ n ^ 2 := by nlinarith
  by_cases hn : n.Prime
  · obtain ⟨_ | m, hm⟩ : n ∣ (n - 1)! + 1 := by
      simp [← ZMod.natCast_eq_zero_iff, (prime_iff_fac_equiv_neg_one (by omega)).1 hn]
    · omega
    have : n * (n - 1)! + n = n ^ 2 * m + n ^ 2 := by linear_combination n * hm
    rw [show (n)! - 1 = n ^ 2 - n - 1 + n ^ 2 * m by omega, add_mul_mod_self_left, mod_eq_of_lt (by omega)] at hpr
    exact ⟨hn, hpr⟩
  obtain ⟨a, ⟨b, hb⟩, ha, hab⟩ := exists_dvd_of_not_prime2 h2 hn
  have : 2 ≤ b := by nlinarith
  have : 2 * a + 2 * b ≤ a * b + 4 := by nlinarith
  obtain ⟨_ | k, hk⟩ : n ∣ (n - 1)! := hb ▸ (mul_dvd_mul (dvd_factorial (by omega) le_rfl) (dvd_factorial (by omega) le_rfl)).trans ((factorial_mul_factorial_dvd_factorial_add _ _).trans (factorial_dvd_factorial (by omega)))
  · simp [factorial_ne_zero] at hk
  have : n * (n - 1)! = n ^ 2 * k + n ^ 2 := by rw [hk]; ring
  rw [show (n)! - 1 = n ^ 2 - 1 + n ^ 2 * k by omega, add_mul_mod_self_left, mod_eq_of_lt (by omega)] at hpr
  have := hpr.eq_one_or_self_of_dvd _ (sub_one_dvd_pow_sub_one n 2)
  omega
