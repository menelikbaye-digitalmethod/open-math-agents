import OMAReductions.R_mo_144208_R1

open OMA.R_mo_144208_R1

theorem bound3 (a : ℕ) (ha : 2 ≤ a) : 9 * (1 + 2 ^ a) ≤ 5 * 3 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ a _ ih => rw [pow_succ, pow_succ]; omega

theorem OMA.solution : OMA.R_mo_144208_R1.H2 := by
  intro a b c ha hb hc h
  have hcab : a * b < c := by
    by_contra hle
    have := size a b c 3 hb (by norm_num) (by omega)
    rw [sum_three, sum_three, h] at this
    exact lt_irrefl _ this
  have h3 : ∀ c, 3 ^ c % 8 = 1 ∨ 3 ^ c % 8 = 3 := fun c => by
    induction c with
    | zero => simp
    | succ c ih => rw [pow_succ]; omega
  have hS : 2 ∣ 1 + 2 ^ a + 3 ^ a := by simp [← even_iff_two_dvd, parity_simps, ha.ne']
  by_cases hb3 : 3 ≤ b
  · have h8 := (pow_dvd_pow 2 hb3).trans (pow_dvd_pow_of_dvd hS b)
    have := pow_dvd_pow 2 (show 3 ≤ c by nlinarith)
    rw [h] at h8
    norm_num at h8 this
    have := h3 c
    omega
  obtain rfl : b = 2 := by omega
  rcases Nat.lt_or_ge a 2 with ha2 | ha2
  · obtain rfl : a = 1 := by omega
    norm_num at h
    have : c < 4 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (show 3 ^ c < 3 ^ 4 by linarith [Nat.zero_le (2 ^ c)])
    interval_cases c <;> simp_all
  · have := Nat.pow_le_pow_right (by norm_num : 0 < 3) (show 2 * a + 1 ≤ c by omega)
    rw [pow_succ, pow_mul'] at this
    nlinarith [bound3 a ha2, pow_pos (by norm_num : 0 < 3) a, Nat.zero_le (2 ^ a), Nat.zero_le (2 ^ c)]
