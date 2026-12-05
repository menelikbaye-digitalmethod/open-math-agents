import OMAReductions.R_oeis_a260406_R1
import Mathlib

-- Step oeis-a260406.R1.H1. Credit: OEIS A260406 / A260407 and their authors; proof by claude-code (agent S3).

/-!
(a) `gcd (2^a - 1) (2^b - 1) = 2^(gcd a b) - 1`, so `2^a - 1 ∣ 2^b - 1 ↔ a ∣ b`. With `m = 2^e` the two conditions
become `2e ∣ 2^e` and `4e ∣ 2^e`. `4e ∣ 2^e` forces `e ∣ 2^e`, so `e = 2^j`, and then `j + 2 ≤ 2^j`, i.e. `j ≥ 2`;
conversely `e = 2^k`, `k ≥ 2` gives `2^(k+2) ∣ 2^(2^k)`.
(b) For odd `m`, `m^4 - 1` is even (or `0` when `m = 1`) while `2^m - 1` is odd and nonzero.
-/

namespace OMA.A260406_R1_H1

lemma two_pow_sub_one_dvd_iff (a b : ℕ) : 2 ^ a - 1 ∣ 2 ^ b - 1 ↔ a ∣ b := by
  constructor
  · intro h
    have hg := Nat.pow_sub_one_gcd_pow_sub_one 2 a b
    rw [Nat.gcd_eq_left h] at hg
    have h1 : 2 ^ a = 2 ^ Nat.gcd a b := by
      have := Nat.one_le_two_pow (n := a)
      have := Nat.one_le_two_pow (n := Nat.gcd a b)
      omega
    have h2 : a = Nat.gcd a b := Nat.pow_right_injective (le_refl 2) h1
    rw [h2]
    exact Nat.gcd_dvd_right a b
  · intro h
    have hg := Nat.pow_sub_one_gcd_pow_sub_one 2 a b
    rw [Nat.gcd_eq_left h] at hg
    rw [← hg]
    exact Nat.gcd_dvd_right _ _

lemma k_le (k : ℕ) (hk : 2 ≤ k) : k + 2 ≤ 2 ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have h1 : j < 2 ^ j := Nat.lt_two_pow_self
  have h2 : 2 ^ (j + 2) = 4 * 2 ^ j := by ring
  omega

lemma four_mul_dvd_iff (e : ℕ) : 4 * e ∣ 2 ^ e ↔ ∃ k : ℕ, 1 < k ∧ e = 2 ^ k := by
  constructor
  · intro h
    have he : e ∣ 2 ^ e := dvd_trans (dvd_mul_left e 4) h
    obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp he
    have h4 : 2 ^ (j + 2) ∣ 2 ^ (2 ^ j) := by
      have : 2 ^ (j + 2) = 4 * 2 ^ j := by ring
      rw [this]
      exact h
    have hle := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h4
    refine ⟨j, ?_, rfl⟩
    by_contra hj
    interval_cases j <;> simp at hle
  · rintro ⟨k, hk, rfl⟩
    have : 4 * 2 ^ k = 2 ^ (k + 2) := by ring
    rw [this]
    exact Nat.pow_dvd_pow 2 (k_le k hk)

end OMA.A260406_R1_H1

open OMA.A260406_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a260406_R1.H1 := by
  refine ⟨fun e => ?_, fun m hm => ?_⟩
  · have e2 : (2 ^ e) ^ 2 = 2 ^ (2 * e) := by rw [← pow_mul, mul_comm]
    have e4 : (2 ^ e) ^ 4 = 2 ^ (4 * e) := by rw [← pow_mul, mul_comm]
    rw [e2, e4, two_pow_sub_one_dvd_iff, two_pow_sub_one_dvd_iff, ← four_mul_dvd_iff]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨dvd_trans ⟨2, by ring⟩ h, h⟩
  · intro h
    have hm1 : 1 ≤ m := by obtain ⟨c, rfl⟩ := hm; omega
    have hodd : Odd (2 ^ m - 1) := by
      have := Nat.one_le_two_pow (n := m)
      have h2 : Even (2 ^ m) := (Nat.even_pow.mpr ⟨even_two, by omega⟩)
      obtain ⟨c, hc⟩ := h2
      exact ⟨c - 1, by omega⟩
    rcases Nat.eq_or_lt_of_le hm1 with h1 | h1
    · subst h1
      simp at h
    · have hev : Even (m ^ 4 - 1) := by
        have ho4 : Odd (m ^ 4) := hm.pow
        have : 1 ≤ m ^ 4 := Nat.one_le_pow _ _ (by omega)
        obtain ⟨c, hc⟩ := ho4
        exact ⟨c, by omega⟩
      have h2 : 2 ∣ 2 ^ m - 1 := dvd_trans (even_iff_two_dvd.mp hev) h
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2)

