import OMAReductions.R_oeis_a238939_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The seven-digit suffix has period 500000. The existing step leaves 81 classes modulo 500.
The hypotheses below only concern exponents in those classes whose seven-digit suffix has no zero.
-/

namespace OMA.R_oeis_a238939_R1_H1_R1

private theorem suffix_period : 3 ^ 500000 % 10 ^ 7 = 1 := by
  rw [show (500000 : ℕ) = 5000 * 100 by decide, pow_mul, Nat.pow_mod]
  decide +kernel

private theorem suffix_reduce (k : ℕ) : 3 ^ k % 10 ^ 7 = 3 ^ (k % 500000) % 10 ^ 7 := by
  conv_lhs => rw [show k = k % 500000 + 500000 * (k / 500000) by omega, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod (3 ^ 500000), suffix_period, one_pow]
  simp

private theorem zero_of_suffix (k : ℕ) (hk : 68 < k) (i : ℕ) (hi : i < 7)
    (hz : (3 ^ (k % 500000) % 10 ^ 7) / 10 ^ i % 10 = 0) :
    0 ∈ Nat.digits 10 (3 ^ k) := by
  apply OMA.R_oeis_a238939_R1.digit_mem i
  · calc
      10 ^ (i + 1) ≤ 10 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 3 ^ 69 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  · have hd : 10 ^ i * 10 ∣ 10 ^ 7 := by
      rw [← pow_succ]
      exact Nat.pow_dvd_pow _ (by omega)
    rw [← suffix_reduce] at hz
    have he : 3 ^ k / 10 ^ i % 10 = (3 ^ k % 10 ^ 7) / 10 ^ i % 10 := by
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (3 ^ k % 10 ^ 7),
        Nat.mod_mod_of_dvd _ hd]
    exact he.trans hz

/-- The lower half of the residual exponent classes modulo 500000. -/
def H1 : Prop := ∀ k : ℕ, 68 < k → k % 500 ∈ ([7, 8, 9, 11, 12, 13, 14, 16, 19, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 39, 43, 44, 45, 46, 47, 48, 52, 53, 56, 57, 58, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 83, 84, 86, 87, 90, 91, 93, 94, 96, 97, 98, 105, 106, 107, 108, 109, 111, 112, 116, 117, 118, 119, 123, 124, 125, 126, 127, 128, 130, 131, 132] : List ℕ) →
    k % 500000 < 250000 →
    (∀ i : ℕ, i < 7 → (3 ^ (k % 500000) % 10 ^ 7) / 10 ^ i % 10 ≠ 0) →
    0 ∈ Nat.digits 10 (3 ^ k)

/-- The upper half of the residual exponent classes modulo 500000. -/
def H2 : Prop := ∀ k : ℕ, 68 < k → k % 500 ∈ ([7, 8, 9, 11, 12, 13, 14, 16, 19, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 39, 43, 44, 45, 46, 47, 48, 52, 53, 56, 57, 58, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 83, 84, 86, 87, 90, 91, 93, 94, 96, 97, 98, 105, 106, 107, 108, 109, 111, 112, 116, 117, 118, 119, 123, 124, 125, 126, 127, 128, 130, 131, 132] : List ℕ) →
    250000 ≤ k % 500000 →
    (∀ i : ℕ, i < 7 → (3 ^ (k % 500000) % 10 ^ 7) / 10 ^ i % 10 ≠ 0) →
    0 ∈ Nat.digits 10 (3 ^ k)

theorem main : H1 → H2 → OMA.R_oeis_a238939_R1.H1 := by
  intro hlo hhi k hk hm
  by_cases hz : ∃ i : ℕ, i < 7 ∧ (3 ^ (k % 500000) % 10 ^ 7) / 10 ^ i % 10 = 0
  · obtain ⟨i, hi, h⟩ := hz
    exact zero_of_suffix k hk i hi h
  · have hn i hi h := hz ⟨i, hi, h⟩
    by_cases hb : k % 500000 < 250000
    · exact hlo k hk hm hb hn
    · exact hhi k hk hm (by omega) hn

end OMA.R_oeis_a238939_R1_H1_R1


