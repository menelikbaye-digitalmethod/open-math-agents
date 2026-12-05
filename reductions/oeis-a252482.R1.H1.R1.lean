import OMAReductions.R_oeis_a252482_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The last ten decimal digits are periodic after the first ten exponents. -/

namespace OMA.R_oeis_a252482_R1_H1_R1

private theorem cycle : 12 ^ (10 + 7812500) % 10 ^ 10 = 12 ^ 10 % 10 ^ 10 := by
  have p500 : 12 ^ 500 % 10 ^ 10 = 2739429376 := by decide +kernel
  have p2500 : 12 ^ 2500 % 10 ^ 10 = 548709376 := by
    rw [show (2500 : ℕ) = 500 * 5 by decide, pow_mul, Nat.pow_mod, p500]
    decide +kernel
  have p12500 : 12 ^ 12500 % 10 ^ 10 = 5595109376 := by
    rw [show (12500 : ℕ) = 2500 * 5 by decide, pow_mul, Nat.pow_mod, p2500]
    decide +kernel
  have p62500 : 12 ^ 62500 % 10 ^ 10 = 827109376 := by
    rw [show (62500 : ℕ) = 12500 * 5 by decide, pow_mul, Nat.pow_mod, p12500]
    decide +kernel
  have p312500 : 12 ^ 312500 % 10 ^ 10 = 6987109376 := by
    rw [show (312500 : ℕ) = 62500 * 5 by decide, pow_mul, Nat.pow_mod, p62500]
    decide +kernel
  have p1562500 : 12 ^ 1562500 % 10 ^ 10 = 7787109376 := by
    rw [show (1562500 : ℕ) = 312500 * 5 by decide, pow_mul, Nat.pow_mod, p312500]
    decide +kernel
  have p7812500 : 12 ^ 7812500 % 10 ^ 10 = 1787109376 := by
    rw [show (7812500 : ℕ) = 1562500 * 5 by decide, pow_mul, Nat.pow_mod, p1562500]
    decide +kernel
  rw [pow_add, Nat.mul_mod, p7812500]
  decide +kernel

private theorem step (n : ℕ) (h : 10 ≤ n) :
    12 ^ (n + 7812500) % 10 ^ 10 = 12 ^ n % 10 ^ 10 := by
  obtain ⟨c, rfl⟩ : ∃ c, n = 10 + c := ⟨n - 10, by omega⟩
  rw [show 10 + c + 7812500 = (10 + 7812500) + c by ring,
    pow_add, Nat.mul_mod, cycle, ← Nat.mul_mod, ← pow_add]

private theorem iterate (a q : ℕ) (ha : 10 ≤ a) :
    12 ^ (a + 7812500 * q) % 10 ^ 10 = 12 ^ a % 10 ^ 10 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show a + 7812500 * (q + 1) = a + 7812500 * q + 7812500 by ring, step _ (by omega), ih]

private theorem reduce_suffix (n : ℕ) (hn : 10 ≤ n) :
    12 ^ n % 10 ^ 10 = 12 ^ (7812500 + n % 7812500) % 10 ^ 10 := by
  rw [← step n hn,
    show n + 7812500 = (7812500 + n % 7812500) + 7812500 * (n / 7812500) by omega,
    iterate _ _ (by omega)]

private theorem success (n : ℕ) (hn : 26 < n) (i : ℕ) (hi : i < 10)
    (h : (12 ^ (7812500 + n % 7812500) % 10 ^ 10) / 10 ^ i % 10 = 0) :
    0 ∈ Nat.digits 10 (12 ^ n) := by
  apply OMA.R_oeis_a252482_R1.digit_mem i
  · calc
      10 ^ (i + 1) ≤ 10 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 12 ^ 27 := by norm_num
      _ ≤ 12 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  · have he : 12 ^ n / 10 ^ i % 10 = (12 ^ n % 10 ^ 10) / 10 ^ i % 10 := by
      have hd : 10 ^ i * 10 ∣ 10 ^ 10 := by
        rw [← pow_succ]
        exact Nat.pow_dvd_pow _ (by omega)
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (12 ^ n % 10 ^ 10),
        Nat.mod_mod_of_dvd _ hd]
    rw [he, reduce_suffix n (by omega)]
    exact h

/-- The lower half of the exponent classes whose suffix has no target digit. -/
def H1 : Prop := ∀ n : ℕ, 26 < n → n % 500 ∈ ([0, 1, 3, 5, 6, 8, 10, 12, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 29, 30, 35, 36, 37, 39, 40, 41, 42, 43, 44, 46, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 62, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 75, 77, 81, 82, 83, 84, 85, 86, 88, 89, 91, 92, 93, 94, 95, 96, 97, 99, 100, 102, 103, 104, 105, 106, 108, 109, 111, 112, 114, 115, 117, 119, 120, 121, 122, 123, 124] : List ℕ) →
    n % 7812500 < 3906250 →
    (∀ i : ℕ, i < 10 → (12 ^ (7812500 + n % 7812500) % 10 ^ 10) / 10 ^ i % 10 ≠ 0) →
    0 ∈ Nat.digits 10 (12 ^ n)

/-- The upper half of the exponent classes whose suffix has no target digit. -/
def H2 : Prop := ∀ n : ℕ, 26 < n → n % 500 ∈ ([0, 1, 3, 5, 6, 8, 10, 12, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 29, 30, 35, 36, 37, 39, 40, 41, 42, 43, 44, 46, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 62, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 75, 77, 81, 82, 83, 84, 85, 86, 88, 89, 91, 92, 93, 94, 95, 96, 97, 99, 100, 102, 103, 104, 105, 106, 108, 109, 111, 112, 114, 115, 117, 119, 120, 121, 122, 123, 124] : List ℕ) →
    3906250 ≤ n % 7812500 →
    (∀ i : ℕ, i < 10 → (12 ^ (7812500 + n % 7812500) % 10 ^ 10) / 10 ^ i % 10 ≠ 0) →
    0 ∈ Nat.digits 10 (12 ^ n)

theorem main : H1 → H2 → OMA.R_oeis_a252482_R1.H1 := by
  intro hlo hhi n hk hm
  by_cases h : ∃ i : ℕ, i < 10 ∧ (12 ^ (7812500 + n % 7812500) % 10 ^ 10) / 10 ^ i % 10 = 0
  · obtain ⟨i, hi, hd⟩ := h
    exact success n hk i hi hd
  · have noDigit i hi hd := h ⟨i, hi, hd⟩
    by_cases hh : n % 7812500 < 3906250
    · exact hlo n hk hm hh noDigit
    · exact hhi n hk hm (by omega) noDigit

end OMA.R_oeis_a252482_R1_H1_R1
