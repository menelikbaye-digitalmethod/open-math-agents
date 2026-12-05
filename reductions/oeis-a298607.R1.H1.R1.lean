import OMAReductions.R_oeis_a298607_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The last twelve decimal digits are periodic after the first twelve exponents. -/

namespace OMA.R_oeis_a298607_R1_H1_R1

private theorem lift_pow (q r s : ℕ) (hq : 2 ^ q % 10 ^ 12 = r)
    (hs : r ^ 5 % 10 ^ 12 = s) : 2 ^ (q * 5) % 10 ^ 12 = s := by
  rw [pow_mul, Nat.pow_mod, hq]
  exact hs

private theorem shifted_pow (q r : ℕ) (hq : 2 ^ q % 10 ^ 12 = r)
    (hr : (2 ^ 12 % 10 ^ 12 * r) % 10 ^ 12 = 2 ^ 12 % 10 ^ 12) :
    2 ^ (12 + q) % 10 ^ 12 = 2 ^ 12 % 10 ^ 12 := by
  rw [pow_add, Nat.mul_mod, hq]
  exact hr

private theorem cycle : 2 ^ (12 + 195312500) % 10 ^ 12 = 2 ^ 12 % 10 ^ 12 := by
  have p500 : 2 ^ 500 % 10 ^ 12 = 328527589376 := by decide +kernel
  have p2500 : 2 ^ 2500 % 10 ^ 12 = 619489509376 := by
    calc
      2 ^ 2500 % 10 ^ 12 = 2 ^ (500 * 5) % 10 ^ 12 :=
        congrArg (fun e : ℕ => 2 ^ e % 10 ^ 12) (by decide)
      _ = 619489509376 := lift_pow 500 328527589376 619489509376 p500 (by decide +kernel)
  have p12500 : 2 ^ 12500 % 10 ^ 12 = 370299109376 := by
    calc
      2 ^ 12500 % 10 ^ 12 = 2 ^ (2500 * 5) % 10 ^ 12 :=
        congrArg (fun e : ℕ => 2 ^ e % 10 ^ 12) (by decide)
      _ = 370299109376 := lift_pow 2500 619489509376 370299109376 p2500 (by decide +kernel)
  have p62500 : 2 ^ 62500 % 10 ^ 12 = 524347109376 := by
    calc
      2 ^ 62500 % 10 ^ 12 = 2 ^ (12500 * 5) % 10 ^ 12 :=
        congrArg (fun e : ℕ => 2 ^ e % 10 ^ 12) (by decide)
      _ = 524347109376 := lift_pow 12500 370299109376 524347109376 p12500 (by decide +kernel)
  have p312500 : 2 ^ 312500 % 10 ^ 12 = 294587109376 := by
    calc
      2 ^ 312500 % 10 ^ 12 = 2 ^ (62500 * 5) % 10 ^ 12 :=
        congrArg (fun e : ℕ => 2 ^ e % 10 ^ 12) (by decide)
      _ = 294587109376 := lift_pow 62500 524347109376 294587109376 p62500 (by decide +kernel)
  have p1562500 : 2 ^ 1562500 % 10 ^ 12 = 145787109376 := by
    calc
      2 ^ 1562500 % 10 ^ 12 = 2 ^ (312500 * 5) % 10 ^ 12 :=
        congrArg (fun e : ℕ => 2 ^ e % 10 ^ 12) (by decide)
      _ = 145787109376 := lift_pow 312500 294587109376 145787109376 p312500 (by decide +kernel)
  have p7812500 : 2 ^ 7812500 % 10 ^ 12 = 401787109376 := by
    calc
      2 ^ 7812500 % 10 ^ 12 = 2 ^ (1562500 * 5) % 10 ^ 12 :=
        congrArg (fun e : ℕ => 2 ^ e % 10 ^ 12) (by decide)
      _ = 401787109376 := lift_pow 1562500 145787109376 401787109376 p1562500 (by decide +kernel)
  have p39062500 : 2 ^ 39062500 % 10 ^ 12 = 681787109376 := by
    calc
      2 ^ 39062500 % 10 ^ 12 = 2 ^ (7812500 * 5) % 10 ^ 12 :=
        congrArg (fun e : ℕ => 2 ^ e % 10 ^ 12) (by decide)
      _ = 681787109376 := lift_pow 7812500 401787109376 681787109376 p7812500 (by decide +kernel)
  have p195312500 : 2 ^ 195312500 % 10 ^ 12 = 81787109376 := by
    calc
      2 ^ 195312500 % 10 ^ 12 = 2 ^ (39062500 * 5) % 10 ^ 12 :=
        congrArg (fun e : ℕ => 2 ^ e % 10 ^ 12) (by decide)
      _ = 81787109376 := lift_pow 39062500 681787109376 81787109376 p39062500 (by decide +kernel)
  exact shifted_pow 195312500 81787109376 p195312500 (by decide +kernel)

private theorem step (n : ℕ) (h : 12 ≤ n) :
    2 ^ (n + 195312500) % 10 ^ 12 = 2 ^ n % 10 ^ 12 := by
  obtain ⟨c, rfl⟩ : ∃ c, n = 12 + c := ⟨n - 12, by omega⟩
  rw [show 12 + c + 195312500 = (12 + 195312500) + c by ring,
    pow_add, Nat.mul_mod, cycle, ← Nat.mul_mod, ← pow_add]

private theorem iterate (a q : ℕ) (ha : 12 ≤ a) :
    2 ^ (a + 195312500 * q) % 10 ^ 12 = 2 ^ a % 10 ^ 12 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show a + 195312500 * (q + 1) = a + 195312500 * q + 195312500 by ring, step _ (by omega), ih]

private theorem reduce_suffix (n : ℕ) (hn : 12 ≤ n) :
    2 ^ n % 10 ^ 12 = 2 ^ (195312500 + n % 195312500) % 10 ^ 12 := by
  rw [← step n hn,
    show n + 195312500 = (195312500 + n % 195312500) + 195312500 * (n / 195312500) by omega,
    iterate _ _ (by omega)]

private theorem success (n : ℕ) (hn : 86 < n) (i : ℕ) (hi : i < 12)
    (h : (2 ^ (195312500 + n % 195312500) % 10 ^ 12) / 10 ^ i % 10 = 0) :
    0 ∈ Nat.digits 10 (2 ^ n) := by
  apply OMA.R_oeis_a298607_R1.digit_mem i
  · calc
      10 ^ (i + 1) ≤ 10 ^ 12 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 2 ^ 87 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  · have he : 2 ^ n / 10 ^ i % 10 = (2 ^ n % 10 ^ 12) / 10 ^ i % 10 := by
      have hd : 10 ^ i * 10 ∣ 10 ^ 12 := by
        rw [← pow_succ]
        exact Nat.pow_dvd_pow _ (by omega)
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (2 ^ n % 10 ^ 12),
        Nat.mod_mod_of_dvd _ hd]
    rw [he, reduce_suffix n (by omega)]
    exact h

/-- The lower half of the exponent classes whose suffix has no target digit. -/
def H1 : Prop := ∀ n : ℕ, 86 < n → n % 500 ∈ ([0, 1, 13, 14, 15, 16, 18, 19, 20, 21, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 44, 45, 46, 47, 49, 50, 51, 54, 55, 56, 57, 58, 59, 60, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 84, 85, 86, 89, 90, 91, 92, 93, 94, 95, 98, 99, 100, 107, 108, 109, 116, 118, 119, 120, 121, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] : List ℕ) →
    n % 195312500 < 97656250 →
    (∀ i : ℕ, i < 12 → (2 ^ (195312500 + n % 195312500) % 10 ^ 12) / 10 ^ i % 10 ≠ 0) →
    0 ∈ Nat.digits 10 (2 ^ n)

/-- The upper half of the exponent classes whose suffix has no target digit. -/
def H2 : Prop := ∀ n : ℕ, 86 < n → n % 500 ∈ ([0, 1, 13, 14, 15, 16, 18, 19, 20, 21, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 44, 45, 46, 47, 49, 50, 51, 54, 55, 56, 57, 58, 59, 60, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 84, 85, 86, 89, 90, 91, 92, 93, 94, 95, 98, 99, 100, 107, 108, 109, 116, 118, 119, 120, 121, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] : List ℕ) →
    97656250 ≤ n % 195312500 →
    (∀ i : ℕ, i < 12 → (2 ^ (195312500 + n % 195312500) % 10 ^ 12) / 10 ^ i % 10 ≠ 0) →
    0 ∈ Nat.digits 10 (2 ^ n)

theorem main : H1 → H2 → OMA.R_oeis_a298607_R1.H1 := by
  intro hlo hhi n hk hm
  by_cases h : ∃ i : ℕ, i < 12 ∧ (2 ^ (195312500 + n % 195312500) % 10 ^ 12) / 10 ^ i % 10 = 0
  · obtain ⟨i, hi, hd⟩ := h
    exact success n hk i hi hd
  · have noDigit i hi hd := h ⟨i, hi, hd⟩
    by_cases hh : n % 195312500 < 97656250
    · exact hlo n hk hm hh noDigit
    · exact hhi n hk hm (by omega) noDigit

end OMA.R_oeis_a298607_R1_H1_R1

