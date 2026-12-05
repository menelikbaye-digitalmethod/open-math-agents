import OMAReductions.R_oeis_a240945_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Ten decimal digits give a periodic zero-digit certificate. -/
namespace OMA.R_oeis_a240945_R1_H1_R1

private theorem lift_pow (q r s : ℕ) (hq : 9 ^ q % 10 ^ 10 = r)
    (hs : r ^ 10 % 10 ^ 10 = s) : 9 ^ (q * 10) % 10 ^ 10 = s := by
  rw [pow_mul, Nat.pow_mod, hq]
  exact hs

private theorem period : 9 ^ 500000000 % 10 ^ 10 = 1 := by
  have h500 : 9 ^ 500 % 10 ^ 10 = 2855220001 := by decide +kernel
  have h5000 : 9 ^ 5000 % 10 ^ 10 = 6552200001 := by
    calc
      9 ^ 5000 % 10 ^ 10 = 9 ^ (500 * 10) % 10 ^ 10 :=
        congrArg (fun e : ℕ => 9 ^ e % 10 ^ 10) (by decide)
      _ = 6552200001 := lift_pow 500 2855220001 6552200001 h500 (by decide +kernel)
  have h50000 : 9 ^ 50000 % 10 ^ 10 = 5522000001 := by
    calc
      9 ^ 50000 % 10 ^ 10 = 9 ^ (5000 * 10) % 10 ^ 10 :=
        congrArg (fun e : ℕ => 9 ^ e % 10 ^ 10) (by decide)
      _ = 5522000001 := lift_pow 5000 6552200001 5522000001 h5000 (by decide +kernel)
  have h500000 : 9 ^ 500000 % 10 ^ 10 = 5220000001 := by
    calc
      9 ^ 500000 % 10 ^ 10 = 9 ^ (50000 * 10) % 10 ^ 10 :=
        congrArg (fun e : ℕ => 9 ^ e % 10 ^ 10) (by decide)
      _ = 5220000001 := lift_pow 50000 5522000001 5220000001 h50000 (by decide +kernel)
  have h5000000 : 9 ^ 5000000 % 10 ^ 10 = 2200000001 := by
    calc
      9 ^ 5000000 % 10 ^ 10 = 9 ^ (500000 * 10) % 10 ^ 10 :=
        congrArg (fun e : ℕ => 9 ^ e % 10 ^ 10) (by decide)
      _ = 2200000001 := lift_pow 500000 5220000001 2200000001 h500000 (by decide +kernel)
  have h50000000 : 9 ^ 50000000 % 10 ^ 10 = 2000000001 := by
    calc
      9 ^ 50000000 % 10 ^ 10 = 9 ^ (5000000 * 10) % 10 ^ 10 :=
        congrArg (fun e : ℕ => 9 ^ e % 10 ^ 10) (by decide)
      _ = 2000000001 := lift_pow 5000000 2200000001 2000000001 h5000000 (by decide +kernel)
  have h500000000 : 9 ^ 500000000 % 10 ^ 10 = 1 := by
    calc
      9 ^ 500000000 % 10 ^ 10 = 9 ^ (50000000 * 10) % 10 ^ 10 :=
        congrArg (fun e : ℕ => 9 ^ e % 10 ^ 10) (by decide)
      _ = 1 := lift_pow 50000000 2000000001 1 h50000000 (by decide +kernel)
  exact h500000000

private theorem suffix_reduce (k : ℕ) :
    9 ^ k % 10 ^ 10 = 9 ^ (k % 500000000) % 10 ^ 10 := by
  conv_lhs => rw [← Nat.div_add_mod k 500000000, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod (9 ^ 500000000), period, one_pow]
  simp

private theorem zero_of_suffix (k : ℕ) (hk : 34 < k) (i : ℕ) (hi : i < 10)
    (hz : (9 ^ (k % 500000000) % 10 ^ 10) / 10 ^ i % 10 = 0) :
    0 ∈ Nat.digits 10 (9 ^ k) := by
  apply OMA.R_oeis_a240945_R1.digit_mem i
  · calc
      10 ^ (i + 1) ≤ 10 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 9 ^ 35 := by norm_num
      _ ≤ 9 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  · have hd : 10 ^ i * 10 ∣ 10 ^ 10 := by
      rw [← pow_succ]
      exact Nat.pow_dvd_pow _ (by omega)
    have he : 9 ^ k / 10 ^ i % 10 = (9 ^ k % 10 ^ 10) / 10 ^ i % 10 := by
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (9 ^ k % 10 ^ 10),
        Nat.mod_mod_of_dvd _ hd]
    rw [he, suffix_reduce]
    exact hz

/-- The lower half of the surviving exponent classes. -/
def H1 : Prop := ∀ k : ℕ, 34 < k → k % 500 ∈ ([4, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 26, 28, 29, 32, 33, 34, 35, 36, 37, 38, 39, 42, 43, 45, 47, 48, 49, 53, 54, 56, 58, 59, 62, 63, 64, 65, 66, 67, 68, 72, 73, 74, 75, 76, 77, 78, 79, 82, 83, 84, 85, 86, 87, 88, 89, 92, 93, 94, 95, 97, 98, 99, 103, 106, 107, 109, 113, 114, 116, 117, 118, 122, 123, 124, 125, 126, 127] : List ℕ) →
    k % 500000000 < 250000000 →
    (∀ i : ℕ, i < 10 → (9 ^ (k % 500000000) % 10 ^ 10) / 10 ^ i % 10 ≠ 0) →
    0 ∈ Nat.digits 10 (9 ^ k)

/-- The upper half of the surviving exponent classes. -/
def H2 : Prop := ∀ k : ℕ, 34 < k → k % 500 ∈ ([4, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 26, 28, 29, 32, 33, 34, 35, 36, 37, 38, 39, 42, 43, 45, 47, 48, 49, 53, 54, 56, 58, 59, 62, 63, 64, 65, 66, 67, 68, 72, 73, 74, 75, 76, 77, 78, 79, 82, 83, 84, 85, 86, 87, 88, 89, 92, 93, 94, 95, 97, 98, 99, 103, 106, 107, 109, 113, 114, 116, 117, 118, 122, 123, 124, 125, 126, 127] : List ℕ) →
    250000000 ≤ k % 500000000 →
    (∀ i : ℕ, i < 10 → (9 ^ (k % 500000000) % 10 ^ 10) / 10 ^ i % 10 ≠ 0) →
    0 ∈ Nat.digits 10 (9 ^ k)

theorem main : H1 → H2 → OMA.R_oeis_a240945_R1.H1 := by
  intro hlo hhi k hk hm
  by_cases hz : ∃ i : ℕ, i < 10 ∧ (9 ^ (k % 500000000) % 10 ^ 10) / 10 ^ i % 10 = 0
  · obtain ⟨i, hi, h⟩ := hz
    exact zero_of_suffix k hk i hi h
  · have hn i hi h := hz ⟨i, hi, h⟩
    by_cases hb : k % 500000000 < 250000000
    · exact hlo k hk hm hb hn
    · exact hhi k hk hm (by omega) hn

end OMA.R_oeis_a240945_R1_H1_R1
