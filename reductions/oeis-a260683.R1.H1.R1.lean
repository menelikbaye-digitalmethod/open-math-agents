import OMAReductions.R_oeis_a260683_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The last fourteen ternary digits leave 2048 of the 23328 lifts of the original 32 classes. -/

namespace OMA.R_oeis_a260683_R1_H1_R1

private theorem period : 2 ^ 3188646 % 3 ^ 14 = 1 := by
  rw [show (3188646 : ℕ) = 4374 * 729 by decide, pow_mul, Nat.pow_mod]
  decide +kernel

private theorem reduce_suffix (k : ℕ) : 2 ^ k % 3 ^ 14 = 2 ^ (k % 3188646) % 3 ^ 14 := by
  conv_lhs => rw [← Nat.div_add_mod k 3188646, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod (2 ^ 3188646), period, one_pow]
  simp

private theorem small_cases : ∀ k < 23, 12 < k → 0 < OMA.S_oeis_a260683.a260683 k := by
  decide +kernel

private theorem success (k : ℕ) (hk : 23 ≤ k) (i : ℕ) (hi : i < 14)
    (h : (2 ^ (k % 3188646) % 3 ^ 14) / 3 ^ i % 3 = 2) :
    0 < OMA.S_oeis_a260683.a260683 k := by
  have hbound : 3 ^ (i + 1) ≤ 2 ^ k := by
    calc
      3 ^ (i + 1) ≤ 3 ^ 14 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 2 ^ 23 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have he : 2 ^ k / 3 ^ i % 3 = (2 ^ k % 3 ^ 14) / 3 ^ i % 3 := by
    have hd : 3 ^ i * 3 ∣ 3 ^ 14 := by
      rw [← pow_succ]
      exact Nat.pow_dvd_pow _ (by omega)
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (2 ^ k % 3 ^ 14),
      Nat.mod_mod_of_dvd _ hd]
  have hmem := OMA.R_oeis_a260683_R1.digit_mem i (2 ^ k) hbound
  rw [he, reduce_suffix, h] at hmem
  exact List.count_pos_iff.mpr hmem

/-- The lower half of the exponent classes whose suffix has no target digit. -/
def H1 : Prop := ∀ k : ℕ, 12 < k → k % 4374 ∈ ({0, 2, 8, 24, 26, 72, 80, 126, 164, 186, 188, 218, 240, 242, 332, 378, 386, 474, 488, 494, 560, 566, 636, 648, 650, 728, 774, 864, 872, 882, 992, 1028} : Finset ℕ) →
    k % 3188646 < 1594323 →
    (∀ i : ℕ, i < 14 → (2 ^ (k % 3188646) % 3 ^ 14) / 3 ^ i % 3 ≠ 2) →
    0 < OMA.S_oeis_a260683.a260683 k

/-- The upper half of the exponent classes whose suffix has no target digit. -/
def H2 : Prop := ∀ k : ℕ, 12 < k → k % 4374 ∈ ({0, 2, 8, 24, 26, 72, 80, 126, 164, 186, 188, 218, 240, 242, 332, 378, 386, 474, 488, 494, 560, 566, 636, 648, 650, 728, 774, 864, 872, 882, 992, 1028} : Finset ℕ) →
    1594323 ≤ k % 3188646 →
    (∀ i : ℕ, i < 14 → (2 ^ (k % 3188646) % 3 ^ 14) / 3 ^ i % 3 ≠ 2) →
    0 < OMA.S_oeis_a260683.a260683 k

theorem main : H1 → H2 → OMA.R_oeis_a260683_R1.H1 := by
  intro hlo hhi k hk hm
  by_cases hs : k < 23
  · exact small_cases k hs hk
  by_cases h : ∃ i : ℕ, i < 14 ∧ (2 ^ (k % 3188646) % 3 ^ 14) / 3 ^ i % 3 = 2
  · obtain ⟨i, hi, hd⟩ := h
    exact success k (by omega) i hi hd
  · have noDigit i hi hd := h ⟨i, hi, hd⟩
    by_cases hh : k % 3188646 < 1594323
    · exact hlo k hk hm hh noDigit
    · exact hhi k hk hm (by omega) noDigit

end OMA.R_oeis_a260683_R1_H1_R1
