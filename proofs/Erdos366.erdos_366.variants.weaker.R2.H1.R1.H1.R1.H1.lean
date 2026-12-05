import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R2_H1_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R2_H1_R1_H1_R1.H1 := by
  intro K u n hK hu h2 h
  obtain ⟨w, rfl⟩ := h2
  have hw : 1 ≤ w := by omega
  have hw3 : 1 ≤ w ^ 3 := Nat.one_le_pow _ _ hw
  have hA : 16 ≤ K * (2 * w) ^ 3 := by
    have : (2 * w) ^ 3 = 8 * w ^ 3 := by ring
    rw [this]; nlinarith
  have hz : ((((K * (2 * w) ^ 3 - 2) * (2 * n + 1)) ^ 2 + 27 * K ^ 2 * (2 * w) ^ 6 : ℕ) : ℤ) =
      ((4 * (K * (2 * w) ^ 3 + 1) ^ 3 : ℕ) : ℤ) := by rw [h]
  push_cast [Nat.cast_sub (by omega : 2 ≤ K * (2 * w) ^ 3)] at hz
  set A : ℤ := (K : ℤ) * (2 * (w : ℤ)) ^ 3 with hAdef
  have hA' : (16 : ℤ) ≤ A := by rw [hAdef]; exact_mod_cast hA
  have key : (A - 2) ^ 2 * (((2 * (n : ℤ) + 1)) ^ 2 - (4 * A + 1)) = 0 := by
    rw [hAdef] at hz ⊢; linear_combination hz
  have hne : (A - 2) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
  have e2 : (n : ℤ) ^ 2 + n = A := by
    have := (mul_eq_zero.mp key).resolve_left hne
    have h4 : (4 : ℤ) * ((n : ℤ) ^ 2 + n) = 4 * A := by linear_combination this
    exact mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) h4
  have : ((K * n) ^ 2 + K * (K * n) : ℕ) = ((K * (2 * w)) ^ 3 : ℕ) := by
    have : (((K * n) ^ 2 + K * (K * n) : ℕ) : ℤ) = (((K * (2 * w)) ^ 3 : ℕ) : ℤ) := by
      push_cast
      rw [hAdef] at e2
      linear_combination (K : ℤ) ^ 2 * e2
    exact_mod_cast this
  exact this
